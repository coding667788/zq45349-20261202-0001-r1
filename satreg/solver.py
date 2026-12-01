"""隔离属性声明的最小不可满足证据 —— 求解引擎。

数据约定（全部为纯数据，无外部依赖）：

模式 schema:
  {"booleans": ["b1", ...], "enums": {"e0": ["x", "y", "z"], ...}}

公式节点:
  布尔文字  ["lit",  布尔名, True/False]
  枚举文字  ["elit", 枚举名, 取值]
  复合      ["not", f] / ["and", *fs] / ["or", *fs] / ["imp", 前件, 后件]

约束约束 (constraints[]):
  id        精确标识
  group     适用范围（登记组）
  kind      "imp"（蕴含，可被继承）或 "assert"（断言，仅本组）
  level     "hard"（强制）或 "advisory"（建议）
  gen       来源代际（本地撰写恒为 1）
  formula   公式

组 (groups[]):
  id / parent / declared（显式声明）/ defaults（仅用于未声明字段）

撤回票 (tickets[]):
  id（约束标识）/ group（票持有的组）
  仅当该组清单中存在同标识且出处组为本组的实例时才允许撤下；
  继承来的副本出处组是旁系/上级组，跨组撤回一律失败。
"""

from __future__ import annotations

import itertools
import re
from typing import Any


# ---------------------------------------------------------------- 公式求值

def evaluate(formula: list, assignment: dict) -> bool:
    op = formula[0]
    if op == "lit":
        _, var, value = formula
        return bool(assignment[var]) == bool(value)
    if op == "elit":
        _, var, value = formula
        return assignment[var] == value
    if op == "not":
        return not evaluate(formula[1], assignment)
    if op == "and":
        return all(evaluate(f, assignment) for f in formula[1:])
    if op == "or":
        return any(evaluate(f, assignment) for f in formula[1:])
    if op == "imp":
        return (not evaluate(formula[1], assignment)) or evaluate(formula[2], assignment)
    raise ValueError(f"未知公式节点: {op!r}")


def all_assignments(schema: dict):
    """按规范顺序枚举全部赋值：布尔 False<True，枚举按声明取值顺序。

    变量顺序为 schema 中声明顺序，因此本生成器产出顺序即字典序，
    第一个满足硬约束的赋值就是最小规范赋值。
    """
    domains: list[tuple[str, list]] = []
    for var in schema["booleans"]:
        domains.append((var, [False, True]))
    for var, values in schema["enums"].items():
        domains.append((var, list(values)))
    for combo in itertools.product(*(domain for _, domain in domains)):
        yield {var: val for (var, _), val in zip(domains, combo)}


# ---------------------------------------------------------------- 编号排序

_ID_RE = re.compile(r"^([A-Za-z]+)(\d+)(.*)$", re.DOTALL)
_PREFIX_RANK = {"c": 0, "X": 1, "D": 2}


def id_natkey(entry_id: str):
    """编号序列排序键：约束 c* < 显式事实 X:* < 默认事实 D:*；同组按数字、再按字典序。"""
    if ":" in entry_id:  # 事实编号：X:变量（显式）或 D:变量（默认填充）
        prefix, var = entry_id.split(":", 1)
        return (_PREFIX_RANK.get(prefix, 9), 0, var, entry_id)
    m = _ID_RE.match(entry_id)
    if not m:  # 理论上不会出现，保留稳定兜底
        return (9, 0, entry_id, "")
    prefix, digits, tail = m.groups()
    return (_PREFIX_RANK.get(prefix, 9), int(digits), tail, entry_id)


# ---------------------------------------------------------------- 事实与实例

def build_facts(group: dict) -> list[dict]:
    """默认值只填未声明字段；显式事实 X:，默认填充事实 D:。"""
    declared = group.get("declared", {}) or {}
    defaults = group.get("defaults", {}) or {}
    facts: list[dict] = []
    for var, value in declared.items():
        kind = "lit" if isinstance(value, bool) else "elit"
        facts.append(_fact_entry(f"X:{var}", [kind, var, value], group["id"], "explicit"))
    for var, value in defaults.items():
        if var in declared:
            continue  # 默认值只填未声明字段
        kind = "lit" if isinstance(value, bool) else "elit"
        facts.append(_fact_entry(f"D:{var}", [kind, var, value], group["id"], "default"))
    return facts


def _fact_entry(entry_id: str, formula: list, group_id: str, provenance: str) -> dict:
    return {
        "id": entry_id,
        "formula": formula,
        "kind": "fact",
        "level": "hard",          # 登记声明是硬性既成事实
        "scope": group_id,
        "gen": 0,
        "origin": entry_id,
        "origin_group": group_id,
        "via": [],
        "provenance": provenance,
    }


def build_manifests(dataset: dict) -> dict[str, list[dict]]:
    """为每个组构建约束实例清单（快照式继承）。

    本地撰写约束代际为 1；只有 kind == "imp" 的蕴含可被继承，
    每经过一跳代际 +1，via 记录经过的组，origin/origin_group 保留原始出处。
    同一底层约束在一个组内至多出现一个实例。
    """
    groups = dataset["groups"]
    authored = {c["id"]: c for c in dataset["constraints"]}
    by_group: dict[str, list[dict]] = {g["id"]: [] for g in groups}

    for group in groups:
        gid = group["id"]
        entries = by_group[gid]
        seen_origins: set[str] = set()

        # 本地撰写：适用范围必须是本组
        for c in dataset["constraints"]:
            if c["group"] != gid:
                continue
            if c["gen"] != 1:
                raise ValueError(f"约束 {c['id']} 本地撰写代际必须为 1，实际 {c['gen']}")
            entries.append({
                "id": c["id"],
                "formula": c["formula"],
                "kind": c["kind"],
                "level": c["level"],
                "scope": gid,
                "gen": 1,
                "origin": c["id"],
                "origin_group": gid,
                "via": [],
            })
            seen_origins.add(c["id"])

        # 继承：沿父链收集，仅蕴含可下传；父清单本身已是快照
        parent = group.get("parent")
        if parent is not None:
            for parent_entry in by_group[parent]:
                if parent_entry["kind"] != "imp":
                    continue
                origin = parent_entry["origin"]
                if origin in seen_origins:
                    continue
                c = authored[origin]
                via = [*parent_entry["via"], parent]
                entries.append({
                    "id": f"{origin}<{'/'.join(via)}>",
                    "formula": c["formula"],
                    "kind": "imp",
                    "level": c["level"],
                    "scope": gid,
                    "gen": 1 + len(via),
                    "origin": origin,
                    "origin_group": c["group"],
                    "via": via,
                })
                seen_origins.add(origin)

    return by_group


def apply_tickets(dataset: dict, manifests: dict[str, list[dict]]) -> list[dict]:
    """撤回票裁决：精确标识 + 本组出处，缺一即拒；旁系组的副本不被触及。"""
    decisions: list[dict] = []
    for ticket in dataset.get("tickets", []):
        gid = ticket["group"]
        entries = manifests.get(gid, [])
        match = next((e for e in entries if e["id"] == ticket["id"]), None)
        if match is None:
            decisions.append({
                "id": ticket["id"], "group": gid,
                "status": "rejected",
                "reason": "本组清单中不存在该精确标识的实例",
            })
            continue
        if match["origin_group"] != gid:
            decisions.append({
                "id": ticket["id"], "group": gid,
                "status": "rejected",
                "reason": f"实例出处组为 {match['origin_group']}，跨组撤回不允许",
            })
            continue
        manifests[gid] = [e for e in entries if e["id"] != ticket["id"]]
        decisions.append({
            "id": ticket["id"], "group": gid,
            "status": "withdrawn", "reason": "本组可撤约束，已精确撤下",
        })
    return decisions


# ---------------------------------------------------------------- 最小冲突集

def minimal_conflict_witness(entries: list[dict], schema: dict):
    """返回 (最小冲突集, 每条删除的可满足见证)。

    先按条数升序、同条数按编号序列（id_natkey 字典序）枚举子集，
    第一个不可满足子集即满足“条数最少、编号序列最小”，且天然最小
    （任何更小的子集都已在更早轮次被验证为可满足）。
    """
    ordered = sorted(entries, key=lambda e: id_natkey(e["id"]))
    by_id = {e["id"]: e for e in ordered}
    for size in range(1, len(ordered) + 1):
        for subset in itertools.combinations(ordered, size):
            if _satisfiable(subset, schema) is not None:
                continue
            mus_ids = [e["id"] for e in subset]
            deletion_witnesses = {}
            for victim in subset:
                rest = [e for e in subset if e["id"] != victim["id"]]
                witness = _satisfiable(rest, schema)
                assert witness is not None  # 最小性：删任意一条后必须可满足
                deletion_witnesses[victim["id"]] = witness
            return [by_id[i] for i in mus_ids], deletion_witnesses
    return None, None


def _satisfiable(entries: list[dict], schema: dict):
    for assignment in all_assignments(schema):
        if all(evaluate(e["formula"], assignment) for e in entries):
            return assignment
    return None


# ---------------------------------------------------------------- 单次查询

def run_query(query: dict, dataset: dict, manifests: dict[str, list[dict]]) -> dict:
    gid = query["group"]
    schema = dataset["schema"]
    group = next(g for g in dataset["groups"] if g["id"] == gid)

    facts = build_facts(group)
    constraints = manifests[gid]
    hard = [*facts, *[e for e in constraints if e["level"] == "hard"]]
    advisory = [e for e in constraints if e["level"] == "advisory"]

    result: dict[str, Any] = {
        "id": query["id"],
        "group": gid,
        "fact_ids": [e["id"] for e in sorted(facts, key=lambda e: id_natkey(e["id"]))],
        "hard_entry_ids": [e["id"] for e in sorted(hard, key=lambda e: id_natkey(e["id"]))],
        "advisory_entry_ids": [e["id"] for e in sorted(advisory, key=lambda e: id_natkey(e["id"]))],
    }

    witness = _satisfiable(hard, schema)
    if witness is not None:
        # 生成器按规范顺序产出，首个见证即最小规范赋值
        result.update(
            result="sat",
            canonical_assignment=witness,
            advisory_violations=[
                e["id"] for e in sorted(advisory, key=lambda e: id_natkey(e["id"]))
                if not evaluate(e["formula"], witness)
            ],
            mus=None,
            deletion_witnesses=None,
        )
        return result

    mus, deletion_witnesses = minimal_conflict_witness(hard, schema)
    result.update(
        result="unsat",
        canonical_assignment=None,
        advisory_violations=None,
        mus=[e["id"] for e in mus],
        deletion_witnesses=deletion_witnesses,
    )
    return result


# ---------------------------------------------------------------- 数据集入口

def run_dataset(dataset: dict) -> dict:
    manifests = build_manifests(dataset)
    ticket_decisions = apply_tickets(dataset, manifests)

    groups_view = {}
    for g in dataset["groups"]:
        declared = g.get("declared", {}) or {}
        defaults = g.get("defaults", {}) or {}
        effective = dict(defaults)
        effective.update(declared)  # 显式声明覆盖默认
        groups_view[g["id"]] = {
            "parent": g.get("parent"),
            "declared": declared,
            "defaults": defaults,
            "effective_declaration": effective,
        }

    return {
        "dataset": dataset["name"],
        "schema": dataset["schema"],
        "groups": groups_view,
        "instances": {
            gid: sorted(entries, key=lambda e: id_natkey(e["id"]))
            for gid, entries in manifests.items()
        },
        "tickets": ticket_decisions,
        "queries": [run_query(q, dataset, manifests) for q in dataset["queries"]],
    }
