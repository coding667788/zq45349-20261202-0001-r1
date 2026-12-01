"""独立检查器：与 solver.py 零共享代码，独立重建事实/实例清单并全枚举核验。

核验内容：
  1. 数据规模与结构上限（5 组 / 12 条 / 4 查询 / 每枚举至多三值）
  2. 每个实例的出处（origin/origin_group/via）、来源代际 gen、适用范围 scope、强制级别 level
  3. 撤回票裁决，以及旁系/下游组实例不受影响
  4. 默认值只填未声明字段、显式声明覆盖默认
  5. SAT：规范赋值满足全部硬约束，且确为字典序最小；建议级违反列表准确
  6. UNSAT：冲突集联合不可满足；删去任意一条后由见证赋值满足；
     并独立穷举所有同规模/更小子集，证明“条数最少、编号序列最小”
"""

from __future__ import annotations

import itertools
import re

# 数据集级上限（题面规定）
LIMITS = {"groups": 5, "constraints": 12, "queries": 4, "enum_values": 3}


# ---------------------------------------------------------------- 独立求值

def eval_formula(node, env):
    """独立实现的递归求值，刻意与 solver 的写法区分（分派展开风格）。"""
    kind = node[0]
    if kind == "lit":
        return bool(env[node[1]]) == bool(node[2])
    if kind == "elit":
        return env[node[1]] == node[2]
    if kind == "not":
        return not eval_formula(node[1], env)
    if kind == "and":
        for sub in node[1:]:
            if not eval_formula(sub, env):
                return False
        return True
    if kind == "or":
        for sub in node[1:]:
            if eval_formula(sub, env):
                return True
        return False
    if kind == "imp":
        return (not eval_formula(node[1], env)) or eval_formula(node[2], env)
    raise AssertionError(f"检查器无法识别的公式节点: {kind!r}")


def domain_of(schema):
    dom = []
    for var in schema["booleans"]:
        dom.append((var, (False, True)))
    for var, values in schema["enums"].items():
        dom.append((var, tuple(values)))
    return dom


def assignments_in_canonical_order(schema):
    dom = domain_of(schema)
    for combo in itertools.product(*(values for _, values in dom)):
        yield {var: val for (var, _), val in zip(dom, combo)}


def first_satisfying(entries, schema):
    """独立全枚举：返回字典序首个满足全部条目的赋值，否则 None。"""
    for env in assignments_in_canonical_order(schema):
        if all(eval_formula(e["formula"], env) for e in entries):
            return env
    return None


# ---------------------------------------------------------------- 独立编号排序

_NUM = re.compile(r"^([A-Za-z]+)(\d+)(.*)$", re.DOTALL)
_RANK = {"c": 0, "X": 1, "D": 2}


def nat_key(entry_id):
    if ":" in entry_id:
        prefix, var = entry_id.split(":", 1)
        return (_RANK.get(prefix, 9), 0, var, entry_id)
    m = _NUM.match(entry_id)
    if not m:
        return (9, 0, entry_id, "")
    prefix, digits, tail = m.groups()
    return (_RANK.get(prefix, 9), int(digits), tail, entry_id)


# ---------------------------------------------------------------- 独立清单重建

def expected_facts(group):
    declared = group.get("declared", {}) or {}
    defaults = group.get("defaults", {}) or {}
    facts = []
    for var, value in declared.items():
        facts.append(("X:" + var, ["lit" if isinstance(value, bool) else "elit", var, value]))
    for var, value in defaults.items():
        if var not in declared:
            facts.append(("D:" + var, ["lit" if isinstance(value, bool) else "elit", var, value]))
    return sorted(facts, key=lambda p: nat_key(p[0]))


def expected_manifests(dataset):
    groups = dataset["groups"]
    authored = {c["id"]: c for c in dataset["constraints"]}
    manifests = {g["id"]: [] for g in groups}
    for group in groups:
        gid = group["id"]
        out = manifests[gid]
        seen = set()
        for c in dataset["constraints"]:
            if c["group"] == gid:
                out.append({
                    "id": c["id"], "origin": c["id"], "origin_group": gid,
                    "via": [], "gen": 1, "kind": c["kind"], "level": c["level"],
                    "formula": c["formula"],
                })
                seen.add(c["id"])
        parent = group.get("parent")
        if parent is not None:
            for p_entry in manifests[parent]:
                if p_entry["kind"] != "imp":
                    continue
                if p_entry["origin"] in seen:
                    continue
                base = authored[p_entry["origin"]]
                via = [*p_entry["via"], parent]
                out.append({
                    "id": f"{base['id']}<{'/'.join(via)}>",
                    "origin": base["id"], "origin_group": base["group"],
                    "via": via, "gen": 1 + len(via), "kind": "imp",
                    "level": base["level"], "formula": base["formula"],
                })
                seen.add(base["id"])
    return manifests, authored


def ancestor_chain(dataset, gid):
    """从父到根的组 id 链。"""
    chain = []
    groups_by_id = {g["id"]: g for g in dataset["groups"]}
    cur = groups_by_id[gid]
    while cur.get("parent") is not None:
        chain.append(cur["parent"])
        cur = groups_by_id[cur["parent"]]
    return chain


# ---------------------------------------------------------------- 主核验流程

def verify_dataset(dataset, report):
    failures = []
    schema = dataset["schema"]

    def fail(msg):
        failures.append(msg)

    # --- 1. 规模与结构
    if len(dataset["groups"]) > LIMITS["groups"]:
        fail(f"组数 {len(dataset['groups'])} 超过上限 {LIMITS['groups']}")
    if len(dataset["constraints"]) > LIMITS["constraints"]:
        fail(f"约束数 {len(dataset['constraints'])} 超过上限 {LIMITS['constraints']}")
    if len(dataset["queries"]) > LIMITS["queries"]:
        fail(f"查询数 {len(dataset['queries'])} 超过上限 {LIMITS['queries']}")
    for enum_name, values in schema["enums"].items():
        if len(values) > LIMITS["enum_values"]:
            fail(f"枚举 {enum_name} 取值数 {len(values)} 超过上限 {LIMITS['enum_values']}")

    bool_vars = set(schema["booleans"])
    enum_vars = set(schema["enums"])

    def check_formula(node, path):
        op = node[0]
        if op == "lit":
            if node[1] not in bool_vars or not isinstance(node[2], bool):
                fail(f"{path}: 布尔文字非法 {node}")
        elif op == "elit":
            if node[1] not in enum_vars or node[2] not in schema["enums"][node[1]]:
                fail(f"{path}: 枚举文字非法 {node}")
        elif op == "not":
            check_formula(node[1], path + ".not")
        elif op in ("and", "or"):
            for i, sub in enumerate(node[1:]):
                check_formula(sub, f"{path}.{op}[{i}]")
        elif op == "imp":
            check_formula(node[1], path + ".ant")
            check_formula(node[2], path + ".con")
        else:
            fail(f"{path}: 未知节点 {op!r}")

    group_ids = {g["id"] for g in dataset["groups"]}
    for g in dataset["groups"]:
        if g.get("parent") is not None and g["parent"] not in group_ids:
            fail(f"组 {g['id']} 的父组 {g['parent']} 不存在")
        for table_name in ("declared", "defaults"):
            for var, value in (g.get(table_name) or {}).items():
                if var in bool_vars and not isinstance(value, bool):
                    fail(f"组 {g['id']} {table_name}.{var} 取值类型错误")
                if var in enum_vars and value not in schema["enums"][var]:
                    fail(f"组 {g['id']} {table_name}.{var} 取值不在枚举域内")
                if var not in bool_vars and var not in enum_vars:
                    fail(f"组 {g['id']} {table_name}.{var} 不是已声明属性")
    for c in dataset["constraints"]:
        if c["group"] not in group_ids:
            fail(f"约束 {c['id']} 适用范围组 {c['group']} 不存在")
        if c["gen"] != 1:
            fail(f"约束 {c['id']} 本地撰写代际必须为 1")
        if c["kind"] not in ("imp", "assert") or c["level"] not in ("hard", "advisory"):
            fail(f"约束 {c['id']} kind/level 非法")
        check_formula(c["formula"], f"约束 {c['id']}")
    for t in dataset.get("tickets", []):
        if t["group"] not in group_ids:
            fail(f"撤回票 {t['id']} 目标组 {t['group']} 不存在")

    # --- 2. 独立重建清单与出处/代际/范围/强制性核验
    pre_manifests, authored = expected_manifests(dataset)
    for gid, entries in pre_manifests.items():
        chain = ancestor_chain(dataset, gid)
        for e in entries:
            base = authored[e["origin"]]
            if e["origin_group"] != base["group"]:
                fail(f"{gid}/{e['id']}: origin_group 与原始约束不符")
            if e["level"] != base["level"]:
                fail(f"{gid}/{e['id']}: 强制级别与原始约束不符")
            if e["formula"] != base["formula"]:
                fail(f"{gid}/{e['id']}: 公式与原始约束不符")
            if e["gen"] != 1 + len(e["via"]):
                fail(f"{gid}/{e['id']}: 代际 {e['gen']} 与继承跳数 {len(e['via'])} 不一致")
            if e["via"]:
                if base["kind"] != "imp":
                    fail(f"{gid}/{e['id']}: 非蕴含约束被继承")
                if e["via"][0] != base["group"] or e["via"][-1] != chain[0]:
                    fail(f"{gid}/{e['id']}: 出处链 {e['via']} 与真实父链 {chain} 不符")
                if any(v not in chain for v in e["via"]):
                    fail(f"{gid}/{e['id']}: 出处链未沿真实继承路径")
            else:
                if e["origin_group"] != gid or e["gen"] != 1:
                    fail(f"{gid}/{e['id']}: 本地实例出处/代际错误")

    # --- 3. 撤回票独立裁决，并核对旁系不受影响（逐票快照差分，避免把后续票的效果记到前票头上）
    snapshot = {gid: [dict(e) for e in entries] for gid, entries in pre_manifests.items()}
    indep_decisions = []
    for ticket in dataset.get("tickets", []):
        gid = ticket["group"]
        before = {other: {e["id"] for e in snapshot[other]} for other in group_ids}
        match = next((e for e in snapshot[gid] if e["id"] == ticket["id"]), None)
        if match is None:
            decision = "rejected"
        elif match["origin_group"] != gid:
            decision = "rejected"
        else:
            snapshot[gid] = [e for e in snapshot[gid] if e["id"] != ticket["id"]]
            decision = "withdrawn"
        indep_decisions.append({"id": ticket["id"], "group": gid, "status": decision})
        # 无论接受还是拒绝，其他组在该票作用前后必须完全一致（旁系/下游快照隔离）
        for other_gid in group_ids - {gid}:
            after_ids = {e["id"] for e in snapshot[other_gid]}
            if before[other_gid] != after_ids:
                fail(f"撤回票 {ticket['id']}@{gid} 波及旁系组 {other_gid}")
    post_manifests = snapshot
    report_decisions = {(d["id"], d["group"]): d["status"] for d in report["tickets"]}
    for d in indep_decisions:
        key = (d["id"], d["group"])
        if report_decisions.get(key) != d["status"]:
            fail(f"撤回票 {key} 裁决应为 {d['status']}，报告为 {report_decisions.get(key)}")
    if len(report_decisions) != len(indep_decisions):
        fail("撤回票数量与数据集不符")

    # 报告实例集合（撤票后）必须与独立计算一致
    for gid in group_ids:
        want = sorted((e["id"] for e in post_manifests[gid]), key=nat_key)
        got = sorted((e["id"] for e in report["instances"][gid]), key=nat_key)
        if want != got:
            fail(f"组 {gid} 撤票后实例集合不一致：want={want} got={got}")
        want_by_id = {e["id"]: e for e in post_manifests[gid]}
        for rep_e in report["instances"][gid]:
            w = want_by_id[rep_e["id"]]
            if rep_e["scope"] != gid:
                fail(f"{gid}/{rep_e['id']}: 报告 scope={rep_e['scope']} 不等于本组")
            if rep_e["origin"] != w["origin"] or rep_e["origin_group"] != w["origin_group"]:
                fail(f"{gid}/{rep_e['id']}: 报告出处与独立重建不符")
            if rep_e["gen"] != w["gen"] or rep_e["via"] != w["via"]:
                fail(f"{gid}/{rep_e['id']}: 报告代际/出处链错误")
            if rep_e["level"] != w["level"] or rep_e["kind"] != w["kind"]:
                fail(f"{gid}/{rep_e['id']}: 报告强制级别/类型错误")

    # --- 4-6. 逐查询核验
    authored_by_id = {c["id"]: c for c in dataset["constraints"]}
    for q, rep_q in zip(dataset["queries"], report["queries"]):
        gid = q["group"]
        group = next(g for g in dataset["groups"] if g["id"] == gid)

        # 事实：默认只填未声明字段
        exp_facts = expected_facts(group)
        if [fid for fid, _ in exp_facts] != rep_q["fact_ids"]:
            fail(f"{q['id']}: 事实编号集合错误 want={[fid for fid, _ in exp_facts]} got={rep_q['fact_ids']}")
        fact_entries = [{"id": fid, "formula": f, "level": "hard"} for fid, f in exp_facts]

        # 有效声明：显式声明覆盖默认
        eff = dict(group.get("defaults", {}) or {})
        eff.update(group.get("declared", {}) or {})
        if report["groups"][gid]["effective_declaration"] != eff:
            fail(f"{q['id']}: effective_declaration 合并结果错误")

        hard_inst = [e for e in post_manifests[gid] if e["level"] == "hard"]
        adv_inst = [e for e in post_manifests[gid] if e["level"] == "advisory"]
        hard_entries = [*fact_entries, *hard_inst]
        hard_sorted = sorted(hard_entries, key=lambda e: nat_key(e["id"]))
        if [e["id"] for e in hard_sorted] != rep_q["hard_entry_ids"]:
            fail(f"{q['id']}: 硬条目清单不一致")
        adv_sorted = sorted(adv_inst, key=lambda e: nat_key(e["id"]))
        if [e["id"] for e in adv_sorted] != rep_q["advisory_entry_ids"]:
            fail(f"{q['id']}: 建议条目清单不一致")

        if rep_q["result"] == "sat":
            assign = rep_q["canonical_assignment"]
            for var in schema["booleans"]:
                if not isinstance(assign.get(var), bool):
                    fail(f"{q['id']}: 赋值 {var} 非布尔")
            for var, values in schema["enums"].items():
                if assign.get(var) not in values:
                    fail(f"{q['id']}: 赋值 {var} 不在枚举域")
            for e in hard_sorted:
                if not eval_formula(e["formula"], assign):
                    fail(f"{q['id']}: 报告赋值不满足硬条目 {e['id']}")
            # 字典序最小性：独立枚举的首个见证必须相同
            witness = first_satisfying(hard_sorted, schema)
            if witness != assign:
                fail(f"{q['id']}: 报告赋值不是最小规范赋值，独立首个见证={witness}")
            exp_adv = [e["id"] for e in adv_sorted if not eval_formula(e["formula"], assign)]
            if exp_adv != rep_q["advisory_violations"]:
                fail(f"{q['id']}: 建议级违反列表错误 want={exp_adv} got={rep_q['advisory_violations']}")

        elif rep_q["result"] == "unsat":
            mus_ids = rep_q["mus"]
            id_to_entry = {e["id"]: e for e in hard_sorted}
            for mid in mus_ids:
                if mid not in id_to_entry:
                    fail(f"{q['id']}: 冲突集条目 {mid} 不在本组硬条目内")
                    continue
                # 出处/范围/强制性：约束类条目回查原始登记
                if not mid.startswith(("X:", "D:")):
                    origin = mid.split("<", 1)[0]
                    base = authored_by_id[origin]
                    rep_inst = next(e for e in report["instances"][gid] if e["id"] == mid)
                    if rep_inst["level"] != "hard" or base["level"] != "hard":
                        fail(f"{q['id']}: {mid} 非硬约束却进入冲突集")
                    if rep_inst["scope"] != gid:
                        fail(f"{q['id']}: {mid} 适用范围不是查询组")
                    if rep_inst["origin_group"] != base["group"]:
                        fail(f"{q['id']}: {mid} 出处组核验失败")
            mus_entries = [id_to_entry[i] for i in mus_ids if i in id_to_entry]
            # 联合不可满足
            if first_satisfying(mus_entries, schema) is not None:
                fail(f"{q['id']}: 报告冲突集实际可满足")
            # 删除见证：删任意一条后可满足，且见证确实满足剩余条目
            for victim in mus_ids:
                rest = [e for e in mus_entries if e["id"] != victim]
                witness = rep_q["deletion_witnesses"].get(victim)
                if witness is None:
                    fail(f"{q['id']}: 缺少删除 {victim} 的可满足见证")
                    continue
                for e in rest:
                    if not eval_formula(e["formula"], witness):
                        fail(f"{q['id']}: 删除 {victim} 的见证不满足剩余条目 {e['id']}")
                if first_satisfying(rest, schema) is None:
                    fail(f"{q['id']}: 删除 {victim} 后独立枚举仍不可满足，最小性不成立")
            # 独立穷举：严格证明条数最少且编号序列最小
            ordered = sorted(hard_sorted, key=lambda e: nat_key(e["id"]))
            first_unsat = None
            for size in range(1, len(ordered) + 1):
                for subset in itertools.combinations(ordered, size):
                    if first_satisfying(subset, schema) is None:
                        first_unsat = [e["id"] for e in subset]
                        break
                if first_unsat is not None:
                    break
            if first_unsat != mus_ids:
                fail(f"{q['id']}: 冲突集不是（条数, 编号序列）最小，独立穷举首个不可满足子集={first_unsat}")
            # 数据自带的等规模备选 MUS（决胜证据）
            alt = q.get("expect", {}).get("expect_alt_mus_same_size")
            if alt is not None:
                alt_entries = [id_to_entry[i] for i in alt if i in id_to_entry]
                if len(alt_entries) != len(alt) or first_satisfying(alt_entries, schema) is not None:
                    fail(f"{q['id']}: 声明的备选等规模冲突集 {alt} 不成立")
                if len(alt) != len(mus_ids):
                    fail(f"{q['id']}: 备选冲突集规模与报告不一致")
            # 数据自带的“两两可满足”证据
            pairwise = q.get("expect", {}).get("expect_pairwise_satisfiable")
            if pairwise is not None:
                pool = {e["id"]: e for e in hard_sorted}
                for a, b in itertools.combinations(pairwise, 2):
                    if a not in pool or b not in pool:
                        fail(f"{q['id']}: 两两可满足证据引用了未知条目")
                        continue
                    if first_satisfying([pool[a], pool[b]], schema) is None:
                        fail(f"{q['id']}: {a} 与 {b} 实际不可同时满足")
        else:
            fail(f"{q['id']}: 未知结果类型 {rep_q['result']!r}")

    return failures
