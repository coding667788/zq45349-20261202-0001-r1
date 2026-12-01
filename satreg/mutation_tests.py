"""变异测试：故意污染求解报告，验证独立检查器确实能抓住每一类错误。"""

from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")

import checker  # noqa: E402
import solver  # noqa: E402

DATASET = HERE / "data" / "formal.json"


def fresh_report():
    dataset = json.loads(DATASET.read_text(encoding="utf-8"))
    return dataset, solver.run_dataset(dataset)


def case_mutate_assignment():
    ds, rep = fresh_report()
    rep["queries"][0]["canonical_assignment"]["b1"] = True  # 非字典序最小
    return ds, rep, "SAT 赋值被改为非最小规范赋值"


def case_mutate_mus():
    ds, rep = fresh_report()
    q = rep["queries"][3]
    q["mus"] = ["c8", "X:b1"]  # 同为大小 2 的 MUS，但编号序列更大，不是报告应选者
    return ds, rep, "UNSAT 冲突集换成同基数但编号序列更大的备选"


def case_mutate_witness():
    ds, rep = fresh_report()
    q = rep["queries"][2]
    victim = "c6<G2>"
    # 删除 c6 后剩余 {c3, c4, D:b3}，其中 c3 强制 e0 不为 x；
    # 把见证污染为 e0=x 后，它不再满足剩余条目，检查器必须报警
    q["deletion_witnesses"][victim]["e0"] = "x"
    return ds, rep, "删除见证被污染（不再满足剩余条目）"


def case_mutate_generation():
    ds, rep = fresh_report()
    for inst in rep["instances"]["G3"]:
        if inst["id"] == "c3<G0/G1/G2>":
            inst["gen"] = 2  # 实际三跳代际应为 4
    return ds, rep, "多跳继承实例的来源代际被改错"


def case_mutate_scope():
    ds, rep = fresh_report()
    for inst in rep["instances"]["G2"]:
        if inst["id"] == "c4<G1>":
            inst["scope"] = "G9"
    return ds, rep, "实例适用范围被改为不存在的组"


def case_mutate_ticket():
    ds, rep = fresh_report()
    for t in rep["tickets"]:
        if t["group"] == "G2" and t["id"] == "c5":
            t["status"] = "rejected"  # 实际撤回成功
    return ds, rep, "撤回票裁决结果被翻转"


def case_mutate_level():
    ds, rep = fresh_report()
    for inst in rep["instances"]["G2"]:
        if inst["id"] == "c11<G0/G1>":
            inst["level"] = "hard"  # 实际为 advisory
    return ds, rep, "实例强制级别从 advisory 被改为 hard"


def main() -> int:
    cases = [
        case_mutate_assignment,
        case_mutate_mus,
        case_mutate_witness,
        case_mutate_generation,
        case_mutate_scope,
        case_mutate_ticket,
        case_mutate_level,
    ]
    all_good = True
    for case in cases:
        ds, rep, desc = case()
        failures = checker.verify_dataset(ds, rep)
        if failures:
            print(f"[OK] {desc} -> 检查器报警 {len(failures)} 项，首条：{failures[0]}")
        else:
            all_good = False
            print(f"[漏报] {desc} -> 检查器未发现问题！")

    # 基线：未污染报告必须零失败
    ds, rep = fresh_report()
    baseline = checker.verify_dataset(ds, rep)
    if baseline:
        all_good = False
        print("[基线失败] 未污染报告竟有报错：", baseline)
    else:
        print("[OK] 基线未污染报告零失败")
    return 0 if all_good else 1


if __name__ == "__main__":
    raise SystemExit(main())
