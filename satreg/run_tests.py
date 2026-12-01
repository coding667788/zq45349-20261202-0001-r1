"""统一运行器：求解两个数据集、落盘报告，再由独立检查器核验，并比对数据内置期望。

用法：
    python -I run_tests.py
退出码 0 表示全部通过；任何失败以非零退出码结束并打印明细。
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import checker  # noqa: E402
import solver  # noqa: E402

DATA_DIR = HERE / "data"
REPORT_DIR = HERE / "reports"


def check_expectations(dataset: dict, report: dict) -> list[str]:
    errors: list[str] = []

    expected_tickets = dataset.get("expect_tickets")
    if expected_tickets is not None:
        got = {(d["id"], d["group"]): d["status"] for d in report["tickets"]}
        for t in expected_tickets:
            key = (t["id"], t["group"])
            if got.get(key) != t["status"]:
                errors.append(f"撤回票 {key} 期望 {t['status']}，实际 {got.get(key)}")

    for q in dataset["queries"]:
        exp = q.get("expect")
        if exp is None:
            continue
        rep = next(r for r in report["queries"] if r["id"] == q["id"])
        if rep["result"] != exp["result"]:
            errors.append(f"{q['id']} 期望结果 {exp['result']}，实际 {rep['result']}")
            continue
        if exp["result"] == "sat":
            if rep["canonical_assignment"] != exp["canonical_assignment"]:
                errors.append(
                    f"{q['id']} 最小规范赋值不匹配\n"
                    f"  期望 {exp['canonical_assignment']}\n"
                    f"  实际 {rep['canonical_assignment']}"
                )
            if "advisory_violations" in exp and rep["advisory_violations"] != exp["advisory_violations"]:
                errors.append(
                    f"{q['id']} 建议级违反不匹配 期望 {exp['advisory_violations']} "
                    f"实际 {rep['advisory_violations']}"
                )
            if "expect_facts" in exp and rep["fact_ids"] != exp["expect_facts"]:
                errors.append(f"{q['id']} 事实集合不匹配 期望 {exp['expect_facts']} 实际 {rep['fact_ids']}")
        else:
            if rep["mus"] != exp["mus"]:
                errors.append(f"{q['id']} 冲突集不匹配\n  期望 {exp['mus']}\n  实际 {rep['mus']}")
    return errors


def main() -> int:
    REPORT_DIR.mkdir(exist_ok=True)
    overall_ok = True

    for dataset_path in sorted(DATA_DIR.glob("*.json")):
        dataset = json.loads(dataset_path.read_text(encoding="utf-8"))
        print(f"\n=== 数据集 {dataset_path.name}（{dataset['name']}）===")

        # 1) 求解并落盘
        report = solver.run_dataset(dataset)
        report_path = REPORT_DIR / f"{dataset_path.stem}.report.json"
        report_path.write_text(
            json.dumps(report, ensure_ascii=False, indent=2), encoding="utf-8"
        )

        # 2) 数据内置期望比对
        exp_errors = check_expectations(dataset, report)
        if exp_errors:
            overall_ok = False
            print("  [期望比对失败]")
            for msg in exp_errors:
                print("   -", msg)
        else:
            print("  [期望比对] 全部一致")

        # 3) 独立检查器
        failures = checker.verify_dataset(dataset, report)
        checker_path = REPORT_DIR / f"{dataset_path.stem}.check.json"
        checker_path.write_text(
            json.dumps(
                {"dataset": dataset["name"], "passed": not failures, "failures": failures},
                ensure_ascii=False, indent=2,
            ),
            encoding="utf-8",
        )
        if failures:
            overall_ok = False
            print(f"  [独立检查器] 失败 {len(failures)} 项：")
            for msg in failures:
                print("   -", msg)
        else:
            print("  [独立检查器] 出处/范围/强制性/最小性/删除见证 全部通过")

        # 4) 控制台摘要
        for r in report["queries"]:
            if r["result"] == "sat":
                print(
                    f"  {r['id']} @{r['group']}: SAT，最小规范赋值={r['canonical_assignment']}"
                    + (f"，建议级违反={r['advisory_violations']}" if r["advisory_violations"] else "")
                )
            else:
                print(
                    f"  {r['id']} @{r['group']}: UNSAT，冲突集（{len(r['mus'])} 条）={r['mus']}，"
                    f"删除见证 {len(r['deletion_witnesses'])} 份已附"
                )
        for d in report["tickets"]:
            print(f"  撤回票 {d['group']}/{d['id']}: {d['status']}（{d['reason']}）")

    print("\n总体结果：", "全部通过" if overall_ok else "存在失败")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
