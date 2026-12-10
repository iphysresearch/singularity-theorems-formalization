# P-07+ C1 登记（本轮 14 件之一）

## P-07+ C1（2026-11-10，先于任何 P-07+ 证明）

- C1 提交 `e622c20`。
- `SingularityLab/Geometry/P07PlusSpec.lean`（6.6 KB）：固定定义重命名 `HFixed`/`OldFixed`/`NewFixed`（未改平滑层）；
  测试线 `IsCompleteTimelikeLine`/`IsCompleteNullLine`；透明目标 `P07PlusNonemptyTimelike`、`P07PlusNonemptyNull`、
  `P07PlusNegativeRicciOnTestLine`、`P07PlusTimelikeCompensation`、`P07PlusNullHalfLineCompensation`、
  `P07PlusSameSpacetimePackage`、`P07PlusWitness`（**仅类型**）、`P07PlusWitnessIncomplete E X`、
  `P07PlusCandidateElimination E X`。
- 独立 typecheck：`logs/sg31_dev/p07spec_c1`（exit 0）。

## 证明后关闭（2026-11-10）

仅闭合两个结构目标（`audit/P07PlusExpected.lean`）：`p07PlusWitnessIncomplete`（witness ⇒ 因果不完备，冻结 SG-06
`hawking_penrose_halfline`）与 `p07PlusCandidateElimination`（因果完整排除 + 平面波族 + 平坦 FLRW 族）。
**`P07PlusWitness` 不闭合**：本轮无 witness，状态 `OPEN_WITH_CONTROLS`。Expected typecheck exit 0。

## 审计文件改名（2026-11-11）

- P-07+ 审计 `audit/P07PlusAudit.lean` → `audit/SG3107Audit.lean`（冻结结构检查的审计源命名约束；`p07plus_run1` 因此结构 FAIL，保留）。C1 文件 `P07PlusSpec.lean` 未变（blob 仍等于 `e622c20`）。

## 正式运行确认（2026-11-11）

- `p07plus_run2`（V4）`expected_types` 步 exit 0：`audit/P07PlusExpected.lean` 11 条 example 通过；`P07PlusWitness` 未闭合（运行审计 `SG-REG-INPUT PASS` 证书）。
