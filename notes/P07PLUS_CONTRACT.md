# P-07+ 合同（独立研究轨道；2026-11-10）

与 SG31 主轨共享工程与冻结 V，但命名空间 `P07PlusSpec`、Expected `audit/P07PlusExpected.lean`、Audit `audit/P07PlusAudit.lean`、验证标签 `p07plus_run*`、科学报告 `notes/P07PLUS_*` 全部独立。P-07+ 不修改 SG31 主轨，不以 SG31 未完成结论为前提。

## 1. 固定定义（不改）

- `H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`
- `Old = RicciConvergence`
- `New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`

均为冻结平滑层 `LorentzSpacetime`（`[Fact (finrank = 4)]`）上的定义；C1 `SingularityLab/Geometry/P07PlusSpec.lean` 只把它们重命名为 `HFixed/OldFixed/NewFixed`。

## 2. 目标

同一实际时空 `S` 使 `H S ∧ New S ∧ ¬ Old S`，且：至少一条完整 timelike 仿射测地线；至少一条完整 null 仿射测地线；`TimelikePlateauAverage` 作用在非空完整 timelike 族上；`NullHalfLinePlateauAverage` 作用在非空完整 null 族上；至少一条相关测试线上 `Ric(G',G')` 实际为负；负值被同一测试线其他区段平均补偿；chronology、CausalGeneric、HPTrapping 都在同一 `S`；不依空测试族；不拼接不同模型、度规或测试线。

透明 Props：`P07PlusNonemptyTimelike`、`P07PlusNonemptyNull`、`P07PlusNegativeRicciOnTestLine`、`P07PlusTimelikeCompensation`、`P07PlusNullHalfLineCompensation`、`P07PlusSameSpacetimePackage`、`P07PlusWitness`、`P07PlusWitnessIncomplete`、`P07PlusCandidateElimination`。Expected 只登记类型，不预设 witness 存在。

## 3. 候选检查顺序（解析筛选先于 Lean）

实际度规 → Γ、Riemann、Ricci → 完整 timelike 测地线 → 完整 null 测地线 → 测试族非空 → Ricci 负值 → timelike 全线平均 → null 双向半线平均 → chronology → CausalGeneric → HP trapping → 同一时空联合见证。记录于 `notes/P07PLUS_DIGEST.md`。

## 4. 边界

- SG13 只登记为 P-07 CLOSED / VACUOUS_STRICTNESS；SG16 平面波只是非空平均补偿控制（`¬CausalGeneric`）；SG14 只排除全实数平直 FLRW。
- 整条 null 线总积分非负 ≠ `NullHalfLinePlateauAverage`；后者按定义检查每条完整 null 线、每个起点、两个方向。
- 不得用 ANEC/AWEC/Tipler/Fewster 条件替换 `New`。

## 5. 状态输出

- 无可信候选 ⇒ `P-07+ = OPEN_WITH_CONTROLS`（不得写"接近关闭"）。
- 同一实际时空完整满足全部条件 ⇒ `WITNESS_CLOSED`。
- 证明当前固定定义下非空见证不可能 ⇒ `IMPOSSIBILITY_CLOSED`。

## 6. 本轮可证的结构约束（来自冻结 SG-06 定理，不是 witness）

`hawking_penrose_halfline : H ∧ New ⇒ ¬ IsCausallyComplete`，故任一 P-07+ witness 必须因果不完备，同时含完整 timelike 与 null 测试线；因此所有因果完整的自然候选（完整 FLRW、平面波、Minkowski）一律不可能是 witness，不论其平均条件如何。
