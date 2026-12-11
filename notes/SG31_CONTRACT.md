# SG31 合同（主轨：实际 C² 聚焦桥；2026-11-10，用户口头任务书原文见 `notes/SG_HANDOFF.md` SG31 段）

工程 `/home/disk/lean-work/Prove2Me-SingularityLab`，分支 `singularity-lab`，Lean v4.33.1 / Mathlib `0df444a`。SG30 封存基线：SG30_D `823bebe`，后继 `4ad6bde`；SG31 开工 HEAD `0bbd6eb`（仅 notes 提交）。

## 1. 唯一主科学目标

建立一个真实的 C² 聚焦桥：把**同一个**实际 C² Lorentz 时空 `S : LorentzSpacetimeC2 E X` 的实际测地线上的 Ricci / genericity / 初始收缩数据，转化为该测地线上的实际内部共轭点（点-点）或类光 screen 焦点。本轮**不**宣称完整 C² Hawking–Penrose 定理。

## 2. 必须建立并证明的链条（对应 C1 `SingularityLab/Geometry/SG31Spec.lean`）

1. 测地线、连接 `Γ`、曲率 `riem`/`ricci`、Jacobi 场、frame、screen 全部来自同一 `S`（SG-19/SG-20 词汇：`IsSpacetimeGeodesic`、`covDA`、`riemA`、`ricA`、`IsTimelikeFrameAlong`、`IsNullFrameAlong`、`jacobiMatA`、`jacobiMatA'`、`tidalA`）。
2. 类时：真实 timelike Jacobi / 指标形式（`MatrixODE.index_nonneg_point_source`、`tidal_eq_zero_of_index_avg`，以 `tidalA`/`ricA` 为输入）。
3. 类光：真实 screen 商（parallel null frame `(k,l,e)`，screen 矩阵 `tidalA γ e`，`ricci_null` 迹恒等式）；共轭场减去切向 Jacobi 场 `μ(t−a)γ'` 后 `D_tJ(a) ∉ ℝγ'(a)`（`DetZeroConjNull`），且 `TangentJacobiNoConj` 证明 `J = fγ'` 型场永不给出共轭。
4. 仿射参数：全部结论用 `IsSpacetimeGeodesic γ univ`（完整）或 `IsMaximalSpacetimeGeodesic G D`（真实最大域）表达；`C2ActualFocusingConsumer` 的不完备分支为 `∀ t ∈ D, t < t₁ + d/(−θ₁)`（最大仿射域有上界），不是坐标有限。
5. 使用 SG30 的 `MaximalCausalNoInteriorConjugate`（长度最大 ⇒ 无严格内部共轭）作反证方向的消费者；**不**从该结论逆推聚焦。
6. 实际几何消费者：`C2ActualFocusingConsumer`（HP (3.23)(ii) 型：沿最大类光测地线的实际 point-source screen 张量在 `t₁ > 0` 非退化且 `θ(t₁) < 0`，加 `Ric(G',G') ≥ 0` 于 `D ∩ [t₁,∞)`），结论：真实最大域内的共轭点 `(0,b)`、`b ≤ t₁ + d/(−θ₁)`、`[0,b] ⊆ D`，并经 SG30 得到任何真包含 `[0,b]` 的段都不是任一开集内的长度最大者；否则 `D` 向未来有界（真实仿射不完备）。控制实例：`SG23Spec.Spw`（`q ≡ 2`）的类光轴 `gamN` 在 `t₁ = 3π/4` 的实际数据 `θ = −2`。
7. 共轭点位置：`C2ActualTimelikeFocusing`/`C2ActualNullFocusing` 给出 `a < b` 且 `IsConjugateAlong γ univ a b`；`CompleteFocusNoMax` 给出共轭对与任何真包含段的非最大性。

## 3. M1–M4

- M1 `C2ActualTimelikeFocusing`：完整实际类时测地线（任意常负速度）、`PlateauAverageNonneg (ricA γ)`（弱于逐点 `Ric ≥ 0`）、沿线某点 genericity ⇒ 实际共轭对。
- M2 `C2ActualNullFocusing`：完整非零类光测地线、同样平均条件与 genericity ⇒ 实际共轭对，且共轭场 `D_tJ(a) ∉ ℝγ'(a)`。
- M3 `C2ActualFocusingConsumer` + `BudgetFocusingTimelike/Null` + `SurfaceDataFocalNull/Timelike`（曲面型初值 `A(t₀)=1, P(t₀)=B₀`, `tr B₀ = −dκ` ⇒ 焦点）。
- M4 `SG31MainRoot` = `DetZeroConjTimelike ∧ DetZeroConjNull ∧ C2ActualTimelikeFocusing ∧ C2ActualNullFocusing ∧ C2ActualFocusingConsumer ∧ CompleteFocusNoMax`；控制模型 `SG31CtlSpec`。

## 4. 不得冒充完成

只有标量 ODE、只有矩阵模型、只有自由指定曲率、只有平面波控制、只有局部测地线、只有有限段无最大域说明、只有形式接口无实际实例——均不算 SG31 完成。若只有抽象指标形式桥而无实际几何消费者 ⇒ PARTIAL。

## 5. 未闭（本轮不做）

Ricci/能量条件到几何 `Ric ≥ 0` 的 C² 物质桥；全局因果与极限曲线；最大测地线实现；嵌入 trapped surface 的 `B₀` 识别；三触发到真实不完备；完整 C² HP；P-03 仍 OPEN。

## 6. 规则

C1 先于证明登记并提交；`autoImplicit=false`；公理仅 `{propext, Classical.choice, Quot.sound}`；禁 sorry/admit/axiom/native_decide；核心模块不得 import 平滑层 `LorentzSpacetime`（`Geometry/Spacetime`、`Along`、`AlongODE`、`Frame` 只用登记的度规无关工具）；控制只用既有模型 `Spw`；Expected/Audit/verify/autosave/package/outer 独立于 P-07+（共享同一冻结 V）。
