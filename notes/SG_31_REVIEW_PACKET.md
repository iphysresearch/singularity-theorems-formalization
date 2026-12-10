# SG31 审查包（本轮 14 件之一）

## SG29R 科学块（R_N，已封存）

R_D `e7ab0d97db2dfe7639d52b3aaf61cfacb7641272`；`/home/disk/lean-work/SingularityLab_SG29R_review.zip`
66582795 B SHA256 `1ab261d4be42b2fa752e16ad2c42ec0f7b2d80c2f743c4efb91b76eecd639636`。

## SG30 科学块（SG30_N，已封存）

SG30_D `823bebe6ab01a71b72e49889bcdc3bab8de516b2`；`/home/disk/lean-work/SingularityLab_SG30_review.zip`
71073148 B SHA256 `263266364645d266e2c884f81e5faf3ba2e7405b5c849848afb17cf6a2e4c409`。

## SG31 科学块（SG31_N）

<!-- SG31-SCIENCE:BEGIN -->
### 状态

合同口径内完成（M1–M4 与四项控制全部 Lean 证明；SG-31 正式运行 `sg31_run3` 与 P-07+ 正式运行 `p07plus_run2` 于同一冻结 V 均为 `FINAL VERDICT: PASS (steps + structure)`）；完成范围限于下列结果的字面陈述，“未闭”所列不在其内。

### 唯一科学目标

同一实际 C² `LorentzSpacetimeC2`（同一度量 / Levi-Civita 联络 / 曲率 / Jacobi 方程 / null 屏幕）上的聚焦桥：沿实际测地线的 Ricci 条件（冻结的 `PlateauAverageNonneg` 平均条件，或段上 Ricci 下界预算）+ genericity（`tidalA ≠ 0`）或初始收缩数据 ⇒ 实际内部共轭点（`IsConjugateAlong`，见证为非切向的非平凡实际 Jacobi 场）或 null 屏幕焦点。合同 SHA256 `a8a9fbb0b62a9351…`；基线 SG30_D `823bebe`。

### 一般结果

- `detZeroConjTimelike`、`detZeroConjNull`：平行标架中点源 Jacobi 矩阵在 `b > a` 处 det = 0 ⇒ 实际 `IsConjugateAlong γ I a b`（null 情形另给 Jacobi 场 `J'`，`J'(a) = J'(b) = 0`、屏幕分量非零且 `D_tJ'(a) ∉ ℝγ'(a)`）；`tangentJacobiNoConj`：`D_tJ(a) ∈ ℝγ'(a)` 且 `J(a) = J(b) = 0` 的 Jacobi 场恒为零（切向场不产生共轭）；`genericTidalIff`：genericity ⟺ 实际 `tidalA ≠ 0`。
- `c2ActualTimelikeFocusing`、`c2ActualNullFocusing`：定义于全 ℝ 的类时 / 非零 null 测地线，`PlateauAverageNonneg (ricA γ)` 且某点 generic ⇒ γ 为 `IsMaximalSpacetimeGeodesic`（域 ℝ）且存在实际共轭对 `a < b`（null 情形见证 Jacobi 场非切向）。
- `budgetFocusingTimelike`、`budgetFocusingNull`、`surfaceDataFocalNull`、`surfaceDataFocalTimelike`：初始收缩 `θ = −dκ`、连续权重 `α` 下的 Ricci 下界 `−dα ≤ ricA` 与预算 `∫α < κ`、`1 ≤ (κ − ∫α)(t₂ − t₁)` ⇒ `(t₁, t₂]` 内实际共轭点（点源）或焦点（曲面型数据 `B₀`）。
- `c2ActualFocusingConsumer`（HP (3.23)(ii) 型初始数据）：`IsMaximalSpacetimeGeodesic G D` 的实际最大仿射域 D 上的 null 测地线，`t₁` 处 `C2ReconvergingAt`（展开 `θ₁ < 0`），`t ≥ t₁` 时 `ricA ≥ 0` ⇒ 或存在 `b ∈ D`，`t₁ < b ≤ t₁ + d/(−θ₁)`、`[0,b] ⊆ D`、`IsConjugateAlong G D 0 b`，且对每个 `c > b`（`CCPiece G 0 c`）与包含 `G([0,c])` 的任一开集 `C` 都有 `¬ LengthMaxIn`；或 D ⊆ `{t < t₁ + d/(−θ₁)}`。
- `completeFocusNoMax`：全 ℝ 上因果非零测地线在平均 Ricci + 一点 generic 下有实际共轭对 `a < b`，且任何严格越过 `b` 的 `CCPiece` 段在任何开集内都不是 `LengthMaxIn`（与 SG-30 `maximalCausalNoInteriorConjugate` 只按矛盾方向组合，未反用）；`sg31MainRoot` 为以上六条在同一 `S` 上的合取。

### 控制

`Spw`（平面波 `q ≡ 2`）上：`ctlPWTimelike30PK`（类时轴 `gamT` 最大、`Ric = 2`、共轭对 `(0, π)`）、`ctlPWNull30PK`（null 轴 `gamN` 同）、
`ctlNonGenericK`（`∂_v` 方向处处不 generic）、`ctlRootsOnSpw`（主根在 `Spw` 上的实例）。

### C1 链

C1 提交 `e622c2015f85b0631ccc61b117e2b1a543d1aa39`（`SG31Spec` 13 个通用目标与构造先于任何证明）；`audit/SG31Expected.lean` 共 34 条 example（17 项事前登记：13 通用 + 4 控制；17 项证明后由生产定理以逐字相同类型闭合）。

### 未闭

P-03 OPEN；全局因果 / 极限曲线、最大测地线对任意初始数据的存在实现（consumer 以声明的最大仿射域为输入）、trapped surface 的 `B₀` 识别、三触发到真实不完备、完整 C² HP 定理。P-07+ OPEN_WITH_CONTROLS（独立轨道，见 P-07+ 包）。
<!-- SG31-SCIENCE:END -->

## 流程披露（2026-11-10 22:20 +08；科学块不变）

- 唯一已跑正式运行 `sg31_run1`（V `ad41971`）`FINAL VERDICT: FAIL (steps rc=1, structure rc=1)`，原因与修复见 `notes/SG_HANDOFF.md` SG-31 节；目录原样保留。
- 审计新增前提输入审计 `#sg31_regularity_inputs`（13 目标 / 179 binder），逐目标豁免 10 处全部打印（`Exists` genericity/非退化、`IsMaximalSpacetimeGeodesic` 声明域、`ContinuousOn α` 调用方权重）。审阅者可在 `audit.log` 的 `[reg-input]` 行逐条核对。
- `continuousOn_tidalA'` 改名 `continuousOn_tidalA_diag`（SG31Budget 内部引理；类型不变），使审计首部“无撇号名”为真。

## 流程披露（2026-11-11 03:00 +08；科学块不变）

- `sg31_run2`（V2 `51000fb`）`FINAL VERDICT: PASS (steps + structure)`，但被 V3 替代：V2 的交付工具（打包器/外层/路径表/重放基线）在 D 阶段必然失败，而打包器要求 D 的脚本与 V 逐字相同。V2→V3 只改交付脚本、两个 verify 脚本注释与 P-07+ 审计文件名；Lean 源、C1、Expected、`audit/SG31Audit.lean` 均未改。
