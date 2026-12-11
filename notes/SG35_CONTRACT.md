# SG35 合同与 C1 登记（2026-11-12；P-03 主线 Q2a，先于任何 SG35 证明）

## 0. 范围与起点

- 起点：SG34 N `282fac33`（sg34_run1 PASS）。本轮在 worktree `.claude/worktrees/sg35-q2a`（分支 `worktree-sg35-q2a`，基于 `282fac33`；后台会话隔离要求）进行；`.lake` 由主检出整体复制（非共享、非重建；Mathlib 锁不变）。
- 依据：用户 2026-11-12 SG35-Q2a 任务书（“C1 = 每轮事前登记，不是 C¹ 正则”）与同日独立效率指令；长期路线原文见 `notes/NEXT_ROUND_ROUTE.md`（本轮只做 Q2a，不追改该文件）。
- 本轮唯一目标 = **Q2a 曲面起点实际变分桥**：在同一实际 C² 时空 `S`、同一曲面 σ、同一法测地线 `γ = normalGeo S σ ℓ u₀`、同一焦点 `t₁` 与固定末端 `γ(b)` 上，构造一个**真实的分段变分**（起点始终在 σ：`σ(u₀ + s w)`；末端固定 `γ(b)`；中央曲线 γ；变分场 = 给定断场 `(V₁, V₂)`，含 SG34 G10 可容许负指标断场 `(Y_s + εW, εW)`），并证明**同一对象**（拼接曲线的规范化能量 `½∫g(ẋ,ẋ)`）的二阶导等于 SG34 曲面边界指标。
- 不做（登记为后续）：Q2b 纵向修正到实际分片 C¹ 类时曲线与局部未来类时曲线（未来方向届时相对 `timeField` 显式作前提并证明在修正后保持；本轮不使用时间定向、不加目标假设）；Q3–Q5；内向球 pre-focal（`b ≤ t₁`）all-field 锐性仍 OPEN。P-03 OPEN；P-07+ OPEN_WITH_CONTROLS；不声称弱化/创新。
- 冻结：SG34 与此前全部产物（根文件只追加 import；不改既有 Lean 文件、旧运行目录、旧隔离目录、旧 ZIP）。

## 1. 为什么需要新构造（正则缺口的精确说明）

- C² 度量下 Christoffel 为 C¹，测地流/指数映射只有 C¹。冻结 SG-04 `surfVar`（光滑层，`exp∘Φ = id` 的 C³ 起点修正）与任何基于 `log` 的起点修正在 C² 层只给 C¹，不足以得到能量二阶导。
- SG-23 径向族 `exp_{γ(t)}(sV(t))` 的二阶变分经 s 方向 Jacobi ODE 得到（不需 exp 的 C²），但其起点曲线 `s ↦ exp_{σ(u₀)}(s∂_wσ)` 只与 σ 相切（Ctl-20：离开球面）。SG-33 法族起点在 σ 但末端不固定（Ctl-20）。
- 本轮构造：σ 附近用**图卡多项式片**（chart `c = chartAt E (σ u₀)`，对参数仿射/多项式，`g` 为 C² 故能量对 s 为 C²），在 `τ` 处与冻结 SG-23 径向片**精确拼接**（拼接修正 `joinCorr` 取径向 s-测地线本身）；之后用径向片到 `γ(b)`。

## 2. C1 登记（`SingularityLab/Geometry/SG35Spec.lean`；只 import `SG34Spec`；只含定义）

根文件追加 `import SingularityLab.Geometry.SG35Spec`。dev：`logs/sg35_dev/spec_dev1.*`、`spec_dev2.*`（根 import 后）rc 0、0 输出；`spec_scan.*` 0 发现。

### 2.1 构造（透明）

- `startCorr σ u₀ w s = c σ(u₀+sw) − c σ(u₀) − s ∂_wσ`；`joinCorr S σ ℓ u₀ V τ s = c(radialVar γ V s τ) − c(γ τ) − s V_c(τ)`（`V_c = rep c γ V`）；
- `headRead … s t = c(γ t) + s V_c(t) + (1 − t/τ) startCorr s + (t/τ) joinCorr s`，`headVar = c⁻¹ ∘ headRead`；
- `surfStartVar … τ t₁ s t`：`t ≤ τ` 取 `headVar`，`τ < t ≤ t₁` 取 `radialVar γ V₁ s t`，`t > t₁` 取 `radialVar γ V₂ s t`（每个 s 一条拼接曲线）；
- `surfStartEnergy … b s = curveEnergyC2 (surfStartVar … s) 0 b`（规范化 `½∫₀^b g(ẋ,ẋ)`，同一对象）；
- SG34 断场：`focalBroken₁ = screenFocal + ε conjCorrector P 0 t₁ b`、`focalBroken₂ = ε conjCorrector P 0 t₁ b`、`focalAlpha = g(D_tY_s, D_tY_s)(t₁)`、`focalBetaP = I(W;0,t₁) + I(W;t₁,b)`；
- 结论谓词（只用于结论）：`C1CurveAt`、`IsSurfaceStartVariation`（起点在 σ、末端 `γ(b)`、两处拼接相等、拼接曲线在 `[0,b]` 连续且在三段闭区间上分别等于 C¹ 片、中央曲线 γ、变分场 `(V₁,V₂)`、`E(0) = 0`、`E′(0) = 0`、`E″(0) = Q`）。

### 2.2 预期二阶变分（人工推导，登记前）

`E″(0) = Σ I(V_i) + g(A,γ′)|_{b} − g(A,γ′)|_{0}`（规范化 ½；`A = D_s∂_sF(0,·)`；逐点恒等式 `½∂_s² g(∂_tF,∂_tF)|₀ = g(D_tV,D_tV) − g(R(V,γ′)γ′,V) + g(D_tA,γ′)` 不需测地条件，只用 compat、`compat_deriv`、`DΓ`/`Γ` 对称、`g_riem_antisymm`；测地条件只用于 `∫g(D_tA,γ′) = [g(A,γ′)]`）。`A(b) = 0`（固定末端）；`A(τ) = joinCorr″(0) + Γ(V_c,V_c) = 0`（径向 s-测地线）；`t₁` 处两径向片同一 s-曲线，拼接项相消；`A(0) = D²(c∘σ)(w,w) + Γ(∂_wσ,∂_wσ)`，`−g(A(0),ℓ) = −II_ℓ(w,w) = χ(w,w)`（冻结 SG32 G1 `chiForm v w = −nullSecondFF w v`）。故 `E″(0) = surfaceIndex`。

### 2.3 目标（任意实际 S）

| 编号 | 名称 | 内容 |
|---|---|---|
| G12 | `HeadSecondVariation` | 曲面前提、`V` 沿 γ C¹、`V(0) = ∂_wσ`、`0 < τ ∈ D`、`γ([0,τ]) ⊆ c.source` ⇒ ∃δ：头片起点 `= σ(u₀+sw)`、`τ` 处 `= radialVar γ V s τ`、各切片 C¹；中央曲线 γ、变分场 V；`E₀′(0) = g(V,γ′)|₀^τ`；`E₀″(0) = I(V;0,τ) − II_ℓ(w,w)` |
| G13 | `SurfaceStartBridge` | 曲面前提、`V₁,V₂` 沿 γ C¹、`0 < t₁ < b ∈ D`、`V₁(0) = ∂_wσ`、`V₁(t₁) = V₂(t₁)`、`V₂(b) = 0` ⇒ 存在小 τ₀（`γ([0,τ]) ⊆ c.source`），且对每个 `0 < τ < t₁` 满足图卡包含的 τ 存在 δ 使 `IsSurfaceStartVariation … (surfaceIndex w V₁ V₂ t₁ b)`（不需正交假设） |
| G14 | `FocalSurfaceVariation` | SG34 G10 全部前提 ⇒ ∃ 平行 P（`P(t₁) = −D_tY_s(t₁)`），SG34 断场 `(Y_s+εW, εW)`（`ε = conjEps α β′`）的曲面指标 `= −2εα + ε²β′ < 0`，且对小 τ 被实际曲面起点变分实现（`E″(0) = −2εα + ε²β′`），小 `s ≠ 0` 时拼接曲线能量 < 0 |
| G15 | `TrappedSurfaceVariationPackage` | 冻结 G5/G11 前提 ⇒ 同一标架下：焦点分支（`t₁ ≤ d/(−θ)`）中对每个 `b ∈ D, b > t₁` 存在可容许断场（C¹、⊥γ′、端点/拼接条件）`Q = surfaceIndex < 0` 且被实际曲面起点变分实现、负能量切片；或沿 ℓ 正向仿射参数不完备 |
| 根 | `SG35MainRoot` | G12 ∧ G13 ∧ G14 ∧ G15 |

预定路线（绑定文件检查依赖边）：G12 用新的 C² 图卡逐点恒等式（`compat`/`compat_deriv`/`DΓ_symm`/`g_riem_antisymm`）、积分号下求导、`gA_chart`/`riemA_chart`/`rep_covDA` 图卡换算、冻结 `normalGeo_geod`/`weingartenBridge` 无关；G13 用 G12、冻结 `radialSecondVariation`（SG-23 EnergyProps）、`weingartenBridge`（χ = −II）、`gBase_ell_tan`、`normalGeo_null`；G14 用冻结 `surfaceFocalIndex`（SG34 G10）+ G13；G15 用冻结 `trappedFocalIndexPackage`（SG34 G11）+ G13。

### 2.4 控制（实际 C² Minkowski `Smink`，单位球，`d = 2`，`w = uStd 0`）

人工核算（登记前）：`γ_in(t) = (t,0,0,1−t)`、`γ_out(t) = (t,0,0,1+t)`；径向片为直线，`joinCorr = 0`；`startCorr(s) = (0,0,0,k(s))`，`k = √(1−s²) − 1`。头片（`[0,τ]`）z 速度 `∓1 − k/τ`，故 `E(s) = ½s²∫v′² ± k + k²/(2τ)`（内向取 +，外向取 −）。`b = 2` 断场 `∫₀²v′² = 67/121 + 12/121 = 79/121`。

| 编号 | 名称 | 内容 |
|---|---|---|
| Ctl-16 | `CtlSurfaceStartNumbers` | 内向、`τ = 1/2`、`t₁ = 1`、`b = 2`：起点在球面、末端 `γ(2)`、`E(s) = (79/242)s² + k + k²`、`E″(0) = −42/121`——直接计算（归一化核对） |
| Ctl-17 | `CtlFocalZeroEnergy` | 内向焦点场 `(1−t)∂σ` 到焦点 `γ(1)`（`τ = 1/4`、分点 `1/2`）：`E(s) = s²/2 + k + 2k²`、`E″(0) = 0`——直接 |
| Ctl-18 | `CtlOutgoingEnergy` | 外向反控：同一场 `E(s) = s²/2 − k + 2k²`、`E″(0) = 2 > 0`——直接 |
| Ctl-19 | `CtlBoundarySign` | `χ(w,w) = −1`、`II_ℓ(w,w) = 1`、`I = 79/121`、`surfaceIndex = −42/121 = I + χ`，且 ≠ `I − χ`、`I`、`2(I+χ)`、`(I+χ)/2`——直接 |
| Ctl-20 | `CtlNaiveEndpoints` | 端点负控：SG-23 径向族起点 `(0,s,0,1)` 不在球面（s ≠ 0）；SG-33 法族 `s ↦ normalVar s 2` 不固定 `γ(2)`（`0<|s|<1`）——直接 |
| Ctl-21 | `CtlJunctionMismatch` | 拼接负控：`V₁(t₁) ≠ V₂(t₁)`、`s ≠ 0` ⇒ 两径向片在 `t₁` 处点不同——直接 |
| Ctl-22 | `CtlSurfaceVariationConsumer` | 消费者（须经 G15）：内向球焦点 `t₁ = 1`，`b = 2` 有实际曲面起点变分 `E″(0) < 0`、负能量切片 |
| Ctl-23 | `CtlOutgoingNoNegEnergy` | 外向反控（经 G13 + 冻结 SG34 `ctlOutgoingNoNegIndex`）：一切可容许断场的曲面起点变分 `E″(0) ≥ 0` |

直接控制（Ctl-16–21）放 `SG35Ctl.lean`（只 import `SG35Spec` 与冻结控制文件，不 import SG35 主证明），先于主证明编译；Ctl-22/23 与合取放 `SG35CtlConsumer.lean`。负控（V 时，预期失败）：边界符号取 `+II`（即 `I − χ`）、末端不固定（`V₂(b) ≠ 0` 仍声称固定）、拼接不等仍声称连续、归一化 ×2、伪依赖边、sorry 公理闸。

## 3. 规则与验证

同 SG34（C1 后不改 `SG35Spec.lean`；三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC；显式路径提交；单次正式运行 `sg35_run1` 含工程外新隔离 clean build、绑定/依赖/公理审计、负控、逐模块 leanchecker、新根 `leanchecker --fresh`、olean 同一性对照 `sg34_run1`；独立只读语义复核；不 push/上传/删除/改依赖/改他工程；重型步骤等持续容量）。若 G12 的正则/桥在本轮不能闭合，如实登记具体缺口（哪一步、哪条引理），不冒充完成，不改 C1 目标以迁就证明（必要修正另行登记为 C1b）。
