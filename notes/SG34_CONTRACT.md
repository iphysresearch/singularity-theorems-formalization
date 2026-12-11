# SG34 合同与 C1 登记（2026-11-11；P-03 主线有界任务 Q1，先于任何 SG34 证明）

## 0. 范围与起点

- 起点：SG33 N 记录提交（SG33 正式验收后）。依据：用户 2026-11-11 约 21:50 补充；主线登记 `notes/P03_MAINLINE.md`（缺口链 Q1–Q5、明确假设、非空控制、文献对照）。
- 本轮唯一目标 = **Q1 曲面焦点指标核心**：沿 SG32/33 同一最大类光法测地线 `γ = normalGeo`（最大域 `D = normalDom`），焦点组合 `Y = Σ c_a J_a`（`Y(t₁) = βγ′(t₁)`、`c ≠ 0`、`0 < t₁ ∈ D`）给出曲面边界指标形式的零值（焦点处）与负方向（焦点之后任一 `b ∈ D`），并打包进冻结 SG32 G5 二择一、对接 SG33 实际变分。
- 不做（登记为 Q2–Q5）：曲面边界指标与实际曲面起点变分二阶变分的等同；纵向修正到实际类时曲线；任何未来方向陈述；全局因果、极限曲线、闭 trapped surface 紧性、Cauchy 面论证、真实（全局）不完备、完整 C² HP；θ 与基无关性。P-03 OPEN；P-07+ OPEN_WITH_CONTROLS；不声称弱化/创新。
- 冻结：SG33 与此前全部产物（根文件只追加 import；不改既有 Lean 文件、旧运行目录、旧隔离目录）。

## 1. C1 登记（`SingularityLab/Geometry/SG34Spec.lean`；只 import `SG33Spec`、`C2ConjDefs`；只含定义）

根文件追加 `import SingularityLab.Geometry.SG34Spec`。dev：`logs/sg34_dev/spec_dev1.*`（rc 0、0 输出；日志头因主机 `/dev/null` 异常缺 HEAD/toolchain，见 `notes/SG33_REPORT.md` §8）→ 包装器改为 `2>&1` 后 `spec_dev2.*` rc 0、0 输出、头部完整；`spec_scan.*` 0 发现。草稿曾在 `scratch/sg34/`（忽略目录）中只做类型检查，未写任何证明。

### 1.1 构造（透明）

- `focalComb J c = Σ c_a J_a`；
- `screenFocal S σ ℓ u₀ J c β t₁ = Σ c_a J_a + ((−β/t₁) t) γ′`（减去切向 Jacobi 场 `(β/t₁) t γ′`，在 `t₁` 处为 0）；
- `surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b = I(V₁; 0, t₁) + I(V₂; t₁, b) + χ(w, w)`（冻结 `indexForm`；边界项 `χ(w,w) = −II_ℓ(w,w)`，SG32 G1）。

### 1.2 目标（任意实际 S）

| 编号 | 名称 | 内容 |
|---|---|---|
| G9 | `SurfaceFocalScreen` | 曲面前提、正交基、曲面 Jacobi 场、`c ≠ 0`、`0 < t₁ ∈ D`、`Σc_aJ_a(t₁) = βγ′(t₁)` ⇒ `screenFocal` 是 D 上实际 Jacobi 场，初值 `∂_wσ`（`w = Σc_au_a`），`t₁` 处为 0，自身与 `D_t` 都 ⊥ γ′；`D_t screenFocal(t₁)` 不与 γ′ 共线且范数 > 0；**焦点处曲面边界指标为 0**：`I(screenFocal; 0, t₁) + χ(w,w) = 0` |
| G10 | `SurfaceFocalIndex` | 另设 `b ∈ D`、`t₁ < b` ⇒ 存在 D 上实际平行场 P，`P(t₁) = −D_t screenFocal(t₁)`；`W = conjCorrector P 0 t₁ b` C¹、⊥ γ′、`W(0) = W(b) = 0`、`W(t₁) = P(t₁)`；`ε = conjEps α β′ > 0`；对一切 ε 断场 `(screenFocal + εW, εW)` 在 `0` 处为 `∂_wσ`、在 `t₁` 处相接，曲面边界指标 `= −2εα + ε²β′`，且 `ε = conjEps α β′` 时 `< 0`；并且 `Σc_aJ_a` 是 SG33 `normalVar … w` 在含 `[0,b]` 的盒上的实际变分场 |
| G11 | `TrappedFocalIndexPackage` | 冻结 SG32 G5 全部前提 ⇒ 同一标架（整个 D）下：要么 G5 焦点分支 + 焦点处曲面边界指标为 0 + 存在 `b ∈ D, b > t₁` + 对每个这样的 b 存在可容许断场（C¹、⊥ γ′、`V₁(0) = ∂_wσ`、`V₁(t₁) = V₂(t₁)`、`V₂(b) = 0`）其曲面边界指标 < 0；要么沿 ℓ 正向仿射参数不完备（`D ⊆ (−∞, d/(−θ))`） |
| 根 | `SG34MainRoot` | G9 ∧ G10 ∧ G11 |

预定路线（绑定文件检查依赖边）：G9 用冻结 `jacobi_add_tangent`、`IsJacobiAlong.sum`、`b0EqChi`（⊥）、`exists_adaptedFrame`、`tangent_jacobi` + `IsJacobiAlong.eqOn₂`（非共线）、`pos_of_perp_null_not_mem`、`hasDerivAt_gA_covDA_jacobi`（分部积分）、`gA_zero`；G10 用 G9、`exists_parallelAlong`、`conjCorrector`/`conjEps`、`indexDensity_add_smul`、SG33 `normalVarRegular`；G11 用冻结 `trappedNormalDichotomy`、G9、G10。

### 1.3 控制（实际 C² Minkowski `Smink`，单位球，`d = 2`）

人工核算（登记前）：内向 `J_a = (1−t)∂_aσ`；`c = (1,0)`、`w = uStd 0`、`v = ∂_wσ = (0,1,0,0)`：`Y(1) = 0`（β = 0），`D_tY = −v`，`α = 1`，`I(Y;0,1) = 1`，`χ(w,w) = −1`；`b = 2`、`P ≡ v`、`W = t(2−t)v`、`β′ = ∫₀²(2−2t)² = 8/3`、`ε = 1/(8/3+1) = 3/11`，断场曲面指标 `= ∫₀¹(−1+(6/11)(1−t))² + (9/121)(4/3) − 1 = 67/121 + 12/121 − 1 = −42/121 = −2ε + ε²·8/3`；外向 `J_a = (1+t)∂_aσ`，`I(Y;0,t) + χ = t|c|² + |c|²`。

| 编号 | 名称 | 内容 |
|---|---|---|
| Ctl-12 | `CtlFocalZeroIndex` | 内向球：`Y = (1−t)∂σ`、`Y(1) = 0·γ′`、`screenFocal = Y`、`D_t = −∂σ`、`I(Y;0,1) = 1`、`χ(w,w) = −1`（焦点处零指标；锐性：`b = t₁` 时不为负）——直接计算 |
| Ctl-13 | `CtlFocalIndexNumbers` | 内向球、`b = 2`：`β′ = 8/3`、`ε = 3/11`、断场曲面指标 `−42/121`——直接计算 |
| Ctl-14 | `CtlFocalIndexConsumer` | G11 在内向球上触发（须经一般定理）：焦点时刻 1；`b = 2` 存在可容许断场其曲面指标 < 0 |
| Ctl-15 | `CtlOutgoingIndex` | 外向反控：`c ≠ 0`、`t > 0` 时 `Y(t)` 不与 γ′ 共线，`I(Y;0,t) + χ(w,w) = (1+t)(c₀²+c₁²) > 0` |

直接控制（Ctl-12/13/15）放 `SG34Ctl.lean`（只 import `SG34Spec` 与冻结 SG32/SG33 控制文件，不 import SG34 主证明），先于主证明编译；Ctl-14 与合取放 `SG34CtlConsumer.lean`。负控（V 时，预期失败）：声称内向球断场曲面指标 ≥ 0、声称外向球焦点零指标、伪依赖边、sorry 公理闸、`skipKernelTC` 内核注入。

## 2. 规则与验证

同 SG33（C1 后不改；三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC；显式路径提交；单次正式运行含工程外新隔离 clean build、绑定/依赖/公理审计、负控、逐模块 leanchecker、新根 `leanchecker --fresh`、olean 同一性对照 `sg33_run1`；独立只读语义复核；不 push/上传/删除/改依赖/改他工程；重型步骤等持续容量、串行）。
