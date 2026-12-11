# SG32 主线合同与 C1 登记（2026-11-11，先于任何主线证明）

## 0. 范围与起点

- 起点：HEAD `0958696c`（SG32-P0 N 记录；P0 证明提交 V `5a12bfe1`）。`AGENTS.md` 在本工程不存在；项目指令以 `CLAUDE.md` 为准。
- 本轮唯一目标：嵌入（局部参数化）类空余维 2 曲面的**初始光学数据识别桥 `B₀ = χ`**，沿类光法测地线（冻结 SG-22 `maxGeo` 最大仿射域），并把它喂给冻结 SG-31 `SurfaceDataFocalNull` 得到“焦点或未来仿射不完备”二择一。
- 不做：全局因果、极限曲线、闭 trapped surface 作为紧嵌入子流形的整体结构、三触发到实际不完备、完整 C² HP；不开下一轮。
- 状态不变：P-07+ = `OPEN_WITH_CONTROLS`；P-03 = OPEN；SG31-R 的 PARTIAL 与 S3 登记时序缺陷是历史结论，不回写。冻结 SG31/SG32-P0 全部产物（只在根文件追加 import）。

## 1. C1 登记（本提交；任何主线证明之前）

文件 `SingularityLab/Geometry/SG32Spec.lean`（import `SG31CtlSpec`、`C2CompactBase`；独立 typecheck `logs/sg32_dev/spec_c1.20261111T061805Z.2017067.log` rc 0、0 输出；`lean_source_scan` 0 发现）；根文件追加一行 `import SingularityLab.Geometry.SG32Spec`。只含定义（无 theorem）。

### 1.1 约定（全部来自冻结 SG-19/20/22/31 词汇）

- 时空：任意实际 `S : LorentzSpacetimeC2 E X`（度规只 C²，Γ 只 C¹），`finrank E = d + 2`（余维 2），签名 `(−,+,…,+)`。
- 曲面：局部参数化 `σ : (Fin d → ℝ) → X`，基点 `u₀`，`p = σ u₀`；一律在 **`c = chartAt E p`**（p 的首选图，也是法测地线在参数 0 的首选图，故 `gA`/`covDA` 在 0 处用同一图）中读取：`surfRead = c ∘ σ`、`gBase = g_c(c p)`、`surfTan w = D(c∘σ)(u₀) w`。
- 类光法场：`ℓ : (Fin d → ℝ) → E` 为图 `c` 中分量。不假设未来定向（桥对任一类光法向成立）。
- 协变导数：`D_tV = V′ + Γ(γ′,V)`；`∇_wℓ = Dℓ(u₀)w + Γ(∂_wσ, ℓ(u₀))`（`nullWeingarten`，可含沿 ℓ 分量 ω）。
- 第二基本形式：`II_ℓ(v,w) = g(ℓ, D²(c∘σ)(v,w) + Γ(∂_vσ,∂_wσ))`（SG-02 约定）；**`χ(v,w) = g(∂_vσ, ∇_wℓ)`**（`chiForm`）；矩阵 `χ_ab = χ(u_a,u_b)`；**`θ = tr χ`**（`nullExpansion`；对正交基即类光膨胀，`= −Σ II_ℓ(u_a,u_a)`，与 SG-02/SG-04 一致）。`θ < 0` 为 trapped 型。
- 标架：冻结 `IsNullFrameAlong`（`k = γ′`、`g(k,l) = −1`、screen 正交归一）；Jacobi 矩阵 `A_ab = g(e_a,J_b)`、`P_ab = g(e_a,D_tJ_b)`（第一指标为标架、第二为列）；`θ(A,P) = tr(P A⁻¹)`（冻结 `theta`）。
- 测地线：`normalGeo = maxGeo p ℓ(u₀) 0`、`normalDom = maxDom …`（初点 p、首选图初速 ℓ(u₀)、仿射参数 0；最大性相对整个 X）。端点条件：焦点分支要求 `t₁ ∈ D`、`[0,t₁] ⊆ D`、`0 < t₁ ≤ d/(−θ)`；不完备分支 `∀ t ∈ D, t < d/(−θ)`。Ricci 前提只沿该母线未来部分：`∀ t ∈ D, 0 ≤ t → Ric(γ′,γ′) ≥ 0`。

### 1.2 正则性与曲面前提 `IsNullNormalSurfaceAt S σ ℓ u₀`

(i) `σ u ∈ c.source` 于 u₀ 邻域；(ii) `c∘σ` 在 u₀ 处 `C²`；(iii) `ℓ` 在 u₀ 处 `C¹`；(iv) 类空浸入：`w ≠ 0 ⇒ g(∂_wσ,∂_wσ) > 0`；(v) **邻域上** `g(ℓ,ℓ) = 0` 且 `g(ℓ, D(c∘σ)(u)w) = 0`；(vi) `ℓ(u₀) ≠ 0`。
说明：桥只用 u₀ 处的 σ 二阶 jet、ℓ 一阶 jet 与 (v) 的邻域恒等式；整体嵌入性（单射/同胚到像）不使用、不假设——结论对局部浸入同样成立，嵌入曲面是特例。流形层“嵌入子流形”结构未形式化（参数化即输入）。(v) 必须是邻域条件：Ctl-5 证明只在 u₀ 处成立时 χ 可以不对称。

`IsOrthonormalTangent u`：`g(∂_{u_a}σ, ∂_{u_b}σ) = δ_ab`。`IsSurfaceJacobi u J`：`J_a` 在整个 `normalDom` 上是实际 Jacobi 场，`J_a(0) = ∂_{u_a}σ`，`D_tJ_a(0) = ∇_{u_a}ℓ`。

### 1.3 五个一般目标（任意实际 S）

| 编号 | 名称 | 内容 |
|---|---|---|
| G1 | `WeingartenBridge` | `χ(v,w) = −II_ℓ(w,v)`；`II_ℓ` 对称；`χ` 对称；`g(ℓ,∇_wℓ) = 0` |
| G2 | `AdaptedNullFrame` | `0 ∈ D`、`γ(0) = p`、`γ′(0) = ℓ(u₀)`、γ 在 D 上最大且类光；存在正交切基；任一正交切基是**整个 D 上**实际平行类光标架在 0 处的 screen，且伙伴 `l(0)` 与曲面正交；曲面 Jacobi 场存在 |
| G3 | `NullNormalVariation` | 对 D 内每个紧段 `[0,T]` 与方向 w：从 `σ(u₀+sw)` 出发、图 c 初速 `ℓ(u₀+sw)` 的实际类光法测地线族（每条是其最大测地线的限制）在 `(L,R) ⊇ [0,T]` 上的实际变分场是中心测地线上的 Jacobi 场，`J(0) = ∂_wσ`、`D_tJ(0) = ∇_wℓ`；同初值的 Jacobi 场在该区间与之相等 |
| G4 | `B0EqChi` | 适配标架下 `A(0) = 1`、**`P(0) = χ`（`B₀ = χ`）**、`χᵀ = χ`、`θ(A(0),P(0)) = tr χ`；`J_a ⊥ γ′`、`D_tJ_a ⊥ γ′` 于整个 D；`D_tJ_a(0) = Σ_b χ_ba e_b(0) + ω_a γ′(0)`，`ω_a = −g(l(0),∇_{u_a}ℓ)` |
| G5 | `TrappedNormalDichotomy` | `θ < 0`、未来 Ric ≥ 0 ⇒ 存在适配标架使：要么 `t₁ ∈ (0, d/(−θ)]`、`[0,t₁] ⊆ D`，冻结 `IsNullFocalForData S γ D e χ 0 t₁` 成立且实际曲面 Jacobi 场有非零组合在 `t₁` 落入 `ℝγ′`；要么 `D ⊆ (−∞, d/(−θ))` |
| 根 | `SG32MainRoot` | G1 ∧ … ∧ G5 |

预定证明路线（由绑定文件机器检查依赖边）：G1 仿 SG-02 `weingarten_secondFF`（C² σ 的 Hessian 对称 + `compat` + `Γ_symm`）；G2 用 `maxGeo_spec`、`FormAlg.exists_orthonormal_of_posDef`、`exists_null_frame` 代数修正得伙伴、`transport_nullFrame`、`exists_jacobiAlong`；G3 用冻结 SG-22 `compact_segment`（`VariationProps`）+ `maxGeo_spec` + `IsJacobiAlong.eqOn`；G4 用 G1 与 `null_expand`、`IsJacobiAlong.perp`；G5 用 G2/G4 与**冻结 `surfaceDataFocalNull`**（`α = 0`、`κ = −θ/d`、`t₂ = d/(−θ)`），切向修正 `tangent_jacobi` + Jacobi 唯一性。

### 1.4 控制（实际 C² Minkowski `Smink`，E4 全局图，d = 2）

- `Smink = (globalSpacetime minkowski …).toC2`；单位球北极图参数化 `sphS u = (0, u₀, u₁, √(1−u₀²−u₁²))`；内向 `ellIn = (1, −x)`、外向 `ellOut = (1, x)`；平面 `planeP`、仅在 0 处类光法的 `ellP = (1,0,u₀,1)`；`uStd` 标准基。
- 人工核算（登记前）：Γ = 0、R = 0；`∂_aσ(0) = e_{a+1}`；`∇_wℓIn = −∂_wσ` ⇒ `χ = −1`、`θ = −2`、`d/(−θ) = 1`；法测地线 `(t,0,0,1−t)`，D = ℝ；曲面 Jacobi 场 `(1−t)e_{a+1}`，`t = 1` 全部为零、`(0,1)` 内无焦点（**锐性**）；外向 `χ = 1`、`θ = 2`、`(1+t)e_{a+1}` 于 t > 0 无焦点；`ellP`：`∂₁ℓ = e₂` ⇒ `χ_{10} = 1 ≠ 0 = χ_{01}`，`g(ellP u, ellP u) = u₀²`。

| 编号 | 名称 | 内容 |
|---|---|---|
| Ctl-1 | `CtlSphereIn` | 前提、正交基、`χ = −1`、`θ = −2`、`D = univ`、`γ(t) = (t,0,0,1−t)`、`Ric = 0` |
| Ctl-2 | `CtlSphereSharp` | 曲面 Jacobi 场 `= (1−t)∂_aσ`；`J(1) = 0`；`(0,1)` 内无焦点 |
| Ctl-3 | `CtlSphereConsumer` | G5 全部前提成立（非空真）；不完备分支为假；`(0,d/(−θ)]` 内焦点时刻必为 1；冻结焦点概念在 `t₁ = 1` 成立（证明须经 G5 一般定理） |
| Ctl-4 | `CtlSphereOut` | 反控：`χ = 1`、`θ = 2`、t > 0 无焦点、二择一结论为假（`θ < 0` 不可去） |
| Ctl-5 | `CtlNonNormal` | 必要性：点态前提全成立而邻域前提失败，`χ` 不对称 |

负控（预期失败，核对失败原因）：错号 `χ = +1`、过早焦点 `J(1/2) = 0`、伪依赖边、sorry 公理闸、`skipKernelTC` 内核注入。

## 2. 规则

- C1 文件提交后不改；如需改，新文件 + 披露。`autoImplicit=false`；公理仅三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控文件除外，不进库）。
- 不改任何既有 Lean 文件（根文件只追加 import）；不改封存包、旧运行目录、P0 产物；显式路径提交（不用 `-A`）；不 push/上传/发布/改依赖/改其他工程。

## 3. 验证计划

1. 证明提交后冻结 V。
2. 单次正式运行（项目锁 `scripts/sg08r_harness.sh`）：HEAD==V/干净、C1 未变、Lean 变更范围、源码绑定、禁用词扫描、工程外隔离克隆 clean build、新模块 0 warning、绑定检查（`example` 闭合、根双向 iff、依赖边、全部新声明公理 ⊆ 三公理）、负控、新模块逐模块 `leanchecker`、**含 P0 与 SG32 新模块的新根 `leanchecker --fresh SingularityLab` 全闭包重放**（不以旧闭包 + 新模块冒充新根 `--fresh`）、始末 HEAD 不变。
3. 运行后只读结构检查（派生检查器，报告写 run 目录外），`FINAL_VERDICT.txt` 合成两者。
4. 一次独立只读语义复核（本地子代理，只给源码与合同）；修复后复查。
5. 资源：主机 96 核、启动前 load ≈ 78–96；重型步骤（clean build、`--fresh`）前复查容量，串行、低并行度执行，不并发重型跑批。
