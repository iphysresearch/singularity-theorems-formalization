# SG33 合同与 C1 登记（2026-11-11，先于任何 SG33 证明）

## 0. 范围与起点

- 起点：HEAD `7332b6f5`（SG32 N 记录，最终 SG32）。`AGENTS.md` 在本工程不存在；项目指令以 `CLAUDE.md` 为准（已读）。已读 `notes/SG_HANDOFF.md` 顶部、`notes/SG32_REPORT.md`、`review/sg32/SEMANTIC_REVIEW.md`。
- 先前未发送的“打包 SG32 交付包供验收”已经用户批准登记并清除，**未提交、不是本轮任务**；本轮不打包。
- 本轮唯一目标：只闭合 SG32 复核登记的两个导出缺口，且用**同一个** SG32 局部类光法测地线变分与最大域构造：
  - **L1**：G3 未导出实际变分的联合 C¹ 与各条测地线类光；
  - **L2**：G3 与 G5 未打包为“焦点组合即方向 `Σ c_a u_a` 的实际变分的变分场”。
- 不做：时间定向/“未来”表述（无已证定向前提）；闭 trapped surface（紧嵌入子流形）；θ 与正交基无关性；全局因果/HP；不开 SG34。
- 状态不变：P-03 = OPEN；P-07+ = OPEN_WITH_CONTROLS。冻结 SG32 与此前全部产物（根文件只追加 import；不改任何既有 Lean 文件、旧运行目录、旧隔离目录）。

## 1. C1 登记（本提交；任何 SG33 证明之前）

文件 `SingularityLab/Geometry/SG33Spec.lean`（只 import `SG32Spec`；只含定义，无 theorem）；根文件追加 `import SingularityLab.Geometry.SG33Spec`。dev：`logs/sg33_dev/spec_dev1.*`（缺 `(E := E)` 失败，保留）→ `spec_dev2.*` rc 0、0 输出；`spec_scan.*` 0 发现。

### 1.1 构造（透明；不含结论）

全部沿用 SG32 对象：任意实际 `S : LorentzSpacetimeC2 E X`；曲面 `σ`、类光法场 `ℓ`（图 `c = chartAt E (σ u₀)` 中分量）、`normalGeo = maxGeo (σ u₀) (ℓ u₀) 0`、`normalDom = maxDom …`、冻结 `IsNullNormalSurfaceAt`/`IsOrthonormalTangent`/`IsSurfaceJacobi`/`surfTan`/`nullWeingarten`/`chiMat`/`nullExpansion`。

- `normalVel σ ℓ u₀ w s = trD c (chartAt E σ(u₀+sw)) σ(u₀+sw) (ℓ(u₀+sw))`：图 c 读数为 `ℓ(u₀+sw)` 的首选图初速（实际转移导数）。
- **`normalVar S σ ℓ u₀ w s = maxGeo (σ(u₀+sw)) (normalVel … s) 0`**：方向 w 的实际类光法测地线变分；第 s 条 = 冻结 SG-22 最大测地线（起点 `σ(u₀+sw)`、图 c 初速 `ℓ(u₀+sw)`、仿射参数 0）。
- `normalVarDom … s = maxDom (σ(u₀+sw)) (normalVel … s) 0`：第 s 条的最大域。
- 结论谓词（只出现在结论中）：`NormalVarBox S σ ℓ u₀ w L R δ`：`L < 0 < R`、`(L,R) ⊆ normalDom`、`δ > 0`；对 `|s| < δ`：`(L,R) ⊆ normalVarDom s`、第 s 条在其最大域上最大、起点 `σ(u₀+sw) ∈ c.source`、图 c 初速 `ℓ(u₀+sw)`、**在其整个最大域上类光**；**任一 atlas 图 e 中相读数 `(s,t) ↦ phaseRead e (normalVar …) s t` 在盒内落入 `e.source` 的每点联合 C¹**（冻结 SG-22 `VariationProps` 的 C¹ 子句形式）；`varField (normalVar …)` 是沿 `normalGeo` 在 `(L,R)` 上的实际 Jacobi 场，`J(0) = ∂_wσ`、`D_tJ(0) = ∇_wℓ`；`normalDom` 上同初值 Jacobi 场在 `(L,R)` 上与之相等。`IsG3Witness …`：冻结 SG32 `NullNormalVariation` 存在量词体的逐字拷贝（绑定文件以 `Iff.rfl` 检查）。

### 1.2 目标（任意实际 S）

| 编号 | 名称 | 内容 |
|---|---|---|
| G6 | `NormalVarIdentity` | 同一对象：`normalVel … 0 = ℓ u₀`、**`normalVar … w 0 = normalGeo`**、**`normalVarDom … w 0 = normalDom`**（字面相等，一切 w，无前提）；任何具 G3 切片数据（`(L,R) ∋ 0` 上实际测地线、起点 `σ(u₀+sw) ∈ c.source`、图 c 初速 `ℓ(u₀+sw)`）的族在 `(L,R)` 上等于 `normalVar` 且 `(L,R) ⊆ normalVarDom s`，变分场在 `(L,R)` 上相同；在曲面前提下，**冻结 SG32 G3 的任一见证**（`IsG3Witness`）对小 `|s| < δ' ≤ δ` 与 `normalVar` 重合且变分场在 `(L,R)` 上相同 |
| G7 | `NormalVarRegular` | 闭合 L1：曲面前提下，对 `[0,T] ⊆ normalDom`（`T ≥ 0`）与任一 w，存在 `T < R` 的盒使 `NormalVarBox` 成立 |
| G8 | `FocalVariationPackage` | 闭合 L2：冻结 SG32 G5 的全部前提（`finrank = d+2`、`d > 0`、曲面前提、正交切基 u、`tr χ < 0`、`Ric(γ′,γ′) ≥ 0` 于 `normalDom ∩ [0,∞)`、曲面 Jacobi 场 J）⇒ 存在**整个 `normalDom` 上**的适配平行类光标架 (n,e)，`e_a(0) = ∂_{u_a}σ`，使：要么 `t₁ ∈ normalDom`、`0 < t₁ ≤ d/(−θ)`、`[0,t₁] ⊆ normalDom`、冻结 `IsNullFocalForData S normalGeo normalDom e χ 0 t₁`（同一标架、`B₀ = χ`）、`c ≠ 0`、`Σ c_a J_a(t₁) = β γ′(t₁)`，**且** `w = Σ c_a u_a` 满足 `∂_wσ ≠ 0`，存在 `t₁ < R` 的盒使 `NormalVarBox … w` 成立、`varField (normalVar … w) = Σ c_a J_a` 于 `(L,R)`、`varField (normalVar … w)(t₁) = β γ′(t₁)`；要么 `normalDom ⊆ (−∞, d/(−θ))`（**沿 ℓ 的正向仿射参数不完备**；不使用时间定向）且对一切 w `normalVar … w 0 = normalGeo`、`normalVarDom … w 0 = normalDom` |
| 根 | `SG33MainRoot` | G6 ∧ G7 ∧ G8 |

预定证明路线（绑定文件机器检查依赖边）：G6 用 `trD_self`、`vel_eq_trD_deriv`、`maxGeo_spec`；G7 用冻结 SG-22 `compact_segment`（`FamilyProps` 第 4 子句 `vel = trD …`、`VariationProps` 的联合 C¹ 子句——SG32 G3 证明中丢弃的两条）、`maxGeo_spec`、`gA_vel_chart`、`gA_vel_const`、`JacobiAt.congr`、`covDA_congr`、`IsJacobiAlong.eqOn`，并把 compact_segment 的族在盒上识别为 `normalVar`；G8 直接调用冻结 `trappedNormalDichotomy`（G5）与 G7、`IsJacobiAlong.sum`。

### 1.3 控制（实际 C² Minkowski `Smink`，单位球 `sphS`，d = 2；先于主证明登记）

人工核算：`chartAt = refl`、`trD = id` ⇒ `normalVel = ℓ(sw)`；直线是测地线 ⇒ `normalVar … s t = σ(sw) + t ℓ(sw)`、最大域 `univ`；内向 `ℓ_in = ev0 − σ` ⇒ `t = 1` 时所有切片交于 `(1,0,0,0)`；变分场 `(1−t)∂_wσ`；外向 `(1+t)∂_wσ`；`transVar w s t = σ(sw) + t ℓ_in(0)`：变分场 `∂_wσ`、`D_tJ(0) = 0 ≠ ∇_wℓ = −∂_wσ`，`t = 1` 处为 `(1, sw₀, sw₁, √(1−s²|w|²) − 1)`。

| 编号 | 名称 | 内容 |
|---|---|---|
| Ctl-6 | `CtlVarSphereIn` | 显式公式、最大域 `univ`、**t = 1 全部切片交于 (1,0,0,0)**、中心切片 = `normalGeo`、图相读数在 `(0,t)` 联合 C¹（直接计算） |
| Ctl-7 | `CtlVarFieldIn` | 变分场 `= (1−t)∂_wσ`（直接由显式族计算，不经 Jacobi 理论） |
| Ctl-8 | `CtlPackageConsumer` | G8 在内向球上触发（须经一般定理）：前提成立；焦点 `t₁ = 1`；`1 < R` 的盒、打包变分场 = `Σ c_a J_a`、在 `t₁ = 1` 为 0 |
| Ctl-9 | `CtlMismatchVar` | 反控（以新变分顶替构造变分）：`transVar` 是同起点、同中心切片的实际类光测地线族，但 `D_tJ(0) = 0 ≠ ∇_wℓ`、变分场恒为 `∂_wσ`（w ≠ 0 时 t = 1 不为 0，而 `normalVar` 的为 0），且 s ≠ 0 时在 t = 1 与 `normalVar` 不同 |
| Ctl-10 | `CtlEndpointIn` | 端点/域：`d/(−θ) = 1 ∈ normalDom`；w ≠ 0 时变分场与 γ′ 共线 ⇔ `t = 1`（闭右端点 `d/(−θ)` 恰被达到） |
| Ctl-11 | `CtlVarSphereOut` | 外向反控：显式族、变分场 `(1+t)∂_wσ`、t ≥ 0 从不与 γ′ 共线 |

直接控制（Ctl-6/7/9/10/11）放 `SG33Ctl.lean`（只 import `SG33Spec` 与 `SG32Ctl`，**不 import SG33 主证明**），先于主证明编译；消费者 Ctl-8 与合取放 `SG33CtlConsumer.lean`（import 主证明）。

负控（V 时，预期失败，核对原因；只证明该证明尝试失败，反驳来自 Ctl-9/10/11）：过早焦点（声称打包变分场在 t = 1/2 为 0）、新变分顶替（声称 `transVar` 变分场在 t = 1 为 0）、伪依赖边、sorry 公理闸、`skipKernelTC` 内核注入。

## 2. 规则

- C1 文件提交后不改；如需改，新文件 + 披露。`autoImplicit=false`；公理仅三公理；禁 sorry/admit/axiom/native_decide/unsafe/extern/implemented_by/skipKernelTC（负控文件除外，不进库）。
- 不把结论藏进定义/结构字段；`NormalVarBox`/`IsG3Witness` 只作结论或冻结体拷贝。不以抽象变分假设代替构造变分；最大区间与标架必须与 `normalDom`/G5 标架一致。
- 显式路径提交（不用 `-A`）；不 push/上传/删除/改依赖/改全局或他工程。

## 3. 验证计划

1. 证明提交后冻结 V。
2. 单次正式运行（项目锁）：HEAD==V/干净、C1 未变、Lean 变更范围（只新增 SG33 文件 + 根追加 import）、源码绑定、禁用词扫描、工程外**新**隔离克隆 clean build（0 warning）、新进程 elaboration、绑定检查（`example` 闭合、根 `Iff.rfl`、`IsG3Witness` 与冻结 G3 体 `Iff.rfl`、同一对象 `rfl`、依赖边、全部新声明公理 ⊆ 三公理）、负控、新模块逐模块 `leanchecker`、**新根 `leanchecker --fresh SingularityLab` 全闭包**、olean 同一性（既有模块 = `sg32_run2` 记录）、始末 HEAD 不变。
3. 运行后只读结构检查（报告写 run 目录外），`FINAL_VERDICT.txt` 合成两者；失败保留原目录，修正后新 tag。
4. 一次独立只读语义复核（本地子代理，只给合同与源码）；修正后重跑受影响检查。
5. 资源：主机重载（用户观测 ~99%）；重型步骤（clean build、`--fresh`）等持续空闲容量，串行、低并行，不中断他人任务。
