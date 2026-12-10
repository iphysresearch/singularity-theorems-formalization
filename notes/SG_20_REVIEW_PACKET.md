# SG-20 审查包：一般实际 C² 时空的跨图测地偏离——平行运输、Jacobi 初值与连续潮汐矩阵桥

日期：2026-11-03（Asia/Shanghai）。状态：全部完成（提交方自审；有效验证 V2=`c231a2b` / 唯一有效正式运行 `sg20_run2` `FINAL VERDICT: PASS (steps + structure)`）；本文件为文档冻结 N 的一部分。

合同：`/home/disk/lean-work/SingularityLab-SG19-Review-and-SG20-20261103/SG20_CONTRACT.md`（SHA256 `adaa51163b513b0b088f9d6bcc89187b020b04ca0cb51e27e57e42ac27e1d261`；行号索引 `notes/SG20_DIGEST.md`）。基线 D=`00a1f63cfa489feeab211e399d669a7959809517`（SG-19 已审；post-seal 记录后继 `52ca709` 保留未 reset），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a…`。
SG-19 审查（任务包 `REVIEW.md`）：数学接受、无必要补证；开发稿 sorry/trace_state 流程偏差保留，不回填、不授本轮例外。

<!-- SG20-SCIENCE:BEGIN -->
### 状态
全部完成（提交方自审）：合同第 4 节一般实际 C² 结果与第 5 节同一严格 C² 两图时空的时类/零类控制及两条强制负控制均已 Lean 证明；C1 `a3eb00d` 的 18 个透明具名 Prop 由 `audit/SG20Expected.lean` 18 条以生产定理逐条 exact 关闭，C1 后无修订；公理闭包仅 [propext, Classical.choice, Quot.sound]。有效验证 V2=`c231a2b`、运行 `sg20_run2`：258 步全部与预期一致、结构检查 0 失败、`FINAL VERDICT: PASS (steps + structure)`。此前 `sg20_run1`（V=`f1f1019`）258 步全部 PASS 但结构 FAIL：6 个名称含撇号的声明（`jacobiMatA'` 一族）的 `#print axioms` 行冻结检查器正则无法解析；V2 只改审计生成器（这 6 名不发请求，公理仍见逐常量审计条目）与类型附录措辞，数学零改动，run1 原样保留为失败历史。流程偏差如实保留：本轮曾有第二写会话（11-04 00:31 提交 `afa7981` 仅入 run1 记录，00:44 被用户中断，此后本会话为唯一写者），不称全程唯一写者。

### 唯一科学目标
依据合同 `SG20_CONTRACT.md`（SHA256 `adaa51163b513b0b088f9d6bcc89187b020b04ca0cb51e27e57e42ac27e1d261`）。对任意实际 `LorentzSpacetimeC2 E X`（任意有限维 E，X Hausdorff、第二可数、smooth atlas，每图只 C² 度量；结构字段仍恰为 SG-19 的 7 项，未新增任何 frame/解/曲率字段）及其任意实际跨图测地线 γ（I 非空开连通，不要求单 chart、有界或全 ℝ），建立整个 I 上的真实平行运输与 Jacobi 初值存在唯一、实际时类/零类平行标架，并把同一 g、同一 LC 联络与同一曲率的完整潮汐矩阵 K_ij = g(e_i, R(e_j,γ′)γ′) 接入矩阵 ODE 层：A′ = P、P′ = −KA、Kᵀ = K、tr K = Ric(γ′,γ′)。一般输入仅 g C²（Γ C¹、R/Ric 连续），不要求曲率 C¹ 或度量 C³。

### 一般结果
- 透明输入定义（C1 前，`C2AlongDefs`）：`AlongDiffAt`（度量无关：固定 chartAt E (γ t) 代表在 t 可微）、`covDA`（冻结基点 chart c = chartAt E (γ t)，对真实 chart-c 代表 rep c γ V 在 t 求导再加 Γ_c 项；不对随参数切换的 preferred 读数求导）、`riemA`、`ricA`、`CovDiff2At`、`ParallelAt`/`IsParallelAlong`（D_tV = 0）、`JacobiAt`/`IsJacobiAlong`（D_t²J + R(J,γ′)γ′ = 0）、`IsTimelikeFrameAlong`、`IsNullFrameAlong`、`jacobiMatA`/`jacobiMatA'`/`tidalA`、坐标 `LorentzMetricC2.IsJacobiField`。
- §4.1 曲率代数（同一 C² Γ/DΓ 的真实 R，只用 Dg、D²g 对称性、Γ、DΓ，无 D²Γ、无 DR）：`curvature_algebra`（`riem_antisymm`、`bianchi`、`g_riem_antisymm`（由 `compat_deriv` 微分度量相容）、`riem_pair`）。
- §4.3 坐标真线性系统：`jacobi_system`（`jacobiSys` 即 J′ = P − Γ(γ)(γ′,J)、P′ = −R(J,γ′)γ′ − Γ(γ)(γ′,P)，系数在 I 上连续；Jacobi 场解此系统且 P = covD J；开集上系统任意解满足 covD J = P 并为 Jacobi 场）。
- §4.1 chart 字典：`chart_dictionary`（任意 atlas chart e ∋ γ t：配对、曲率、Ricci（以真实坐标速度表示）、`AlongDiffAt` 可读于任意 chart、`rep_covDA`（经 SG-18 `ChartMapC3.covD_pullback` 沿实际 transition）、`parallelAt_iff_chart`；开子区间上 `isJacobiAlong_iff_chart`）；`along_germ`（germ、加法/数乘线性、限制）。
- §4.2 全区间平行运输：`parallel_transport`（任意 t₀ ∈ I、任意 v 存在；I 上由初值唯一（`IsParallelAlong.eqOn`，局部连续系数线性 ODE 唯一 + 开闭传播）；`exists_parallelAlong`（chart 内连续系数解经 trD 运输、度量无关 `glue_exists` 粘合到整个 I）；加法/数乘；配对在 I 上恒定；`vel γ` 平行（`IsSpacetimeGeodesic.parallel_vel`，由实际测地方程））。
- §4.3 全区间 Jacobi 初值问题：`jacobi_ivp`（任意 (J(t₀), D_tJ(t₀)) 存在于整个 I（`exists_jacobiAlong`：`LorentzMetricC2.exists_jacobi` 由真系统 + `Analysis.exists_linearODE` 求解并识别 P = covD J，再跨图粘合）；J 与 D_tJ 在 I 上唯一；有限线性组合）。未证明 J 由实际二参数测地变分生成。
- §4.4 标架（`finrank E = d+1` / `d+2` 显式保留；四维给 d=3 时类、d=2 零类 screen）：`timelike_frame`（单位类时速度 ⇒ 由实际 Lorentz signature 在 t₀ 构造正交单位屏 `FormAlg.exists_orthonormal_perp_timelike`；任意此类初始屏平行运输为整个 I 上的 `IsTimelikeFrameAlong`；速度单位性由 SG-19 守恒传播）、`null_frame`（非零零类速度 ⇒ `FormAlg.exists_null_frame` 给辅助零向量 l、g(k,l) = −1 与屏；平行运输保持零性、cross、双重正交、屏正交单位；速度在 I 上保持非零）。
- §4.4 潮汐矩阵桥：`tidal_timelike`、`tidal_null`（任意满足真实 frame 谓词的 e：K 各元在 I 上连续（`continuousOn_tidalA`）、Kᵀ = K（`tidalA_symm`，pair symmetry）、tr K = Ric(γ′,γ′)（`tidalA_trace_timelike`；零类 `tidalA_trace_null` 经对偶标架 (−l,−k,e) 迹，切向方向由 R(k,k)k = 0 与 g(k,R(·,k)k) = 0 消去）；Jacobi 列在 t₀ 与 γ′ 及 D_tJ 正交则沿 I 传播（`IsJacobiAlong.perp`），A′ = P（乘积法则）、P′ = −KA（Jacobi 方程 + 正交展开；零类分支 k 分量与 l 正确消去））。
- §4.4 矩阵初值：`matrixInit_timelike`、`matrixInit_null`（任意 A₀、P₀：J_j(t₀) = Σ A₀ᵢⱼ e_i、D_tJ_j(t₀) = Σ P₀ᵢⱼ e_i 的实际 Jacobi 列，正交于 γ′，A(t₀) = A₀、P(t₀) = P₀）；`point_source`（A(t₀) = 0、P(t₀) = 1，整个 I 上 A′ = P、P′ = −KA、Kᵀ = K、Wronskian AᵀP − PᵀA = 0（现有 `MatrixODE.wronskian_const`））。
- §4.5 旧 smooth 一致性（单向）：`toC2_alongBridge`（旧 smooth S 经 SG-19 `toC2`：covDA/riemA/ricA 相等、parallel/Jacobi/时类/零类标架谓词等价、A/P/K 相等）；一般核心不依赖此桥（核心模块闭包不含 `C2AlongBridge`）。
- 时间定向：SG-20 一般定理的陈述与证明均不使用 `timeField`（新核心模块中无 `timeField` 出现）。

### 控制
- 同一 SG-19 `TwoChart.S`（Carrier、H、atlas {eMinus, ePlus}、polynomial shear P(t,x,y,z) = (t,x+t²,y,z)、严格 C² 度量 −dt² + a(t)²dx² + dy² + dz²，a = 1+|t|³）。物理场经 `toPref`/`physField`（`phys (chartAt p)` 实际导数之逆）读入 preferred chart：eMinus 读 w、ePlus 读 DP w（`rep_physField`）；`covDA_physField` 经 SG-18 pullback 律把实际 covDA 识别为物理 covD 的 preferred 读数。
- 时类 γ_T = `gamma`（H⁻¹(s e₀)，跨两图）：`control_timelike`——物理 (e₁/a, e₂, e₃) 为全 ℝ 实际平行正交标架（`tFrame_isTimelikeFrame`）；J = 物理 e₁ 为实际 Jacobi 场，D_tJ = 物理 (a′/a)e₁，t₀ = 0 数据 (e₁, 0)，经一般 `IsJacobiAlong.eqOn` 识别为该初值的唯一解（`tJ_unique`）；列 A = (a,0,0)、P = (a′,0,0)；完整实际 K = diag(−a″/a, 0, 0)（`tidalA_gamma`），tr K = −6|s|/(1+|s|³) = Ric(γ′,γ′)，K₁₁(1) = −3（非平坦）；列族 (e₁,e₂,e₃) 的 A = diag(a,1,1)、P = diag(a′,0,0) 满足 A′ = P、P′ = −KA（调用一般 `tidal_timelike`）；点源实例（调用一般 `point_source`）。
- 零类 γ_N = `gammaN`（H⁻¹(s(e₀+e₂))，跨两图，−1 < s < 1 同时落两图，γ_N 2 ∉ eMinus、γ_N(−2) ∉ ePlus）：`control_null`——全 ℝ 实际仿射零类测地线（`gammaN_isSpacetimeGeodesic`，两图读数经一般 SG-18 iff），速度 = 物理 k = e₀+e₂ 经实际 chart 导数读入、非零、范数 0；l = 物理 (e₀−e₂)/2、屏 (e₁/a, e₃) 为实际平行零标架（cross = −1、g(l,l) = 0、屏正交单位，`nFrame_isNullFrame`）；J = 物理 e₁ 的 Jacobi、(e₁,0) 数据与一般唯一识别；K = diag(−a″/a, 0)（`tidalA_gammaN`）、屏列 (a,0)/(a′,0)、tr K = 同一实际 Ric(k,k) = −6|s|/(1+|s|³)（一般 `tidalA_trace_null`）；列族 (e₁,e₃) 的 A = diag(a,1)、P = diag(a′,0) 满足矩阵方程；点源实例。
- 负控制一（`negative_trace`）：同一时空、同一 γ_T 上实际 tr K = 实际 Ric(γ′,γ′)（一般迹桥），而实际 `ricA` 经实际 Ricci pullback 律识别为 SG-17 严格 Ric₀₀(s e₀)（`ricA_gamma_eq`，非迹计算）；tr K 连续且在 0 不可微（SG-17 `not_differentiableAt_ricci_line`），同时标架/Jacobi/矩阵方程在全 ℝ 成立——核心未暗加曲率 C¹ 或 g C³。
- 负控制二（`negative_velocity`）：γ_T 的实际切向量 = 物理 e₀ 的 preferred 读数且在全 ℝ 平行，任意 atlas chart 的固定 chart 代表处处可微；但其原始 preferred E 读数（t<0 为 e₀，t≥0 为 e₀+2t e₁，第 1 分量 = s+|s|）在 0 不可微（`not_differentiableAt_vel_gamma`）。
- 这些实例只检验一般几何理论与正则性预算，不是 H/Old/New 完整前提包见证。

### C1 链
- C1 = `a3eb00d`（2026-11-03 21:33 +08）：`SingularityLab/Geometry/SG20Spec.lean` 18 个透明具名 Prop（一般 14 条、控制 4 条含两负控制），C1 前仅有输入构造模块（`C2AlongDefs`、`C2TwoChartFieldDefs`），无主证明；规格经 `lake build` 实际 typecheck（`logs/sg20_dev/spec1.log`）。
- C1 之后生产证明（M1 `c69c1c7` … M12 `c59435b`）；`audit/SG20Expected.lean` 18 条，每条类型即 C1 具名 Prop 原样，以生产定理直接证明；C1 后无任何修订（`SG20Spec.lean` 与 C1 blob `a5a09585…` 逐字相同，身份检查强制）。
- 正式运行链：V=`f1f1019` → `sg20_run1` 结构 FAIL（保留，`afa7981`）→ V2=`c231a2b`（仅审计生成器/类型附录工具改动）→ `sg20_run2` PASS → N → D。
- 开发纪律（提交方陈述，与保留日志一致）：本轮未生成含 sorry/admit/axiom/trace_state 的 Lean 开发稿；全部失败或被取代的 dev 构建日志随包（`logs/sg20_dev/`：along1、frame1、tframe1、nframe1 为真实类型错误，local1/para1/cov1/tframe2/nframe2/mat1 为 lint 警告后重建）。工具阶段（M12 之后、V 之前）删去 `C2AlongMain` 一条未用的 `C2AlongBridge` import（使核心闭包不含桥），属源改动并在 V 前提交。

### 未闭
- P-03 仍 OPEN（只记 C² 沿线 parallel/Jacobi/潮汐矩阵子项进展）；P-07=CLOSED/VACUOUS_STRICTNESS 不变；P-07+ 仍 OPEN；固定 H/Old/New 未改。
- 不在本轮：有限阶 C¹ flow/初值依赖、每个 Jacobi 场由实际测地变分生成、指数映射、共轭点非极大性/指标形式、因果主干、原三触发、C² HP 根；不称完整 C² HP、曲率必发散、一般完备性、非空完整 H 严格放松或数学新颖。
- 审查边界：提交方自审；无独立内核复跑或隔离重建；增量构建，未清缓存。
<!-- SG20-SCIENCE:END -->

## 1. 合同逐项映射

| 合同条款（`notes/SG20_DIGEST.md` 行号） | C1 Prop | 生产定理 | 模块 |
|---|---|---|---|
| §4.1 曲率代数 | `CurvatureAlgebra` | `curvature_algebra` | C2AlongLocal / C2AlongMain |
| §4.3 真线性系统 | `JacobiSystem` | `jacobi_system` | C2AlongLocal / C2AlongMain |
| §4.1 chart 字典 | `ChartDictionary` | `LorentzSpacetimeC2.chart_dictionary` | C2Along / C2AlongMain |
| §4.1 germ/线性/限制 | `AlongGerm` | `LorentzSpacetimeC2.along_germ` | C2Along / C2AlongMain |
| §4.2 平行运输 | `ParallelTransport` | `LorentzSpacetimeC2.parallel_transport` | C2Along / C2AlongMain |
| §4.3 Jacobi 初值 | `JacobiIVP` | `LorentzSpacetimeC2.jacobi_ivp` | C2Along / C2AlongMain |
| §4.4 时类标架 | `TimelikeFrame` | `LorentzSpacetimeC2.timelike_frame` | C2AlongFrame / C2AlongMain |
| §4.4 零类标架 | `NullFrame` | `LorentzSpacetimeC2.null_frame` | C2AlongFrame / C2AlongMain |
| §4.4 潮汐（时类） | `TidalTimelike` | `LorentzSpacetimeC2.tidal_timelike` | C2AlongFrame / C2AlongMain |
| §4.4 潮汐（零类） | `TidalNull` | `LorentzSpacetimeC2.tidal_null` | C2AlongFrame / C2AlongMain |
| §4.4 矩阵初值 | `MatrixInitTimelike` / `MatrixInitNull` | `matrixInit_timelike` / `matrixInit_null` | C2AlongFrame / C2AlongMain |
| §4.4 点源 | `PointSource` | `LorentzSpacetimeC2.point_source` | C2AlongFrame / C2AlongMain |
| §4.5 旧 smooth 一致性 | `OldBridge` | `LorentzSpacetime.toC2_alongBridge` | C2AlongBridge |
| §5.1 时类控制 | `ControlTimelike` | `TwoChart.control_timelike` | C2TwoChart* / C2TwoChartControl |
| §5.2 零类控制 | `ControlNull` | `TwoChart.control_null` | C2TwoChart* / C2TwoChartControl |
| §5.3(1) 迹非 C¹ 负控制 | `NegativeTrace` | `TwoChart.negative_trace` | C2TwoChartMatrix / C2TwoChartControl |
| §5.3(2) preferred 速度负控制 | `NegativeVelocity` | `TwoChart.negative_velocity` | C2TwoChartMatrix / C2TwoChartControl |

## 2. 依赖边界（运行 `logs/sg20_run1/audit.log`）

- SG-AUDIT PASS：导入闭包 192 个 SingularityLab 模块、6075 常量（4595 公开列出），全部公理闭包 ⊆ 标准三；SG-AUDIT-LOCAL PASS（审计文件 27 常量，无公理声明）；SG-DEP-PRIVATE PASS。
- SG-DEP PASS：SG-20 共 20 模块 458 常量；120 个核心常量不达 smooth LorentzMetric / LorentzSpacetime / chart-change / 模型 / 控制 / 桥 / flow / HP 常量；冻结度量无关工具实到 54 个，全部在复用白名单内；Lorentz/LeviCivita 代数常量 70；182 个控制常量只落在核心 + SG-17/18/19 层 + 其目标 + 复用表（不达桥、旧 smooth Jacobi/AlongFrame、flow/HP）；27 个输入定义与 18 个 C1 目标不含任何 SG-20 生产定理；`LorentzSpacetimeC2` 字段恰为 SG-19 的 7 项；30 条一般定理正调用。
- SG-REG-INPUT PASS：26 条核心定理（任意模型空间、任意 charted X、任意 `LorentzSpacetimeC2` 或 C² chart 度量）共 475 个 binder：无 smooth 层、ChartChange、Minkowski、StrictC2、控制、flow/Nemytskii 或 Fact；无存在/唯一/EqOn/germ/最大性/Lipschitz 前提或已构造对象的正则性前提；2 个 CurveDiffAt/AlongDiffAt binder 仅涉测试曲线/场（一阶）；10 个显式维数等式（finrank = d+1 / d+2）；1 条桥定理为 smooth 降阶一致性陈述。
- 导入控制：`SG20ImportControl` PASS（只导入 `C2AlongMain`，闭包不含控制/目标/桥/模型/旧 AlongFrame/flow/HP 模块）；`SG20ImportNegative` 恰在 `toC2_alongBridge` 处失败（预期非零）；旧轮导入正负控全部按预期。
- 名称含撇号的 6 个 SG-20 声明不发 `#print axioms` 请求（冻结检查器正则限制），其公理见各自 `#sg_audit` 条目，均为标准三（`notes/SG_20_TYPES.md` 第 3 节注明）。

## 3. 证据边界（不得扩大）

- 一般核心只输入实际 `LorentzSpacetimeC2` 与已给测地线；frame 谓词只在潮汐/矩阵初值定理中作为“任意满足真实 frame 谓词的 e”出现，标架存在另由 `timelike_frame`/`null_frame` 证明，不作输入。
- 维数等式 `finrank E = d+1 / d+2` 显式保留；不据此宣称高维完整 HP。
- 控制只检验一般理论与正则性预算，不是 H/Old/New 完整前提包见证；不证明一般测地完备、完整 C² HP 或新平均条件预测。
- 无独立内核复跑/隔离重建；无远端 live HEAD 或生产 Git 祖先/时钟的独立认证。

## 4. 正式验证证据（提交方自审）

- 有效运行 `sg20_run2`：V2=`c231a2b722456312112a7024481a9ed6f93540ba`（RUN_INFO git_head 同此；启动时 porcelain 仅本运行日志未跟踪）；run_id `20261103T165216Z-744630-sg20_run2`；2026-11-04 00:52:16–01:55:39 +08；`FINAL VERDICT: PASS (steps + structure)`；`logs/sg20_run2.integrity.json` PASS、0 失败（258 命令行 = 258 清单行、无重复；SG20 审计 `#print axioms` 请求 325 = 输出 325；192 闭包模块各 1 次 elaboration）。
- 258 步全部与预期一致；18 项预期非零 = 16 个导入负控（SG06–SG20 各轮与 SG11R）+ autoImplicit + generic 负控，均在目标处失败；192 闭包模块（191 库 + root）0 诊断（`elab_logs_with_error_or_warning 0`）；模块覆盖 191/191；源校验 344 路径 pre/post 相同。`lake build` 8898 jobs 成功（增量构建；2 条 Replayed 的旧模块 `Try this` info，非 warning/error；非 pristine 重建）。
- 期待目标：`audit/SG20Expected.lean` 18 条 exit 0；回归：SG06–SG19 共 15 个旧审计（含 SG11R）与 SG11R–SG19 共 9 个旧期待类型全部 exit 0。
- 身份：`IDENTITY VERDICT: PASS`：171/171 非 root 旧模块 blob 相同（合同 171 OK），root 仅加 import，新增 20 库模块；旧 4217 个不同公开名（合同 4217 OK）0 缺失、0 打印类型变化，新增 369；`SG20Spec.lean` blob = C1 `a5a09585…`；旧 audit/脚本/CLAUDE.md/三锁 0 改动；Git 错误 ref 负控按预期失败。
- 禁用记号扫描 257 个 Lean 源 0 发现。
- 失败历史：`sg20_run1`（V=`f1f1019`，run_id `20261103T152543Z-697105-sg20_run1`）步骤 258/258 PASS、结构 FAIL（331 请求 / 325 可解析输出），原样随包。
- 边界：无独立内核复跑或隔离重建；无远端 live HEAD 或生产 Git 祖先/时钟的独立认证；增量构建，未清缓存。
