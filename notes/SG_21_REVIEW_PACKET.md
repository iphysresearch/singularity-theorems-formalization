# SG-21 审查包：一般实际 C² 时空的共同局部 C¹ 相流与真实 Jacobi 变分实现

日期：2026-11-04（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分。

合同：`/home/disk/lean-work/SingularityLab-SG20-Review-and-SG21-20261104/SG21_CONTRACT.md`（SHA256 `b80ba17a0eb55fee36583dba92b28a6a99b30fe81652055fd40018b3c3ffef39`；行号索引 `notes/SG21_DIGEST.md`）。基线 D2=`be98f276f74ad2124134c6ec64f6b5778232b936`（SG-20 已审；post-seal 记录后继 `ed922a9` 保留未 reset），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a…`；autoImplicit=false。
SG-20 审查（任务包 `REVIEW.md`）：完整数学合同接受、无数学补证待办；第二写会话、run1 结构 FAIL、SG20_AUTOSAVE 索引遗漏（本轮已追加勘误）保留为历史，不回填、不授本轮例外。

<!-- SG21-SCIENCE:BEGIN -->
### 状态
全部完成（提交方自审）：合同 §3–§4 共同局部 C¹ 相流与真实初值导数、§5 X 值相族/输出图相读数/实际变分 = Jacobi/任意 Jacobi 场局部实现、§6 同一严格 C² 两图时空的位置与速度变化正控制、t₀=1 Γ 修正及两条强制负控制均已 Lean 证明；C1 `ad7a91d` 的 11 个透明具名 Prop 由 `audit/SG21Expected.lean` 11 条以生产定理逐条 exact 关闭，C1 后无修订；公理闭包仅 [propext, Classical.choice, Quot.sound]。有效验证 V2=`1853ffe`、正式运行 `sg21_run2` `FINAL VERDICT: PASS (steps + structure)`（278 步全部达预期，结构检查 0 失败）；此前 V=`b2cfb2a` 的 `sg21_run1` 亦 PASS，但外层打包工具缺陷（见 C1 链）致新 V2/新运行，数学零改动。流程偏差一项（scratch 文本稿含占位记号，已删、未编译，见 C1 链）。

### 唯一科学目标
依据合同 `SG21_CONTRACT.md`（SHA256 `b80ba17a0eb55fee36583dba92b28a6a99b30fe81652055fd40018b3c3ffef39`）。对任意实际 C² 度量（任意有限维 E、任意开放坐标域）与任意实际 `LorentzSpacetimeC2 E X`（结构字段仍恰为 SG-19 的 7 项）：在共同开放初值邻域 V 与共同非零时间区间 I 上构造实际喷流 G(x,v)=(v,−Γ(x)(v,v)) 的真实位置+速度**共同 C¹ 相流** Φ（任意初值速度，含 0/null/timelike/spacelike；任意 t₀）；同一 Φ 的真实初值 Fréchet 导数 Y 及其线性化喷流方程；X 值相族与任意输出图相读数；初值曲线的实际参数导数为 SG-20 Jacobi 场（正确 Γ 修正）；任意给定 Jacobi 场在任意 t₀ 附近的局部真实测地变分实现；同一严格 C² 两图时空 `TwoChart.S` 的位置/速度变化正控制与两条强制负控制。

### 一般结果
- 透明输入定义（C1 前，`C2FlowDefs`）：`phaseDom`（W=U×E）、`IsC1PhaseFlow`（只记录 ε>0、V 开 ⊆W、Φ(t₀,z)=z、值在 W、实际喷流时间方程、全 phase 映射在 I×V 共同 C¹；无变分方程/导数公式/Jacobi/唯一性字段，且在全部存在目标中只作为 ∃Φ 的结论出现）、`initDeriv Φ t z = fderiv (q ↦ Φ(t,q)) z`、`varPos`/`varVel`、`phaseCurve`、`phaseRead`、`varField`。
- 分析层（度量无关，不触几何）：`exists_c1_flow`——任意有限维空间上开集 W 的 C¹ 场 f：Mathlib Picard–Lindelöf 流（共同球内取值、初值 Lipschitz，`exists_flow_mem_closedBall`/`exists_local_setup`）；沿每条真实解解连续系数线性方程 Ŷ′=Df(α)Ŷ、Ŷ(t₀)=Id（`exists_linearODE_Icc`）；以两侧 Grönwall（`norm_le_sym`）与 Df 在紧球上的一致连续证明 ‖α y t−α x t−Ŷ x t(y−x)‖ ≤ θ‖y−x‖ 对 t 一致（`LocalFlowData.deriv_estimate`），故 Ŷ **是**同一流对初值的真实 Fréchet 导数（`hasFDerivAt_data`），Ŷ 在 I×V 联合连续（`Y_estimate`、`continuousOn_Y`），联合导数 DΦ(δ,h)=δ•f(Φ)+Ŷh（`hasFDerivAt_joint`），共同 C¹（`contDiffOn_flow`），整段共同区间唯一（`eqOn_of_solution`）。只用 f∈C¹：无 D²f、无 Schwarz/C³ 交换；不消费 `exists_smooth_solution`、旧 smooth flow、Nemytskii 或旧 C³ `IsGeodesicVariation.jacobi`（依赖审计强制）。
- §4 DG：`spray_derivative`（`sprayDeriv`：DG(x,v)(j,w)=(w,−DΓ(x)[j](v,v)−Γ(x)(w,v)−Γ(x)(v,w))，只用 Γ C¹）。
- §3–§4 相流：`local_phase_flow`（`exists_localPhaseFlow`：把 `exists_c1_flow` 用于实际喷流 G 与 W=U×E；位置为实际测地线且速度为其导数（`isGeodesic_of_spray`）；Y=`initDeriv` 为真实 Fréchet 导数、I×V 连续、Y(t₀)=Id、Y′h=DG(Φ)(Yh)；DΦ 分解；任意同初值喷流解在整个共同开区间与 Φ 相等）。
- §5.2 图层：`chart_variation`（`variation_of_flow`：任意 C¹ 初值曲线入 V 的各 slice 同区间测地、(s,t) 共同 C¹；(W,Z)=Y(zc′0)；W′=Z、Z′=−DΓ[W](v,v)−Γ(Z,v)−Γ(v,Z)；D_tW=Z+Γ(v,W)；以 P=Z+Γ(v,W) 经 SG-20 真系统 `isJacobiField_of_sys` 得 Jacobi 方程（代数 `jacobi_algebra` 只用 Γ 与 DΓ 末两槽对称，无 D²Γ/DR）；初值 j 与 w+Γ(x₀)(v₀,j)）。
- §5.1：`phase_chart`（任意输入 atlas chart e：slice 为实际时空测地线、留在 e.source、初位置 e.symm z₁、初速度 z₂ 经真实 trD 运输到 preferred chart（`vel_phaseCurve_init`）；任意输出 atlas chart e′ 中，C(z,t)∈e′.source 的每点附近相读数对 (t,z) 共同 C¹ 且等于真实 transition 及其导数作用于 chart 相（`phaseRead_contDiffAt`）；不要求随 chartAt 切换的原始 preferred 速度共同 C¹）。
- §5.2：`variation_jacobi`（`variationJacobi_of_flow`：实际变分场 `varField` 经 SG-20 chart 字典 `isJacobiAlong_iff_chart`、`rep_covDA` 为 SG-20 `IsJacobiAlong`；chart-e 读数为 W 与 Z+Γ(v,W)；t₀ 数据 (j, w+Γ(x₀)(v₀,j)) 经真实 trD 运输到任意 atlas chart）。
- §5.3：`jacobi_realization`（`jacobiRealization`：任意 γ、任意 t₀∈I、任意 SG-20 Jacobi 场 J；preferred 基点图 e₀ 中仿射初值曲线 (x₀+sj, v₀+s(p−Γ(x₀)(v₀,j)))；共同 I′=(t₀−ε,t₀+ε)⊆I 上所有 |s|<δ slice 为实际时空测地线；中心 slice 由 SG-19 `IsSpacetimeGeodesic.eqOn` 识别为 γ，参数导数与 D_t 由 SG-20 `IsJacobiAlong.eqOn₂` 识别为 J 与 D_tJ；e₀ 中相读数共同 C¹）。曲线芽引理 `isJacobiAlong_congr_curve`。

### 控制
- 同一 SG-19/20 `TwoChart.S`（Carrier、H、atlas {eMinus, ePlus}、严格 C² 度量 −dt²+a(t)²dx²+dy²+dz²，a=1+|t|³）；物理场经 `toPref`/`physField` 读入；physical 曲线的实际速度 `vel_H_symm`；物理直线为跨两图的实际时空测地线 `physLine_isSpacetimeGeodesic`（两图读数经 SG-18 pullback iff）。
- §6.1 `control_position`：famT(s,t)=H⁻¹(te₀+se₁)、famN(s,t)=H⁻¹(t(e₀+e₂)+se₁) 为全 ℝ 实际时类/非零零类测地族；实际变分场 = SG-20 `tJ`/`nJ`（物理 e₁），Jacobi，D_t = 物理 (a′/a)e₁；左右图相读数 (te₀+se₁, e₀) 与 (te₀+(s+t²)e₁, e₀+2te₁) 及真实 transition P/DP；一般 eMinus 相流对 zT/zN 的族由一般唯一性条款（`flow_line_eMinus`、`flow_translation`）认回 famT/famN，Y(e₁,0)=(e₁,0)，构造族变分场 = tJ/nJ。
- §6.1 `control_correction`：物理 t₀=1（preferred chart = ePlus）：j=e₁、实际坐标 velocity 参数导数 w=0、实际 D_tJ(1)=(3/2)e₁、实际 ePlus Christoffel 项 Γ(e₀+e₁)(e₀+2e₁, e₁)=(3/2)e₁（由 SG-20 `rep_covDA` 读回，未硬等同两基分量），p=w+Γ(x₀)(v₀,j)≠w。
- §6.2 `control_velocity`：B=∫₀ a⁻²（B(0)=0、B′=a⁻²、连续、a⁻² 区间可积、t>0 时 B>0）；物理 B e₁ 为实际 Jacobi 场（`bField_isJacobi`，D_t=(a⁻²+(a′/a)B)e₁）；一般 eMinus 相流对 zV(s)=(0,e₀+se₁) 构造真实非线性族（有限 s slice 未被假定），中心 slice = gamma，经 `variationJacobi_of_flow` 与 SG-20 `IsJacobiAlong.eqOn₂` 识别：W=varPos=B e₁、Z=varVel=a⁻² e₁、Y(0,e₁)=(Be₁, a⁻²e₁)、数据 (0,e₁)、t>0 非零、A=aB、P=a′B+1/a（对 `tFrame`）。
- §6.3 负控制一 `negative_spray`：同一度量实际喷流沿 (te₀,e₁) 的 velocity-time 分量 −a a′=−3t|t|−3t⁵，其导数 −6|t|−15t⁴ 在 0 不可微；实际喷流在 (0,e₁) C¹ 但非 C²。不声称实际相流必非 C²。
- §6.3 负控制二 `negative_linear`：候选 L(s,t)=H⁻¹(te₀+sB(t)e₁) 中心曲线与中心一阶场 B e₁ 正确，但 eMinus 中实际时间分量测地残差为 s²a′/a³>0（s≠0、t>0）；故 s≠0 的切片在任何与 (0,1) 相交的参数集上都不是实际时空测地线（`famL_not_geodesic`，经 SG-19 时空测地线的 chart 读数）。
- 这些实例只检验 C¹ 参数理论与真实 Jacobi 实现，不是 H/Old/New 完整前提包见证。

### C1 链
- C1 = `ad7a91d`（2026-11-04 11:44 +08）：`SingularityLab/Geometry/SG21Spec.lean` 11 个透明具名 Prop（一般 6 条、控制 5 条含两负控制），C1 前仅有输入构造模块（`C2FlowDefs`、`C2TwoChartFlowDefs`），无主证明；规格经实际 typecheck（`logs/sg21_dev/spec3.log`，root build `root_c1.log`）。
- C1 之后生产证明（M1 `e10668a` … M4b `dc213ab`）；`audit/SG21Expected.lean` 11 条，每条类型即 C1 具名 Prop 原样，以生产定理直接证明；C1 后无任何修订（`SG21Spec.lean` 与 C1 blob `816743ca…` 逐字相同，身份检查强制）。
- 正式运行链：V=`b2cfb2a` → `sg21_run1` PASS（12:52:56–14:01:21 +08）→ N `3eea0ad` → D `8bd5361` → core r1（PASS，保留不交付）→ 外层草稿语义闸 FAIL：冻结工具 `scripts/sg21_outer.py` 派生时漏改 3 处 packet 路径（读到 SG-20 旧 packet），工具缺陷、数学零缺陷 → V2=`1853ffe`（仅修该 3 处路径）→ `sg21_run2` PASS（14:10:06–15:18:08 +08）→ N2 → D2。两次运行及失败日志全部保留，无中止运行。
- 开发纪律：全部生产 Lean 开发稿无 sorry/admit/axiom/trace_state；**流程偏差（如实）**：控制阶段一次误把含字面占位记号的未完成 Lean 文本写入 gitignored `scratch/sg21/draft_note.txt`，约一分钟内删除，未编译、未提交、未被构建读取（`notes/SG_HANDOFF.md` 登记）。全部失败或被取代的 dev 构建日志随包（`logs/sg21_dev/`）。

### 未闭
- P-03 仍 OPEN（只记 C² 局部 C¹ 相流与局部 Jacobi 变分实现子项进展）；P-07=CLOSED/VACUOUS_STRICTNESS 不变；P-07+ 仍 OPEN；固定 H/Old/New 未改。
- 不在本轮：整个最大解联合定义域、任意完整 I 或有限长 compact 段的统一变分族（本轮只保证 t₀ 附近共同区间）、端点变分、指数映射、共轭点非极大性/指标形式、局部因果、原三触发、一般 C² HP 根；不称完整 C² HP、实际相流必非 C²、曲率必发散、一般完备性、非空完整 H 严格放松、数学新颖或经典漏洞。
- 审查边界：提交方自审；无独立内核复跑或隔离重建；增量构建，未清缓存。
<!-- SG21-SCIENCE:END -->

## 1. 合同逐项映射

| 合同 | 生产定理（C1 Prop） | 要点 |
|---|---|---|
| §3.1–3.4、t₀ 平移 | `local_phase_flow`（`LocalPhaseFlow`） | IsC1PhaseFlow（共同 V/I、共同 C¹ 全 phase）、整段唯一、位置测地/速度=导数 |
| §4 | `local_phase_flow`、`spray_derivative`（`SprayDerivative`） | Y=fderiv 同一 Φ、连续、Y(t₀)=Id、Y′h=DG(Φ)(Yh)、DΦ 分解、DG 展开 |
| §5.1 | `phase_chart`（`PhaseChart`） | 任意输入/输出 atlas chart；相读数共同 C¹ = transition |
| §5.2 | `chart_variation`（`ChartVariation`）、`variation_jacobi`（`VariationJacobi`） | W′=Z、Z′、D_tW=Z+Γ(v,W)、Jacobi、初值 (j,w+Γ(x₀)(v₀,j))、trD 运输 |
| §5.3 | `jacobi_realization`（`JacobiRealization`） | w=p−Γ(v,j)、I′⊆I、F 0=γ、∂sF=J、covD 相等、相读数共同 C¹ |
| §6.1 | `TwoChart.control_position`（`ControlPosition`）、`TwoChart.control_correction`（`ControlCorrection`） | tJ/nJ、左右图、一般流认回、t₀=1 Γ 修正 |
| §6.2 | `TwoChart.control_velocity`（`ControlVelocity`） | B、W=Be₁、Z=a⁻²e₁、Jacobi 唯一性识别、A=aB、P=a′B+1/a |
| §6.3 | `TwoChart.negative_spray`（`NegativeSpray`）、`TwoChart.negative_linear`（`NegativeLinear`） | 喷流 C¹ 非 C²；线性假族残差 s²a′/a³>0 |

## 2. 依赖边界（运行 `logs/sg21_run2/audit.log`；`sg21_run1` 审计结论行相同）

- 实测（`logs/sg21_run2/audit.log`）：`SG-AUDIT PASS`：208 个闭包模块、6343 常量、4787 公开条目，闭包公理 ⊆ {propext, Classical.choice, Quot.sound}；`SG-ELISIONS` 180（173 证明参数 + 7 深层截断，未解析 0）；`SG-AUDIT-LOCAL PASS`。
- `SG-DEP PASS`：16 个 SG-21 模块 268 常量；23 个分析层常量不触任何几何（只到 LinearODE 与四个 C1Flow 模块）；60 个核心常量（分析 + 输入定义 + 几何核心）不触 smooth `LorentzMetric`/`LorentzSpacetime`、FlowSmooth、Nemytskii、GeodesicFlow/GeodesicFamily、旧 C³ Jacobi、ExpMap、控制、桥或 HP，冻结 smooth 模块只到度量无关复用白名单；控制常量只在核心 + SG-17/18/19/20 层及其目标 + 白名单内；15 个输入定义与 11 个 C1 目标不含生产定理；`LorentzSpacetimeC2` 恰 7 字段；33 条正调用（`local_phase_flow`→`exists_c1_flow`→`hasFDerivAt_data`→`deriv_estimate`→`norm_le_sym`；`variation_of_flow`→`isJacobiField_of_sys`/`jacobi_algebra`；`variationJacobi_of_flow`→`isJacobiAlong_iff_chart`/`rep_covDA`；`jacobiRealization`→`IsSpacetimeGeodesic.eqOn`/`IsJacobiAlong.eqOn₂`；控制→一般 SG-21 定理等）；`SG-DEP-PRIVATE PASS`。
- `SG-REG-INPUT PASS`：8 条一般头条定理、100 个 binder，无 `IsC1PhaseFlow`/`initDeriv`/变分前提、无存在/唯一/EqOn/Lipschitz 前提、无对构造对象的正则性前提、无 smooth/Minkowski/StrictC2/控制/Fact 前提。
- 导入控制：只导入 `C2PhaseMain` 的闭包（46 个项目模块）不含 42 个禁入模块（SG-21/SG-20 控制与 C1 文件、桥、模型、AlongFrame、smooth flow/Nemytskii/exp、旧几何流族、HP）；负控在 `TwoChart.control_velocity` 处恰 1 条 unknown-identifier 错误。

## 3. 证据边界（不得扩大）

- 局部：所有结果只在构造出的共同 V×I 或给定 t₀ 附近 I′ 上；未证明最大联合定义域开或 C¹，未在原 I 全区间或有限 compact 段上实现 Jacobi 场。
- 喷流 C¹ 非 C² 的负控制不推出实际相流必非 C²。
- 两图控制只检验参数理论，不是 H/Old/New 前提包见证；P-07+ 不受影响。
- 提交方自审；增量构建；无独立内核复验、无隔离重建、无 live 远端认证。

## 4. 正式验证证据（提交方自审）

- 有效运行：V2=`1853ffeda405acaa99d534c6516c9862bbc23dd7`；运行 `sg21_run2`（run_id `20261104T061006Z-1112156-sg21_run2`，14:10:06–15:18:08 +08）；`FINAL VERDICT: PASS (steps + structure)`；`logs/sg21_run2.integrity.json` PASS 0 失败（208 闭包模块、208 唯一 elaboration、278 命令行、审计 `#print axioms` 请求 146 = 输出 146）；console 原件 `logs/sg21_run2.console.log`（158 B，含 `verify_rc=0`）随包。
- 278 步全部与预期一致（19 项预期非零 = 17 个导入负控 SG06–SG21（含 SG11R）、autoImplicit、generic，均在目标处失败）；208 模块 0 诊断；模块覆盖 207/207；运行前后源快照一致；`lake build` 8914 jobs（2 条旧模块 Replayed info）。
- 期待目标：`audit/SG21Expected.lean` 11/11 exit 0；回归：SG-20 审计/期待及 SG-19 … SG-06 旧审计/期待全部 PASS。
- 身份（运行内 `identity.log`，BASE=D2）：191/191 非 root 旧模块 blob 相同（合同 191 OK）；root 只追加 import；旧审计/导入控/脚本/CLAUDE/三锁 0 改动；旧 4586 个不同公开名（合同 4586 OK）0 缺失、0 类型变化；旧 4595 条 (名, 模块) 公开记录（合同 4595 OK）0 丢失；旧名 owner 模块集合增长 0；新增 192 个公开名；`SG21Spec.lean` = C1 blob `816743ca…`；对 sg20/sg19 单模块可见性 0 违例；`IDENTITY VERDICT: PASS`；git 失败关闭负控 PASS；禁用记号扫描 277 文件 0 发现。
- 先前运行 `sg21_run1`（V=`b2cfb2a`）同样 278 步 PASS、结构 0 失败、146=146，console `logs/sg21_run1.console.log` 原件随包；V→V2 仅 `scripts/sg21_outer.py` 3 行路径改动。
- 类型附录 `notes/SG_21_TYPES.md`（3063578 B，SHA256 `d9d13360…e3aa`）由 `sg21_run2` 审计生成，重生成逐字相同（与 run1 版只差首行来源路径）。
