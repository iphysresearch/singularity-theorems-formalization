# SG-22 审查包：一般实际 C² 时空有限紧测地段的共同 C¹ 相族、整段 Jacobi 实现与真实端点导数

日期：2026-11-04（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行 `sg22_run1` 实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG21-Review-and-SG22-20261104/SG22_CONTRACT.md`（SHA256 `c8e473edfe3de0d3d61c9034678bd14ef3a186e2da069e396e670653002c84a1`；行号索引 `notes/SG22_DIGEST.md`；实施义务另见任务包 `evidence/sg22_contract_independent_review.md` §10）。基线 D2=`7d6a2caebe43495b823018218b37ca026fd2b2bb`（SG-21 已审；post-seal 记录后继 `e1d14bd` 保留未 reset），分支 `singularity-lab`；锁定 Lean v4.33.1 / Mathlib `0df444a…`。
SG-21 审查（任务包 `REVIEW.md`）：完整数学合同接受、无数学补证待办；SG-21 core 缺 `logs/sg18_run2/audit.log` 的自包含限定与 scratch 文本占位稿过程违规保留为历史，不回填、不授本轮例外；本轮以打包器强制运行全部输入随包、以写盘前内存 guard 收口。

<!-- SG22-SCIENCE:BEGIN -->
### 状态
全部完成（提交方自审）：合同 §3 一般紧段共同相族、§4 整段真实 Jacobi 变分及任意给定 Jacobi 场整段实现、§5 实际端点映射导数、§6 同一严格 C² 两图时空跨 [-2,2] 的时类/非零零类正控制与 §7 两条负控制均已 Lean 证明；C1 `d1e2f43` 的 5 个透明具名 Prop 由 `audit/SG22Expected.lean` 5 条以生产定理逐条精确闭合（期待类型 5 条），头条定理仅依赖 [propext, Classical.choice, Quot.sound]。正式运行 V=`bedbe00` / `sg22_run1` `FINAL VERDICT: PASS (steps + structure)`（见第 4 节）。P-03 OPEN；P-07+ OPEN。

### 唯一科学目标
依据合同 `SG22_CONTRACT.md`（SHA256 `c8e473edfe3de0d3d61c9034678bd14ef3a186e2da069e396e670653002c84a1`）。对任意实际 `LorentzSpacetimeC2 E X`（任意有限维 E、实际 X；结构字段仍恰为 SG-19 的 7 项）、任意时空测地线 γ on I、任意 a≤b、[a,b]⊆I、任意 t₀∈[a,b]（含端点与 a=b）：在共同开放时间区间 J=(L,R)⊃[a,b]、J⊆I 与 e₀=chartAt(γ t₀) 中共同开放初值集 V∋z₀=(e₀(γt₀),(e₀∘γ)′t₀) 上构造同一个实际 X 值紧段族 C，并在整个 J 上实现任意给定 Jacobi 场、读回实际端点映射导数。不假设 γ 整段在一图，不以逐点小区间或无限交冒充共同 J/V，不把端点一阶导数为零当成有限参数端点严格固定。

### 一般结果
- 构造（内部，透明）：`famC`/`domC`——每个初值 z 取 SG-19 `exists_maximal_spacetimeGeodesic` 的最大时空测地线（初点 e₀.symm z.1、e₀ 速度 z.2 经实际 trD 运输）；`LocRep t z`——(t,z) 附近有开盒，族在其上等于某 atlas 图的 SG-21 局部 C¹ 相流与 C¹ 初值映射的复合。全部正则性均为证明结论，不在定义字段中。
- 传播：`maxGeo_ext`（任一参数处同位置/速度的时空测地线落入最大域并与之相等：SG-19 `IsSpacetimeGeodesic.eqOn` + `IsSpacetimeGeodesic.piecewise_union` 粘合 + 最大性）；`IsC1PhaseFlow.shift`（自治相流的时间平移给任意锚点的同宽相流，变锚）；`LocRep.extend`（锚点 T′ 的族相读入图 e，送入锚于 T 的 SG-21 流的平移，|T−T′|<ε 时得 (T,z₀) 的局部表示）；`locRep_along`（I 的连通性 `subset_of_open_closed`：开性由盒，闭性由 T 处新 SG-21 流与 γ 相的连续性）。
- 共同条带：`exists_compact`（取闭段 [L,R]⊆I、L<a、b<R；{(t,z)|LocRep t z} 为开集且含 [L,R]×{z₀}，`generalized_tube_lemma` 给有限覆盖意义下的单一开 V∋z₀；FamilyProps 全部条款）：每片在整个 J 为实际时空测地线、初值 e₀.symm z.1 与 e₀ 相 z、t₀ 附近一致落 e₀.source；中心片 = γ 且速度同；(t,z)↦C z t 在 J×V 连续；任意 atlas 输出图相读数在 J×V 每点共同 C¹、两图读数按实际 transition 与其导数运输；`LocRep.outFlow`（任意输出图在任一点附近由该图新 SG-21 流经同初值唯一表示），由此输出图读数解实际喷流、初值导数为实际 Fréchet 导数并满足实际一阶变分方程 Y′h=DG(·)(Yh)（链式法则，不用喷流在图变换下的导数律、不用 D²Γ/C³）。
- 整段变分：`LocRep.variation` 与 `variationProps_of`——任意 C¹ 初值路径 zc⊂V、zc 0=z₀：F s=C(zc s) 整 J 测地、任意图 (s,t) 共同 C¹；实际 varField 经 SG-21 `variationJacobi_of_flow` 与曲线/场芽恒等在整个 J 为 SG-20 Jacobi 场；初值 j 与 w+Γ₀(x₀)(v₀,j)；任意输出图 rep varField=(D_zRead·zc′0).1、rep covD=(D_zRead·zc′0).2+Γ_e(e(γt),(e∘γ)′t)(…)——由同一 C 的实际导数读回。
- 给定场实现：`realizationProps_of`——任意 SG-20 Jacobi 场 J₀ on I：精确仿射路径 (x₀+sj, v₀+s(p−Γ₀(x₀)(v₀,j)))（`jacPath`）入 V，整 J 上中心=γ、varField=J₀、covD 同（SG-20 `IsJacobiAlong.eqOn₂`），覆盖 [a,b] 两端点。
- 端点：`endpointProps_of`——任意 h 有 SG-20 Jacobi 场 J_h（数据 (h.1,h.2+Γ₀(v₀,h.1))，`exists_jacobiAlong`）；任意 e_a∋γa、e_b∋γb：开 V′⊆V∋z₀ 上 End(z)=(e_a(C z a),e_b(C z b)) 与 EndPhase 为 C¹，z₀ 处实际 HasFDerivAt；D End h=(rep J_h a, rep J_h b)，D EndPhase h=((j_a,p_a−Γ_a(v_a,j_a)),(j_b,p_b−Γ_b(v_b,j_b)))；给定 J₀ 取 h=(J₀t₀,p−Γ₀(v₀,J₀t₀))。J(a)=J(b)=0 只给 D End h=0，不推出任何有限 s 的端点严格固定。
- 主定理：`compact_segment`（`SG22Spec.CompactSegment S`，同一 C 满足四个性质块）。

### 控制
- 同一 SG-19/20/21 `TwoChart.S`（a=1+|t|³、atlas {eMinus, ePlus}），t₀=0（preferred chart = ePlus，z₀=(0,e₀)=zT 0=zV 0），[a,b]=[-2,2]：gamma 2∉eMinus.source、gamma(−2)∉ePlus.source（只就这两个给定图）。
- `control_compactT`：一般族（`compact_segment` 实例）在整个 J 上包含 famT（同 ePlus 相于 0 + SG-19 唯一），varField=tJ、D_t=物理 (a′/a)e₁；左右图 D_zRead(e₁,0)=(e₁,0)（显式族读数的实际导数唯一）；由一般变分恒等式反读输出图 Christoffel 项 Γ(·)(e₁)=(a′/a)e₁（eMinus t<1、ePlus t>−1）与 Γ₀(x₀)(v₀,e₁)=0；非线性速度族 zV：varField=B e₁、D_t=(a⁻²+(a′/a)B)e₁（与 SG-21 `bField_isJacobi` 经 `eqOn₂`）、左右图 D_zRead(0,e₁)=(B e₁,a⁻² e₁)、矩阵列 A=aB、P=a′B+1/a；a(±2)=9、B(2)>0>B(−2)；经一般 EndpointProps 公式：D End(0,e₁)=(B(−2)e₁,B(2)e₁)、D EndPhase(0,e₁)=((B(−2)e₁,(1/81)e₁),(B(2)e₁,(1/81)e₁))、D EndPhase(e₁,0)=((e₁,0),(e₁,0))；重叠区读数按实际 transition 拼接。
- `control_compactN`：同上对 gammaN、famN、nJ、zN（非零零类），D EndPhase(e₁,0)=((e₁,0),(e₁,0))。
- 负控制一 `negative_chartBoundary`：SG-19 `control_chartBoundary` 原五项（eMinus 坐标测地最大坐标域 Iio 1，同参数 X 曲线全 ℝ 为实际测地线）+ ePlus 对 t≤−1 不含 gamma + [-2,2]⊄Iio 1 + 一般族仍跨 [-2,2] 存在：图边界不是时空不完备。
- 负控制二 `negative_halfspace`：真实 flat 开半空间 X={x₁<1}（`C2HalfDefs`：单图 target=U≠ℝ⁴、η、实际 Γ=0、timeField=e₀，七字段）；γ=te₀ 全 ℝ 单位时类实际测地线；`chart_of_geodesic`：任何自 γ0、速度 e₀+se₁ 的实际测地线在其整个域上坐标为 t(e₀+se₁)（由候选解自身 Γ=0 方程与连通性，不调用越界直线），故 st<1；s≠0 无全 ℝ 解；不存在 δ>0 与 F 使 |s|<δ 全为全 ℝ 实际测地线（不假设 joint 正则）；而任意 [a,b]∋0 紧段族存在。
- 这些实例只检验一般紧段理论，不是 H/Old/New 完整前提包见证。

### C1 链
- C1 = `d1e2f43`（2026-11-04 17:11 +08）：`SingularityLab/Geometry/SG22Spec.lean` 5 个透明具名 Prop（一般 1 条 `CompactSegment` 含四个性质块、控制 2 条、负控制 2 条），C1 时同时提交输入构造 `C2HalfDefs`（半空间七字段），无主证明；规格经实际 typecheck（`logs/sg22_dev/spec2.log`，root build `root_c1.log`）。
- C1 之后生产证明（M1a `5e1c94e`、M1b `5601a33`、M2 `ef12327`、M3 `5ca398c`、M `ee6fb5e`）；`audit/SG22Expected.lean` 5 条，每条类型即 C1 具名 Prop 原样，以生产定理直接证明；C1 后无任何修订（`SG22Spec.lean`、`C2HalfDefs.lean` 与 C1 blob 逐字相同，身份检查强制）。
- 开发纪律：全部 Lean 形式内容只经 `scripts/sg22_guard.py` 写盘前内存预检后原子写入（含生成的审计文件，使用仅限该文件的注释/字符串感知模式）；**流程偏差（如实）**：一次为 guard 编辑模式准备输入时，把由已过 guard 文件经确定性替换生成的 Lean 片段写入 `/tmp/sg22ctx/edit_in.txt`（未经预检；事后 check CLEAN、删除），另开工阅读时的冻结源只读摘录 `/tmp/sg22ctx/pst.txt` 同样事后 CLEAN、删除；均在仓库外、未编译、未提交。写者限定：本工程另有 3 个空闲旧 claude 进程未被终止（未获授权），本会话为唯一活动写者。全部失败或被取代的 dev 构建日志随包（`logs/sg22_dev/`）。

### 未闭
- P-03 仍 OPEN（只记 C² 紧段共同族、整段 Jacobi 实现与端点导数子项进展）；P-07=CLOSED/VACUOUS_STRICTNESS 不变；P-07+ 仍 OPEN；固定 H/Old/New 未改。
- 不在本轮：整个最大解联合定义域的开性/C¹、无界 I 的统一参数宽度、指数映射完整理论、固定端点（有限参数）变分及高阶变分、指标/共轭点非极大性、局部因果、原三触发、一般 C² HP 根；不称完整 C² HP、端点一阶导数为零即有限族端点固定、曲率必发散、非空完整 H 严格放松、数学新颖或经典证明漏洞。
- 审查边界：提交方自审；无独立内核复跑或隔离重建；增量构建，未清缓存。
<!-- SG22-SCIENCE:END -->

## 1. 合同逐项映射

| 合同（行） | 生产定理 / 证据 |
|---|---|
| §1/§3（3–44） | `compact_segment` → `exists_compact`（`locRep_along`、`locRep_base`、`generalized_tube_lemma`、`LocRep.read`/`continuousAt`、`phaseRead_transition`、`LocRep.outFlow`）：FamilyProps 全部条款 |
| §4.1（48–58） | `variationProps_of`（`LocRep.variation`：`LocRep.outFlow` + SG-21 `variationJacobi_of_flow` + 芽恒等 + 链式法则） |
| §4.2（60–70） | `realizationProps_of`（`jacPath` + SG-20 `IsJacobiAlong.eqOn₂`） |
| §5（72–92） | `endpointProps_of`（方向路径 z₀+sh + `eqOn₂` + SG-20 `exists_jacobiAlong`） |
| §6（94–104） | `TwoChart.control_compactT`、`TwoChart.control_compactN` |
| §7.1（108–110） | `TwoChart.negative_chartBoundary`（调用 SG-19 `control_chartBoundary` 与 `compact_segment`） |
| §7.2（112–118） | `HalfSpace.negative_halfspace`（输入 `C2HalfDefs`；`chart_of_geodesic`） |
| §8（120–132） | C1 先于证明；guard；单写者限定；V→run→N→D→core→outer；自包含输入（打包器强制） |

## 2. 依赖边界

`audit/SG22Audit.lean` 的 `#sg22_dep_check`：核心四模块（`C2CompactBase/Prop/Family/Jacobi`）不触及平滑 `LorentzMetric`/`LorentzSpacetime`、平滑流/Nemytskii/旧 C³ Jacobi/exp/控制/桥/HP，只经列明的度量无关冻结工具；核心通过 C1 性质块 `SG22Spec` 陈述结论（模块层面该文件及其导入的输入定义模块在闭包中，已在导入控制中披露；常量层面核心不触 TwoChart/StrictC2/HalfSpace/Minkowski）；控制模块不触桥/HP/旧平滑 Jacobi；输入构造、内部构造与 C1 目标不含 SG-22 C1 后生产定理；`LorentzSpacetimeC2` 字段恰 7 项；33 条正调用（传播、平移、SG-19 最大性/唯一、tube 引理、SG-21 局部流/变分、SG-20 `eqOn₂`；控制调用 `compact_segment`）。`#sg22_regularity_inputs`：`compact_segment`、`exists_compact` 的前提只含任意模型空间、任意 X 与 `LorentzSpacetimeC2`、给定测地线及区间数据，无构造物正则性或性质块前提。

## 3. 证据边界（不得扩大）

- 一般结论：任意预先给定有限紧测地段的共同初值邻域 joint-C¹ 相族、整段任意 Jacobi 场实现、实际端点导数与 Jacobi 数据相符。
- 不得表述为：整个最大联合流域开/C¹、无界 I 统一宽度、指数映射、固定端点有限族、指标非极大性、完整 C²HP、P-07+ 关闭、新颖性。

## 4. 正式验证证据（提交方自审）

- V=`bedbe00da51f356011c17060d044107fe4da9211`（工具与全部源冻结）；唯一正式运行 `sg22_run1`，run_id `20261104T100927Z-1258635-sg22_run1`，18:09:27–19:22:16 +08；`logs/sg22_run1/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；`logs/sg22_run1.integrity.json` verdict PASS、0 失败（216 闭包模块 / 216 elaboration / 290 命令行；主审计 `#print axioms` 请求 112 = 输出 112）；console 原件 `logs/sg22_run1.console.log`（158 B，`verify_rc=0`，SHA256 `a1e35b13a64953a4de41051220e17cde3b6e6a4c3665184a785fb8ac453a7e4b`）。
- 290 步全部达到预期退出码（270 个 0、20 个预期非零：18 个导入负控 SG-06 … SG-22（含 SG-11R）、autoImplicit 负控、generic 负控，均在目标处失败）；216 模块 elaboration 0 诊断；模块覆盖 215 个；`lake build` 8922 jobs；源 pre/post 一致（`sources unchanged during run`）；禁用记号扫描 289 文件 0 发现。
- 审计：`SG-AUDIT PASS`（216 模块 / 6530 常量 / 4910 公开，全部公理闭包 ⊆ 标准三公理）；`SG-ELISIONS` 182（175 证明参数 + 7 深项截断，0 未解析）；`SG-DEP PASS`（SG-22 8 模块 187 常量；核心 37 常量；33 条正调用）；`SG-DEP-PRIVATE PASS`；`SG-REG-INPUT PASS`（2 条核心定理、31 binder）；`SG-AUDIT-LOCAL PASS`；`audit/SG22Expected.lean` 5/5（exit 0）；导入控制 SG-22 PASS（模块层披露 SG22Spec 及其输入定义模块）、负控在目标处失败；回归 SG-21 … SG-06 审计/期待、各轮导入控制全 PASS。
- 身份（运行内 `logs/sg22_run1/identity.log`）：207/207 非 root 旧模块 blob 相同；旧公开名 4778、旧 (名,模块) 记录 4787（合同冻结数，均 OK，0 丢失、owner 集合增长 0）；0 类型变化；0 缺失；新增公开 123；`SG22Spec.lean`、`C2HalfDefs.lean` 与 C1 blob 相同；对 sg21/sg20 审计单模块可见性 0 违例；`IDENTITY VERDICT: PASS`；git 失败封闭负控 PASS。
- 类型附录 `notes/SG_22_TYPES.md` 由本运行审计生成（923594 B，SHA256 `cb4954a1bb86876cd99d3429a61b6e5d0bd48dc7971f5ef1099c5d9eb6c25b80`）。
- 自包含：运行 `sources_pre.sha256` 所列全部输入（含 `logs/sg21_run2`、`sg20_run2`、`sg19_run1`、`sg18_run2` 的 audit.log）将由打包器逐项哈希强制随 core；封存后另在解包树上直接运行冻结结构检查器。
