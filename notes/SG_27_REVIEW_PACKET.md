# SG-27 审查包：一般实际 C² 时空的局部因果锥传播与径向固有时比较

日期：2026-11-06（Asia/Shanghai）。状态：见下方科学块“状态”；本文件为文档冻结 N 的一部分（第 4 节按正式运行实测填写）。

合同：`/home/disk/lean-work/SingularityLab-SG26-Review-and-SG27-20261105/SG27_CONTRACT.md`（SHA256 `3e54ccb5d9495f4df7dc9460af8ebd095ddb68af0949e99fd02aaf8e167fdaf5`；节号索引 `notes/SG27_DIGEST.md`；设计复核 `SG27_PREP_REVIEW.md` SHA256 `75745c92…5c72`）。基线：已审 SG-26 交付 D `4fd920be01da912becfcd67842a1ee3bb09fdbed`（起点 HEAD 为其 post-seal 后继 `3b46672`，未 reset）。
SG-26 审查（任务包 `REVIEW.md` SHA256 `00cb3e80…2fc5`）：完整数学合同静态接受；登记的过程不完全合规项保留为历史，不回填。本轮写者情况：活动 SG 写者依次为 transcript `c6f19af1…`（开工至 T）、`b1c78671…`（/clear 后重启至 V2/`sg27_run2` 启动；run2 结束后 2026-11-06 18:17 +08 因 API ECONNREFUSED 中断，未读结果、无写入），以及 2026-11-06 22:13 +08 用户在 pts/9 以 `claude --continue` 恢复的会话 `159120ac…`（发“请继续”后接手 N 及以后，期间无其他写者写入本工程）；均未对其他 cc 发信号。同项目旧空闲 cc 1787461（pts/7，SG-24 时期）在 N 前已不在进程表；守护 spare pid 2887914（cwd 本工程）可能仍承载已失联的 `b1c78671`，未见写入。不能认证全程单进程（见 `notes/SG_HANDOFF.md` SG-27 段）。

<!-- SG27-SCIENCE:BEGIN -->
### 状态

合同 §3–§7 全部目标完成（Lean 证明，提交方自审）：有效验证 V3 `e481f9f` / `sg27_run3` `FINAL VERDICT: PASS (steps + structure)`；`sg27_run1`（V `c94065b`）步骤 PASS 但结构 FAIL（无公理定义 `logVec` 的 `#print axioms` 输出不被冻结结构检查解析），无效；`sg27_run2`（V2 `91f15f8`）PASS，但其 core r1 因打包器 README 包装外动作清单不全而不交付，V3 只改该 README 文字；三者均原样保留。输出只闭给定 R 内实际有限分片 C¹ 比较类的局部因果锥传播与径向固有时比较（见“未闭”）。

### 唯一科学目标

任意有限维 E、任意实际 `LorentzSpacetimeC2 E X`（chart metric 仅 C²、Γ 仅 C¹、R 仅连续；timeField 仅连续）、任意 atlas chart e、p∈e.source：内部调用 SG-26 同一实际 Exp/log/Gauss（`uniformLocalExp` 的同一 Φ，Exp/log 只用 C¹），建立实际有限分片 C¹ 未来因果曲线的局部径向比较——log 的闭未来因果锥沿曲线传播（含 log=0 与非零 null 初值、零/null 速度），Q=g(log,log) 单调不增，实际固有时积分 ∫√(−g(c′,c′)) 不超过径向固有时 rho 的增量；类时曲线把 log 推进严格未来类时锥；并在同一构造的内外两域 U⊆R 上给出 RelT↔ChronIn_R、Rel0↔CausIn_R 与径向测地线在 R 内有限分片比较类中的上界达到；合同 SHA256 `3e54ccb5d9495f4df7dc9460af8ebd095ddb68af0949e99fd02aaf8e167fdaf5`。一般主根不取 normal data、沿曲线锥成员、径向长度上界、类时扰动、比较证书、局部因果关系或全局因果条件为输入；不称 U/R 测地凸或因果凸。

### 一般结果

`localCausalComparison`（主根，C2CausalMain）：每个实际 C² S、atlas chart e、p∈e.source 存在同一 ρ,κ,r_outer,r_inner,Φ 同时满足 §4 数据、§5 径向速度/Q′/单片因果与类时比较、§6 有限分片因果与类时比较、U 上局部 iff 与径向上界达到全部块（`LocalComparisonAt`，由 `localComparisonAt_exists` 构造）；`localCausalData`、`localPieceComparison`、`pwProperTime`、`localPWComparison` 为其分根。
§4 同一数据：先取 SG-26 半径，`expLogProps_mono` 把 log 半径缩到 r_outer；`exists_T0_ball` 由实际 metric 与 timeField 连续性缩外球使 T₀=timeField_e(x₀) 在整个外球真实 future timelike（输出，非输入）；`exists_inner` 由 (x,y,s)↦expRead x (sΦ(x,y)) 在 (x₀,x₀,s) 的连续性与 [0,1] 紧性缩内球，使 U 端点的同一实际径向曲线在 [0,1] 合法、外端 x/y、全段留 R（不称凸）。R、U 为 e.source 与端点球原像，开且 p∈U⊆R。
§5 径向：`radialVelocityProps`（C2CausalRadial）由同一实际测地的 Gauss 给速度范数守恒、D_v expRead 可逆给非零、[0,1] 连续 + 介值保持未来非零因果（不借旧 C∞ radial_future），t=1 识别为 P=D_v expRead(x,w)w；`qDerivProps`：由同一 C¹ log 与 Gauss 得 Q′=2g_e(η)(η′,P)。
§5 单片：`piece_timelike_log`（类时单片，覆盖初始 log=0、非零 null、timelike；√(−Q) 只在 Q<0 处求导，反 Cauchy–Schwarz `SG27Cone.reverse_cs`）；`perturb_constants`（实际 C² metric 在紧 cthickening 上由连续 Dg 有界得 Lipschitz 与一致锥常数，内部证明，非 caller 证书）；`timelike_perturbation`（同起点短段 η+δ(t−a′)T₀ 实际类时，步长与 a′、δ 无关）；`piece_causal`（闭锥传播＝扰动类时片的 δ→0 闭锥极限 + 步长归纳；Q antitone；Q=0 初段由速度零范数得积分 0 再与 Q<0 段拼接；a=b 积分为 0）。
§3/§6 有限分片：`pwProperTimeProps`（C2CausalPW）在实际有限分片 C¹ 类上证明 `properTimeC2` 的可积性、逐片识别（片内开区间相等 ⇒ a.e. 相等，接点为零测有限集，不从闭段 EqOn 认同接点导数）、相加，以及类时 ⇒ 因果；速度 √(−gA) 在片内近旁等于图积分子，故连续；`pw_compare`/`pw_compare_timelike` 按有限分片归纳逐片调用 `piece_causal`/`piece_timelike_log`，接点不取导数，曲线可有角点。`localCausalComparison` 中 `LocalConnectProps`/`RadialMaxProps`：U 上 RelT↔ChronIn_R、Rel0↔CausIn_R；Rel0 时同一 radial 外端 x/y、留 R、固有时恰 rho_x(y)，w≠0 为实际因果单片、RelT 为类时单片，w=0 单独给 x=y、常值、L=0（CausIn 反身分支）；R 内所有有限分片因果竞争曲线 L≤rho_x(y)。
正则性预算：metric 只用 C²（Dg 连续给紧集 Lipschitz），timeField 只用连续，Exp/log 只用 SG-26 的 C¹/Fréchet/Gauss 块；不用 log/Exp C²、timeField C¹、flowD²、rho C¹；一般核心不导入 smooth `Causal`/`LocalCausal`/`LocalNormal`。单片证明结构以 SG-03 A5 C∞ 模块为蓝本改写为 C² 新证明，不调用其任何结论；点态锥代数（`SG27Cone`）与 SG-03 同式新证。

### 控制

`controlHalfCorner`（§7.1 SH 平直半空间，C2CausalCtlHalf）：在 chart.symm 0 取一般根同一数据；`tlPiece_of_chart`（任一 atlas 图中 C¹ + 实际 coneT ⇒ 实际类时单片）；log 由同一 Φ 的局部唯一读回 Φ 0 y=y；qT=chart.symm(λe₀)∈U、log=λe₀、RelT、rho=λ、径向类时单片固有时 λ；两片角点曲线 σ0(t)=t(e₀+e₂/2)、σ1(t)=te₀+((λ−t)/2)e₂ 接点严格相同、全段在 R、实际 gA=−3/4、实际有限分片类时、L=(√3/2)λ，竞争者上界 L≤rho 由一般根 `RadialMaxProps` 给出，径向不经过角点。
`controlHalfBoundary`（§7.2）：qN=chart.symm(λ(e₀+e₂)) 的 log 非零 null、Q=0、径向因果单片 gA≡0、L=0、CausIn_R 成立且无 ChronIn_R；qS=chart.symm(λe₂) 的 Q>0、rho=0 却无 Rel0/CausIn_R；qP=chart.symm(−λe₀) 的 Q<0、rho=λ 却无 Rel0/CausIn_R（均经一般 iff）；沿 q(s)=chart.symm((λ+s)e₀+λe₂) 证明 s↦rho 在 0 不可微（rho²=s(2λ+s) 于 s≥0 小，若可微则平方导数 0 与右导数 2λ 矛盾）。
`controlTwoChartCompare`（§7.3 strict C² 双图，C2CausalCtlTwo；eMinus 下 metric 在 0 非 C³）：eMinus/ePlus 各在 H.symm 0 调一般根（`rootM`/`rootP`），共同 ε≤1；time-axis 端点 gamma(λ) 在两套 U，两图读数 λe₀／λe₀+λ²e₁ 由实际 transition 协调，两 log 各自局部唯一读回 λe₀、RelT、rho=λ、径向固有时 λ；同一 physical 两片 Carrier 曲线 H.symm(te₀+(t/4)e₁)、H.symm(te₀+((λ−t)/4)e₁) 经 eMinus 读数 C¹，每片能量 −1+a(t)²/16，0≤t≤λ≤1 时 1≤a(t)≤2，实际总固有时 L≤(√15/4)λ<λ，且对两图同一对象实际调用一般上界 L≤rho。

### C1 链

C1 提交 `c9a174a0c803c9f92a4c000874fe2e52a6b00469`（主证明之前；`C2CausalDefs.lean` 纯定义、`SG27Spec.lean` 5 个一般目标、`SG27CtlSpec.lean` 3 个控制目标）；`audit/SG27Expected.lean` 8 条逐条 exact 原式；规格修订：无（C1 三文件字节不变，身份检查强制）。

### 未闭

只闭给定 R 内实际有限分片 C¹ 比较类的局部因果锥传播与径向固有时上界达到；不称 U/R 测地凸或因果凸，不涉及离开 R 的曲线，不称全局极大、唯一最大曲线或等号刚性。Lipschitz a.e. 曲线类等价、全局 Chron/Caus 系统及其开闭性、push-up/角点严格性/极限曲线、聚焦与原三触发的 C² 组合及完整 C² Hawking–Penrose 主根均未闭；SG-24/25 的共轭变形尚未接入同一实际曲线/最大性类；高维/双覆盖、平均条件文献精确关系/新颖性另 OPEN。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN；固定 H/Old/New 不改；不称新颖性或经典定理漏洞。
<!-- SG27-SCIENCE:END -->

## 1. 合同逐项映射

| 合同节 | 义务 | 目标 | 生产定理（模块） |
|---|---|---|---|
| §3 | 纯锥 CT/CC0/CC、因果/类时单片、有限 PW、logVec/Q/rho/Rel0/RelT/radial、ChronIn/CausIn | `C2CausalDefs` | 定义（C2CausalDefs） |
| §3 | 有限 PW 固有时可积/逐片识别/相加、类时⇒因果 | `PWProperTime` | `LorentzSpacetimeC2.pwProperTime`（C2CausalMain；核心 `pwProperTimeProps` 在 C2CausalPW） |
| §4 | 同一 ρ,κ,r_outer,r_inner,Φ；R/U 开、p∈U⊆R；T₀ 外球 future timelike；径向留 R | `LocalCausalData` | `LorentzSpacetimeC2.localCausalData`（C2CausalMain） |
| §5 | 径向速度、Q′、单片闭锥传播（含 log=0/null）、Q antitone、积分比较；类时单片 | `LocalPieceComparison` | `LorentzSpacetimeC2.localPieceComparison`（C2CausalMain；核心在 C2CausalRadial/C2CausalPiece） |
| §6 | 有限 PW 因果/类时比较 | `LocalPWComparison` | `LorentzSpacetimeC2.localPWComparison`（C2CausalMain；核心在 C2CausalPW） |
| §4–§6 | 主根（同一数据全部块，含局部 iff 与径向上界达到） | `LocalCausalComparison` | `LorentzSpacetimeC2.localCausalComparison`（C2CausalMain） |
| §7.1 | SH 两片角点竞争者 | `ControlHalfCorner` | `HalfSpace.controlHalfCorner`（C2CausalCtlHalf） |
| §7.2 | SH null/spacelike/past 边界、rho 不可微 | `ControlHalfBoundary` | `HalfSpace.controlHalfBoundary`（C2CausalCtlHalf） |
| §7.3 | strict C² 双图 | `ControlTwoChartCompare` | `TwoChart.controlTwoChartCompare`（C2CausalCtlTwo） |

## 2. 依赖边界

`#sg27_dep_check`（`audit/SG27Audit.lean`）：一般核心常量级不触及 smooth `LorentzMetric`/`LorentzSpacetime`、smooth flow/Nemytskii、旧 smooth 指数映射/正常邻域、二阶/长度变分、非极大、共轭、控制、桥或 HP 常量；所触及的冻结度量无关工具均在复用表内，其余为 Lorentz/Levi-Civita 代数、SG-17…SG-26 C² 层（含 SG-26 `uniformLocalExp` 五块）与 C1 文件。控制模块不触及旧 smooth 变分/非极大/共轭/流/指数/HP 模块，也不导入旧 smooth `Causal`/`CausalCurve`/`ChartCausal`/`LocalNormal`/`LocalCausal`/`LocalCausalChart`。纯定义与 C1 目标不存任何 SG-27 C1 后生产定理。正向依赖控制确认主根实际调用 SG-26 根、T₀ 球、内半径与单片/PW 比较，控制实际调用一般数据。`SG-REG-INPUT`：5 个一般目标的假设 binder 只有 chart、atlas 成员、点与其 source 成员。

## 3. 证据边界（不得扩大）

提交方自审；未经独立内核复验或隔离重建；增量构建（未清缓存）。结果为单个 chart 内外两域上的局部有限分片比较，不是测地凸性、全局 Lorentz 距离、全局因果关系或最大曲线理论；控制只检验一般根与边界，不提供 H∧New∧¬Old 完整见证。

## 4. 正式验证证据（提交方自审）

- 运行历史（全部保留）：`sg27_run1`（V=`c94065b`，run_id `20261106T041111Z-2764676-sg27_run1`，12:11:11–14:08:24 +08）`FINAL VERDICT: FAIL (steps rc=0, structure rc=1)`——363 步全部符合预期、审计/身份 PASS，唯一结构失败为 `#print axioms` 请求 196 ≠ 可解析输出 195（无公理纯定义 `logVec` 打印 `does not depend on any axioms`，冻结 `sg08r_integrity.py` 正则只认 `depends on axioms:`）；V2 只改审计生成器（排除无公理常量的请求，其空公理闭包仍由 `#sg_audit` 检查）、重生成 `audit/SG27Audit.lean` 并改正两处 SG-26 沿用日志文字。
- `sg27_run2`（V2=`91f15f8c0efbbfa470ea1ce5309139ddc45bbb0e`，run_id `20261106T083240Z-2903257-sg27_run2`，16:32:40–18:14:10 +08）`FINAL VERDICT: PASS (steps + structure)`，console 146 B SHA256 `e703821f…7e8f`（启动命令未追加 `verify_exit=` 行）；启动该运行的会话在结束后因 API 连接中断未读结果，由 22:13 +08 恢复的会话登记。随后 N `4e78140` → D `f10d226` → core r1（`1d22c2ca…570b`，CORE CHECK、解包 sha256、冻结结构检查 PASS）已建，但人工逐段对照 core README 发现第 2 项“包装外的动作”清单只列到 V 前准备（漏列 12:05 /clear 后重启的 4 条只读命令与 V 后 release 侧步骤），且称 guard.log 记有非管道 stdin 拒绝（guard 对 exit 3 不写记录）→ core r1 与外层草稿 draft1 保留在 `release/sg27/` 不交付；V3 只改 `scripts/sg27_package.py` 该项文字（数学、C1、规格、审计不变）。
- 有效运行：V3=`e481f9fc16cdce6050b8ef518e68ed1c368160da`；`sg27_run3`，run_id `20261106T143028Z-3044982-sg27_run3`，2026-11-06 22:30:28 – 2026-11-07 00:08:46 +08（setsid 脱离会话，后台等待器等待）；`logs/sg27_run3/FINAL_VERDICT.txt` = `FINAL VERDICT: PASS (steps + structure)`；console 原件 `logs/sg27_run3.console.log` 160 B，SHA256 `6e5e744fe6d341c06d963356ae354cf936aa7dbc16e2157292071d51122b43d6`（含 `verify_exit=0`）。
- 结构检查 `logs/sg27_run3.integrity.json` PASS 0 失败：363 命令行/363 唯一步/269 闭包模块/269 elab 日志；主审计 `#print axioms` 请求 195=输出 195（同序）；源校验路径 533。
- 363 步全部达到预期退出码（338 个 0、25 个预期非零：23 个导入负控 SG-06 … SG-27（含 SG-11R）、autoImplicit 负控、generic 负控，均在目标处失败）；268 模块 elaboration（另含 root）0 error/0 warning；源 pre/post 一致；`lake build` 8975 jobs；禁洞扫描 362 文件 0 发现；审计 0 `sorryAx`。run3 的 audit.log 与 run2 仅起止时间戳两行不同。
- 审计：`SG-AUDIT PASS`（269 模块 / 7421 常量 / 5606 公开，全部公理闭包 ⊆ 标准三公理）；`SG-ELISIONS` 201（194 证明参数 + 7 深项截断，0 未解析）；`SG-DEP PASS`（10 模块 275 常量，核心 113，复用表内冻结工具 35、Lorentz/LeviCivita 代数 71，控制 53，19 个构造与 30 个 C1 目标/块/输入不存 SG-27 C1 后生产定理，正向调用 46）；`SG-DEP-PRIVATE PASS`；`SG-REG-INPUT PASS`（5 个一般目标 16 个假设 binder，仅 chart/atlas 成员/点/source 成员，0 个 C1Along binder）；`SG-AUDIT-LOCAL PASS`；SG-26 … SG-06 审计/期待回归与导入控制均 PASS；`audit/SG27Expected.lean` 8 条 rc0。
- 身份（运行内 `logs/sg27_run3/identity.log`）：258/258 非 root 旧模块 blob 相同；旧公开名 5366、旧 (名,模块) 记录 5375（合同冻结数，均 OK，0 丢失、0 类型变化）；新增公开常量 230；owner 集合增长 1：自动生成方程引理 `TwoChart.gamma.eq_1` 由新控制模块 `C2CausalCtlTwo` 再实现（披露，不隐藏）；C1 三文件 blob 与 C1 `c9a174a` 相同；对 sg26/sg25 单模块可见性 0 违例；`IDENTITY VERDICT: PASS`。
- 类型附录 `notes/SG_27_TYPES.md` 由 `sg27_run3` 审计重新生成（1998430 B，SHA256 `ced45b45346cc6da1acbcd02cc7ad9f4ea79259cd1f846f2ee258edeac903af1`；与 run2 版仅首行来源路径不同）。
- 自包含：运行 `sources_pre.sha256` 所列全部 533 个输入（含 9 份历史审计日志）将由打包器逐项哈希强制随 core。
- 已知日志文字勘误（不改检查逻辑与结论；已运行文件不改）：(1) run1 所用审计的两处 SG-26 沿用文字（SG-DEP “store no SG-26 post-C1 production theorem” 实际检查 SG-27 生产定理；SG-REG-INPUT 括注 “(chart coordination …)” 为 SG-26 空转沿用）已在 V2 改正；(2) run2/run3 的 `SG-DEP PASS` 信息仍含两处模板沿用文字：控制分层说明写 “stay inside core + SG-17 … SG-25 layers”，实际允许集合（`scripts/sg27_gen_audit.py` 的 `coreAllowed`/`ctlExtra`）还含 SG-26 `C2Exp*` 模块与 SG-26 控制模块，应读作 “SG-17 … SG-26”；“outside the plane-wave control (0 constants …)” 为 SG-23 模板沿用，本轮无 plane-wave 控制，0 常量属实。二者只是日志说明文字，不另起 V/运行。
- 证据性质：提交方自审的 Lean 运行记录；不是独立内核复验或干净重建（增量构建，未清缓存）。
