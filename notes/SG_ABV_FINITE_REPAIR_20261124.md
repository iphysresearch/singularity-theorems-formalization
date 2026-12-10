# A：实际有限图修复、共同负余量与因果核心辅助（2026-11-24）

原 A∧B∧V goal 保持 ACTIVE。数学源码 `7aa692ccd6f29d2a9bffe57f0b2f91a656b17c24`，基 `b0d3ca4a`；新增 14 生产模块与 1 消费者审计，共 2150 行，全部显式进入 `SingularityLab.lean`。A OPEN；B 已在 `94884642` 证明一般非空同一时空 goal witness；V FINAL_OPEN。本文件记录中间定理，**未宣称由 focal certificate 得到指定端点的全局 Chron，也未宣称 HP 原定理闭合**。

## 已复用的基线

同一真实嵌入曲面的缩图、实际切映射与无序两法向支换图、三图复合、方向空间的实际拓扑与紧性，均复用既有验收。实际全局正齐次连续尺度由有限分割单位构造；不假定时间场光滑来固定尺度。实际全局膨胀 `fixedScaleExpansion` 已证明连续、严格负，紧性推出统一 ε>0；实际固定仿射尺度的最大法向射线已有共同 2/ε focal-or-finite-LUB 界。在完备性反设下得到全部有界 focal/index 输入。这里没有重新使用旧无条件 hfuture 或 Cauchy 双交点前提；既有反证保留。

## 新定义与定理矩阵

所有几何模块都使用原实际 `LorentzSpacetimeC2 E X`：E 为有限维实赋范空间，X 为 Hausdorff、第二可数、实际平滑 atlas 流形。若某个纯分析/拓扑引理不需要全部这些条件，其 Lean 类型使用更少条件。所有额外条件都是明确的导数、开集、紧集、曲线或真实几何谓词，不引入未定义 regularity/global-hyperbolicity 名称。

| 模块 | 实际结果 | 完整前提与状态 |
|---|---|---|
| `C2UniformChartRepair` | 紧相位像上的统一 Lipschitz 常数；`LorentzMetricC2.chartPhaseEnergy(q)=g(q.1)(q.2)(q.2)` 实际 C¹ | 给定实际紧参数集、公共闭参数盒上的连续像、中心实际域内/环境连续性；由实际 C² metric 构造常数，非外给 Lip control。PROVED |
| `C2ChartRepairEnergy` | 两个实际相位像共用常数；相位 o(s²) 推出能量 o(s²)；raw≤−ηs²⇒repaired≤−η/2*s²<0 | 实际两相位闭盒 C⁰、中心在实际 metric domain、统一相位 o(s²)、η>0。PROVED CONDITIONAL ANALYTIC INTERFACE |
| `C2NonlinearJunctionRepair` | β=(b−t)/(b−a)、Δ=eRight(left)-eRight(right)、实际 inverse-chart 修复曲线；β(a)=1/β(b)=0；实际速度、gA、精确端点、源/target、未来方向 | a<b；实际 raw 图代表 C¹/导数，实际 target 及 source 条件；明确估计相位误差≤(1+abs((b−a)⁻¹))*normΔ。不同分支/profile只需接点值相等，真实切映射对应；不要求 affine transition/接点导数相等。PROVED |
| `C2FiniteAtlasSubdivision` | 实际连续 γ 的严格有限 atlas 细分 | a<b、γ 在闭段上实际连续、实际 atlas 开覆盖；由 Lebesgue 数和最小终点网格构造 N>0、严格单调 t 与每段实际图。不是假设整条分支落在一/二图。所有段长>0。PROVED |
| `C2LinearRepairTimelike` | `c2LinearRepair_tlPiece_eventually`：实际修复曲线为未来 TLPiece，左右端点精确匹配，负密度余量 η/2 | a<b，ρ/η>0；真实 raw 图源、闭盒 C⁰且中心环境 C⁰、实际 C¹/HasDeriv；Δ 实际接点差、Δ(0)=0、Δ 闭盒 C⁰、Δ=o(s²)；raw密度≤−ηs²、中心未来时间场配对<0。Δ=o(s²)由已证实际 trD 桥推导，密度余量由后续 profile 定理推导，仍须在有限族上同时实例化。PROVED CONDITIONAL LOCAL GEOMETRIC RESULT |
| `C2ChartRepresentativeExtension` | 紧实闭 cell 上实际 C¹函数的全局 C¹紧支撑延拓；实际平行 null partner 的 Le/归一化/实际 trD 接点兼容 | 对每个 cell 只需 γ(Icc)在实际图源且在实际测地线域，真实 C1Along L；nullFrame 的 parallel_l 推出 C1Along，cross 推出 g(Le,deriv(eγ))=−1。χ的 tsupport 在实际 C¹开域，域外用真实零 germ 证明光滑，非点值论证。PROVED，延拓/归一化不是 provider |
| `C2FiniteTimelikeRepair` | `c2Chron_of_finite_tlPieces`/`c2Chron_of_finite_eventual_tlPieces` | N>0、每段实际 TLPiece、精确实际左右端点；有限交构造公共 δ>0，原 Chron.trans 构造实际有限分段 C¹曲线。不同速度可以成角。PROVED CONDITIONAL FINITE CONSUMER |
| `C2RadialCellMargin` | 全局 C¹ νe 与同一全局 ν 在 cell 上值相等；真实径向修正有 uniform Peano 与共同 κ=−avg/4>0 raw 余量 | 实际 geodesic/C1Along V、a<c、闭 cell 在域和选定真实图源、实际 null/screen 正交、已构造全局 C¹ Le 且实际归一化；avg<0；Q=实际径向 second coefficient 在 OPEN cell；ν 的实际积分差公式。没有全分支单图条件、没有 future 或 affine 条件。PROVED |
| `C2HeadProfileMargin` | 实际 surface-start head 的全局 C¹ profile 与同一 κ、uniform Peano | 实际 IsNullNormalSurfaceAt、真实 V、0<τ∈域，真实小 head 在基图源；null、Le C¹及实际归一化；Q 为 head 的实际 second coefficient、head first coefficient=0 在 OPEN head；实际 ν 积分差；avg<0。保持 head 实际存在，不把它扩展成全射线图。PROVED |
| `C2ChartCorrectionPhase` | 显示的 `c2ChartCorrVelocity`；构造较小闭 σ盒，实际 chartCorr 源、chart read/velocity 联合 C⁰、实际 C¹/导数与 famDensity=实际图能量 | 真正 SG40 open raw box 的 source/HasDeriv、raw read/velocity C⁰、全局 C¹ ν/Le。actual e∘e.symm 身份仅在真实 open target 邻域内求导。PROVED，无相位/速度结论 provider |
| `C2RawJunctionContinuity` | chart-read C⁰+实际 source⇒环境 C⁰；缩小闭 σ盒使两支都在接点右图源且真实 Δ C⁰；实际 corrected junction 的 little-o | 实际连续端点、中心接点相同/实际 overlap；对于 little-o，未修正两支仅需 s 近零时接点相等、ν值相等、真实 trD 对应。全部 source/target events 从真实连续性构造。PROVED |
| `C2SurfacePrimitive` | actual Q 的 L¹/总积分与 head/rad₁/rad₂实际 second coefficient；ν(t)=¼∫₀ᵗ(Q−2SI/b)，ν0=νb=0，C⁰及任意闭 subcell ν差公式，avg=2SI/b<0 | 实际曲面 normal ray、实际 V₁/V₂ C1Along、0<τ<t₁<b∈normalDom、V₁0=surface tangent/V₁t₁=V₂t₁/V₂b=0、小 head source、实际 SI<0。调用 SG39 surfaceDensityIndex；不使用旧 haff/两图/L provider。PROVED |
| `C2PostFocalAssemblyHelpers` | ONE 初始未来法向⇒实际整域未来/null/非零及构造小 head；canonical raw节点/修复cell定义及精确端点；实际嵌入 carrier 的 moved-start Chron⇒IFut | 只给当前这条实际 ell(u₀) 的 future 初值，非全部±法向同时 future。端点要有实际 source；carrier 消费者使用同一 `C2EmbeddedCarrierChart` 的 parameterOpen/image_eq，选择实际非零小 s。最后消费者仍以真实 Chron 为输入，不当作已证焦后 Chron。PROVED |
| `C2CausalCoreHelpers` | actual JBar closure/closedness/chronology reverse obstruction/actual causal左右饱和；SC+无过去端点的真实 causal ray 逃离任意紧集；actual conjugate pair产生 Chron；全域 achronal 或逐段 lengthMax 最大 causal线的排除 | JBar不是假定全局闭 J+，未证明 JBar×JBar传递。紧逃逸显式依赖 SC 和 NoPastEnd；两条 full-line 排除显式依赖 AllCausalGeodesicsConjugate 与一个实际 full maximal causal线及全域相应性质。该 full线和 SC 尚未从 HP 原假设构造。past-boundary排除只覆盖 t₁<0 的过去内部共轭对，不能排除未来任意共轭对。PROVED CONDITIONAL GLOBAL HELPERS |

## 实际负指数到指定终点仍缺的总装

1. 在实际 focal/index certificate 的 `negative_index` 上指定 b>focal.t₁，取得同一曲面、同一 normal ray 的 w/V₁/V₂/screens。只给 ONE 当前初始未来法向；新 small-head 定理构造 τ，复用 SG39 actual primitive。
2. 保留真实小 head `[0,τ]`；严格细分 `[τ,t₁]`、`[t₁,b]`。在每个 cell 同时选出由实际 nullFrame.parallel_l 构造的 Le 和由实际 primitive 构造的 νe；phase/margin 定理给 raw corrected C_i。
3. 必须显式证明原未修正家族在每个人工接点、τ与t₁处相等，原 SG35 head/radial端点公式和 V₁t₁=V₂t₁ 承担这一义务。所有 νe 的值相等于同一 ν，Le 在真实 trD 下匹配，推出实际 Δ=o(s²) 与闭盒 C⁰。
4. 对 ONE 完整扁平有限 cell 列表调用修复及有限 Chron。canonical node 是上一 RAW cell 的右端；第 0 段 previous=C₀/Δ₀=0。若分块处理径向段，块的第一段必须使用前一块的实际外部 anchor，不能错误地把该块首段 Δ设为0。修复保存每段 raw 右端，故不累计误差。
5. 用 ν0=νb=0、实际 head start 和 V₂b=0 证明首点精确等于 σ(u₀+s*w)、末点精确等于指定 γ(b)。再用真实同 carrier 的 parameterOpen/image_eq 消费为 IFut。尚未给出一个完成步骤 1–5 的无 provider 总定理；因此目前未声称指定 γ(b) 已退出 EFut。

## 从该桥到 HP p.538 / p.544 的精确余链

闭陷俘面支仍需：实际未来边界生成线的全部初始法向归属/仿射归一化、实际最大流在紧初值×公共时间段上的联合连续、焦后退出后的 horismos 截断与紧性，以及适用于可能非 achronal 原陷俘面的真实 achronal trapped-set 构造。不能直接假设原曲面 achronal。

p.538 必须从原 chronology+all-maximal-causal-conjugacy+future/past trapped set 推出矛盾。缺少实际 C² ChronStrong、CauchyHorizon/compact causal disconnection、双向近最大长度受控曲线与全双侧 maximal causal line 构造。单侧 past-frontier trace 不足：共轭对可能在其 future 区间。timelike line 所需是全段 proper-time lengthMax，不能替换为 achronal。已存在 actual `SG40Spec.revC2`；尚缺全局 causal/PW/geodesic/conjugacy 的 time-reversal API。旧 `C2HPGlobalBridge` 的若干过弱几何输入对应过强额外 fields 不作为忠实最终目标。

p.544 的 reconverging 光锥支仍须覆盖原文要求的全部生成线；紧类空超曲面支须有真实同一嵌入对象及局部图/覆盖和时间对偶。非紧 Cauchy 面仅用于有该假设的独立 Penrose 子定理，不加入 HP 原最终假设。实际有限最大仿射端点仍须由忠实 A 总定理消费产生，不能用 local focal、坐标图结束或外给 global bridge 代替。

## B 与控制/见证边界

B=PROVED_GENERAL_GOAL_WITNESS，源 `94884642` 的同一实际连通四维 smooth Window 完全复用：真实 Ricci/仿射测地线，全部 H/New/¬Old、两类完整测试各自非空、同一 TL16 上真实负 Ricci 和平均补偿；类光平均覆盖全部规定测试/每起点/双方向；公共 `BounceWindow.actual_goalWitness` 与 `spacetime_incomplete_endpoint`。冻结 `P07PlusSpec.lean` SHA `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e` 不变。旧要求双类负补偿的更强证书未宣称，此 NCC 模型不具负-null补偿。不是 EFE/曲率爆破/最大物理发展结果。完整展开与命令见 `P07PLUS_BOUNCE_GOAL_REPORT_20261124.md`。

Minkowski 控制、原独立 witness 和旧反证保持；没有把控制对象变成物理解，没有以非空点纤维替代同一时空见证。本块所有新结论的未消除输入在上表列出，A 总定理仍 OPEN。

## 验证

21 项同提交检查全部 rc0/完整性 PASS：主入口 `lake build SingularityLab`（9192 jobs）、490 production/audit 源码扫描（0 findings）、新消费者、旧反证回归、冻结 P07Plus witness 审计、实际 B goal 回归、全库公理审计，以及 14 新模块逐个 non-fresh `lake env leanchecker SingularityLab.Geometry.<Module>`。全部 708 项清单一致，SHA `a82bc170763f3f04d9f5addc8c046c3c8cc7a0419d2934bca5ca9fc78756045a`；全库11724 constants / 8997 public，仅 `{propext, Classical.choice, Quot.sound}`。各条命令、rc、源码点与清单完整性见 `logs/finite_chart_repair_checkpoint/receipt.json`；新公共消费者 `audit/C2FiniteChartRepairCheck.lean` 也实际消费未改动的一般 B witness。

精确命令族（每条均经独占 `bash scripts/sg_scoped_verify.sh <unique-tag> ...`，21条实际展开在回执）：

- `lake build SingularityLab`
- `python3 -I scripts/sg_abv_source_scan.py audit/C2FiniteChartRepairCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean`
- `lake env lean -DautoImplicit=false audit/C2FiniteChartRepairCheck.lean`
- `lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean`
- `lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean`
- `lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean`
- `lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean`
- 对上表14模块逐一 `lake env leanchecker SingularityLab.Geometry.<Module>`，无 `--fresh`。

14模块之前还各有实际增量 `lake env lean -DautoImplicit=false <production-file>` 源检查；所有失败/诊断/终止运行原样保留。径向 source_r1/r2 为性能诊断主动终止 rc143，r3/r4 为诊断失败；r5 显式给 `ContinuousOn.comp` 内映射后7秒 PASS。其他 parser/隐参/namespace/germ/let展开错误修复后均使用新tag重验，未覆写旧回执。

语义记录 `logs/nonlinear_repair_semantic_review.md` 明确区分草稿作者自检与 root 所写部分的交叉复核，不能当作最终 V 的独立总证明验收。未清缓存/未改锁定环境/未写其他工程/未执行最终 isolated 或 fresh V。
