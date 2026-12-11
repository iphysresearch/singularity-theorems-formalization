# 实际光锥面积与几何三支入口（2026-11-24）

数学 `296f22c5a2f8d8fd1f2674c4849fa79b6295f249`，基 `4cfff16f`/前数学 `f43721c0`，分支 `singularity-lab`。七新模块1282行全部入根，14同提交检查PASS。当前registered finitePW-C¹因果关系上的原型p538核心、面积表达几何三支及真实有限最大仿射端点均已证。独立审计发现原HP连续极限causal/全程smooth timelike与本关系的比较字典尚未形式化，故原A总OPEN；B一般正向witness已证；V FINAL_OPEN，总goal ACTIVE。

## 定义与真实几何桥

共同是原actual LorentzSpacetimeC2、有限维实范数模型、Hausdorff/第二可数/smooth atlas groupoid。七模块均不引入unprovedJacobi/flow/compactness/core provider。

| 模块 | 定义和已证结果 | 精确假设范围 |
|---|---|---|
| C2PointConeVariation | 显式quadratic angular direction k+Σwᵢfᵢ+(Σwᵢ²/2)l、实际初始metric nullframe、actualmaxGeo family、真实varField angularJ；LocRep给整actualmaxDom Jacobi/J0=0/covDJ0=screen | Jacobi计算甚至无null/frame/completehyp；合法frame存在需dim4/nullk/k≠0；null/future邻域由真实metric/frame和futurek推出 |
| C2PointConeArea | 真实角向Jacobi的Gram、area=sqrt(detGram)、Θ=derivlogarea；transport实际parallelframe，Gram=AᵀA，area=absdetA，regular处logarea导数=matrixθ；A/t→I、area/t²→1、tΘ→2及真实初始膨胀 | 实际初始nullframe、dim4；每点/邻域只actualdomain合法，regular处area>0显式；无Ricci/generic/complete/reconvergencehyp |
| C2PointConeTrigger | 实际pointconj↔angulararea=0；firstzero=sInf+MVT在首caustic前给正area/由正转负Θ；已conjugate或旧caustic后负θ皆推出before-first实际再会聚；与冻结Rec等价 | nullk/k≠0、dim4、真实合法点；Jacobi完全从前模块真实family构造，不假matrixdata/初值 |
| C2PastConeAreaBridge | 所有原future-null v上的实际pastGeo p(-v)、同actualmaxDom；面积条件↔冻结全rayRec；明确邻近angular初速亦past；面积前提直接到finiteendpoint | iff只dim4；endpoint只原chrono/Ricci/generic/dim4及actualall-ray area前提，complete只反证内部 |
| C2PointConeFrameInvariant | anylegalnullpartner/O2screen/tangentkshift经actualJacobi唯一性给fieldchange；area、Θ在actualD精确相等，existframe↔forallframe；实际allv/allframepastArea↔冻结Rec | 两实际合法frames与dim4；非空合法frame由actualLorentz代数构造，不把forallframe当空真 |
| C2PointConeChartInvariant | 任意atlas初始数据实际trD运输后同一物理family/maxGeo；每legal t真实angularslice可微；repangularJ=chart导数；Gram=任意chartmetric配对这两个真实导数 | 每个t的actualDom与当前输出chartsource，原actualtrD_inv/metriccompat；不假整段在一个chart，不用smooth-spacetime cast |
| C2HP1970GeometricInitial | 实际三支面积initial：同embeddedfuturetrappedD OR ∃p全v全legalframe actualpastArea OR 同embeddedcompacthypersurface；dim4下↔冻结Initial；公共几何Ricci有限端点 | 最终原ConnectedSpace、dim4、chrono/Ricci/generic与这三个真实几何前提；无GH/noncompactCauchy/core/complete额外假设 |

名称前缀 `SingularityLab.Geometry.LorentzSpacetimeC2.`（纯direction函数/线性trD公式在Geometry）。最终公开 `c2_hp1970_geometric_ricci` 的结论：∃真实G/D，IsMaximalSpacetimeGeodesic G D，∀t∈D actual非零futurecausalcone，∃有限T其为D未取到IsLUB或IsGLB。端点upper OR lower，不声称future-only/null-only/曲率发散。

`c2HP1970AreaInitial_iff` 给同一S的实际面积三支与冻结三支的证明等价，冻结目标/H/Old/New均未改。`c2_hp1970_causalCore`、`c2_hp1970_ricci`、三个独立分支finiteendpoint、BounceWindow.actual_goalWitness同一根同时导出。精确全部公共声明/源码SHA：`logs/literal_cone_geometric_public_declarations_20261124.json`；实际消费者 `audit/C2HP1970GeometricCheck.lean` 打印实际面积/全v全frame/三支定义并调用完整finiteendpoint。

## 实际域、时间方向、非空与control

角向family是actualmaxGeo初值解，导数由已证actualflowphase映射求出；没有选一个'合适Jacobi'作为hyp。actualdomain开性给neighborhood/equality，未预设D=ℝ。pastcone始终S自己的Geo p(-v)0与正t；原future v保持forall；past邻域展示用同6-field physicalframe在revC2重建，未擅自把S/revS的chosenGeo说成rfl。

actualinitialframe只metric代数条件，k非零由cross=-1；fourdim/nonzero-null保证合法frames实际存在。单点源{p}有真实witness p；trappedcarrier D/Hypersurface各有同carrier真实nonempty；B两complete测试族各有真实同S witness。unitdirection集compact和allgeneratorcoverage已证，本块未额外假非空或声称另证了每点该集合独立Nonempty定理。

初始coneGram面积不是matrixabsdet的定义，absdet和θ等式均是证明。首caustic前正面积/初始正膨胀/随后负膨胀由真实vertexlimits/firstzero证明，已共轭ray包含在等价式中；allframe与任意actualatlasmetric-reading都已证。未声称另建抽象projectivizedcone、任意非线性angular重参库；本构造给具体真实nullangularfamily及frame/chart-independent面积/膨胀。

旧Minkowski局部controls/独立witness保留；不作真实奇性时空。旧无条件hfuture/Cauchy错误前提依旧反证回归PASS，不进入最终证明。B是registered光滑LorentzSpacetime范畴的一般正向GoalWitness，旧强both-negative证书不声称。

## 独立审计发现的准确未闭项

新独立审计已全文核对主要lemma，目前未发现本cone几何、同D、量词或B正向witness的额外数学缺陷，但原A1/A2还要求经典曲线类别忠实。HP p533 timelike为smooth、causal为连续极限；当前C2Chron/C2Caus是有限PW-C¹端点关系。应正式定义原limitingcausal class，以actualconvexchart closedlogRel和compact细分证明同端点PWcausal；证明必要反向及PWTL↔原smoothChron的实际smoothing。不许用'original finitePW'措辞当该桥已证。

文档还承诺time-dual几何分支，要交实际pastclosedsurface/futurecone独立包装，不删除承诺。既有EnergyDictionary.HPConvention是正式切空间signature/Ricci字典，但需要明确实际C²实例与原HP curvature commutator约定，不能仅metric负号宣布所有Riemann对应。独立审计报告正在封存；这些是A剩余义务，不能由typed theorem绿灯绕过。

B4比较边界：既有notes的Tipler1978 Thm4、FG2011矩阵已覆盖族/权重/量词/其他几何/结论。BounceWindow对每条completeunitTL有L¹严格正总Ricci积分且NCC，所以位于该表Tipler条件交叠范围。本见证的严格性确切为同H下Old→New严格扩大、两非空测试族和同线真实负Ricci/补偿的Lean证书；不宣称超越Tipler适用类或新的文献优先性。

## 验证与当前矩阵

14同提交checks rc0/完整性PASS；root9275jobs；scan575production/audit files、0findings；全库12421constants/9521public仅标准三公理；七新module非fresh kernelsPASS。802项pre/post/currentSHA及HEAD一致，manifest SHA `748147edd17a325ec52defa9b8eb2315b1917c76403ae6ad4fa583f2d58bf602`；回执 `logs/literal_cone_geometric_checkpoint/receipt.json`。前90新增A模块未改，累计97个入根。

命令均root独占串行 `bash scripts/sg_scoped_verify.sh <unique-tag> ...`：

```text
hpg_committed_b_goal_regression_r1 : lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean  # rc=0
hpg_committed_consumer_audit_r1 : lake env lean -DautoImplicit=false audit/C2HP1970GeometricCheck.lean  # rc=0
hpg_committed_frozen_goal_audit_r1 : lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean  # rc=0
hpg_committed_global_audit_r1 : lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean  # rc=0
hpg_committed_kernel_c2hp1970geometricinitial_r1 : lake env leanchecker SingularityLab.Geometry.C2HP1970GeometricInitial  # rc=0
hpg_committed_kernel_c2pastconeareabridge_r1 : lake env leanchecker SingularityLab.Geometry.C2PastConeAreaBridge  # rc=0
hpg_committed_kernel_c2pointconearea_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeArea  # rc=0
hpg_committed_kernel_c2pointconechartinvariant_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeChartInvariant  # rc=0
hpg_committed_kernel_c2pointconeframeinvariant_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeFrameInvariant  # rc=0
hpg_committed_kernel_c2pointconetrigger_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeTrigger  # rc=0
hpg_committed_kernel_c2pointconevariation_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeVariation  # rc=0
hpg_committed_legacy_regression_r1 : lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean  # rc=0
hpg_committed_root_r1 : lake build SingularityLab  # rc=0
hpg_committed_scan_r1 : python3 -I scripts/sg_abv_source_scan.py audit/C2HP1970GeometricCheck.lean audit/C2HP1970RicciTypedCheck.lean audit/C2HP1970CausalCoreCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean  # rc=0
```

开发失败保留：Variation r1仅不同位置rw不存在pattern；ChartInvariant r1仅product-derivative projection与lambda beta显示，已新tag修正；PastBridge在r1通过后补真实past邻域展示，r2/module通过。六draft作者fidelitychecklist SHA f14e81850414264b72bfe7ced64c67e1ef709faa9a61676a8c00b0f21e314f15，root独立全文阅读/编译；不是最终独立全goal验收。新独立审计按完整原goal检查并指出class字典OPEN。

| 分类 | 状态 |
|---|---|
| 已证 | registered实际C2 p538core、三支几何面积/actual同carrier入口、frozen与actualarea完整Riccifiniteendpoint |
| control/中间hyp | 真实variation/frame/wholeDom/negative-section与compactexits全部由geometry推出，无外部core；原独立controls保持 |
| A OPEN | 原HP continuous limitingcausal/smooth chronology比较；time-dual承诺；实际C2 sign/index展示及最终独立原文复核 |
| B PROVED | actualBounceWindow一般GoalWitness/真实finiteendpoint；文献贡献限定如上 |
| V FINAL_OPEN | 未isolatedclean/fresh，须fullfaithfulA/B全部闭合后执行 |

下一条执行义务是曲线类别字典，writer仅logs准备实际localclosedcausality/compactpartition桥；root接time-dual与actualsign显示。SCC/WCCC仍需EFE/MGHD/延拓/渐近与genericdata证明链，本结果不自动给出它们。

独立完整原goal审计已封存：`logs/final_independent_semantic_audit_20261124.md`，SHA `6eb8aaee9d63b3f2f42cddac74fc5b2aa87c4cd9f1c0c7a8f2959def4e32cd55`。未发现新增B数学阻塞；A原curve类别与sign展示仍OPEN。审计只读，不执行编译。
