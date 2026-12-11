# 原 C² HP p.538 因果核心与闭陷俘面分支验收（2026-11-24）

数学提交 `03d60a1a1496c3c56d6ea7433c2c0088460713f2`，基线 `a25baf2d`；分支 `singularity-lab`。17新模块、1738行全部进入生产根。A 的 p.538 核心和 p.544 闭未来陷俘面分支已证明；完整 p.544 原三支总定理仍 OPEN。B 正向一般 witness 保持已证；V 最终隔离/fresh OPEN，总 goal ACTIVE。

## 实际公开成果及全部最终假设

共同范畴是现有 `LorentzSpacetimeC2 E X`，有限维实范数模型、Hausdorff/第二可数 charted space 和原 smooth chart-transition groupoid；度规/连接/曲率/测地线/仿射域均为原实际定义。无新未定义 regularity 或 compactness 形容词。

以下名称前缀全部为 `SingularityLab.Geometry.LorentzSpacetimeC2.`。

- `c2_noCompactCausalDisconnection_of_HP`：只需 `C2IsChronological` 和 `C2AllCausalGeodesicsConjugate`；结论对每个真正 compact K，原全部有限分段因果曲线类不能被 K 因果隔断。SC 是从这两个原假设实际推出，未另设SC/line/nearmax/alignment/maximality provider。
- `C2IsFutureTrapped.contradiction_of_HP`、`C2IsPastTrapped.contradiction_of_HP`：各需原 chronology/all-maximal-causal conjugacy 加同一 Z 的原 trapped set。原谓词逐项是 Z非空、对实际Chron achronal、closed、其实际 EFut 或 EPast compact。没有把 compact set 当 trapped set。
- `c2_hp1970_causalCore : S.C2HP1970CausalCoreStatement`：证明冻结的 p.538 原目标；展开为 ConnectedSpace X、finrank E=4、chronology、所有实际最大非零未来causal geodesic上有真实共轭点对、存在未来或过去 trapped set → False。证明实际不需前两项，因果版本更强。`C2HP1970Statement.lean` 原冻结定义及其中历史 OPEN 注释保持未改；本模块定理是当前证据。
- `C2EmbeddedFutureTrappedSurface.hp_not_causallyComplete`：同一实际嵌入 D、finrank E=4、chronology、C2RicciConvergence、C2CausalGeneric → ¬C2IsCausallyComplete。D 是非空/紧/闭同carrier，各点有实际 C² selected future trapped patch 和参数开集到同carrier的embedding/image_eq；两条未来null法向不同、实际膨胀严格负，均由既有数据及已证兼容/方向紧性/统一负界消费。generic是沿每条实际最大causal geodesic某处曲率一般性，不替换为逐点Ricci正。
- `C2EmbeddedFutureTrappedSurface.hp_finite_affine_endpoint`：同上全部原几何假设，给实际 G/I，G在I上真正maximal，I上每点非零future causal cone，以及有限实数T，其为I未取到的IsLUB或IsGLB。有限端可上可下；没有声称future-only/null-only/曲率发散。`C2IsCausallyComplete`仅在反证内部使用。

无 global hyperbolicity、非紧 Cauchy 面、C2HPGlobalCoreComplete 或等价待证结论输入。原规格 H/Old/New、冻结P07PlusSpec与C2HPDefs/C2HP1970Statement自 B 提交均未改。

## 实际构造链与新定义

`C2GSeg`存真正曲线γ/开连通实际geodesic域J、Icc01⊂J、真实端点、原properTime=ℓ，以及01上非零futurecausal cone；由实际radial/logRel定理构造。`C2PastChain`/`C2FutureChain`保存同一原family/U的真实markedparameters、实际segments/limits/percell界与真实vertices无极限；后续定理证明全部有限block累计长度，而不是存结论作provider。`C2TLs`是实际geodesic的严格TL近似长度或零长causal支，直接由度规常能量区分timelike/null推得；`C2CLIn`既有反身零支允许点不在C，仍披露；nearmax选择由原Chron+chronology排除该支。

实际紧命中从ONE近极大家族构造同U/m/x的两侧链，两逃逸端点排除endpoint-limit alternatives。actualcorner变分把非正比例连接变为严格更长原PWTL，累计noLonger排除它，故同侧和anchor正比例是定理结论。正affine重标及实际测地线唯一性/extend把所有segments放到ONE实际maxGeo/maxDom。vertices无极限使参数在实际D内共初/共尾：若有域内界，实数ciSup及D内连续性会给物理vertices极限，矛盾。全程不设D=ℝ。

跨anchor积分精确分解为两侧Σ，零段单独处理，不把退化区间当PW causal piece。原mixed noTL变为任意i/j都无长于G[sPi,sFj]原properTime的实际PWTL。任取原hconj给的真实共轭pair，用共初/共尾把它夹在vertices内，原SG30 arbitraryspeed变分给更长原PWTL，矛盾。这闭合noCompactDisconnection；既有actualhorizon发动机给future trapped矛盾。

past分支显式反射原PW曲线和有限参数域，交换两逃逸序列；证明revC2 EFut=原EPast以及SC时间反转，从实际past trapped得到原S的disconnection。共轭pair矛盾始终在原S，无未经证明的Jacobi时间反转桥。

闭面分支在explicitcomplete反设下复用原Ricci/generic→allconjugate、同carrier方向紧性/统一ε/fixedaffine bound/焦后指定点actualChron、真实normality与generatorcoverage、jointflow/compactEFut、实际SC/localachronal和faithfulinner。core给矛盾，既有c2_exists_incomplete_end给真实最大域有限未取到端点。

## 新模块 theorem map（全部入生产根）

| 模块 | 实际结果 | 状态 |
|---|---|---|
| `C2RadialGSeg` | 真实radial causal affine segment/原properTime/actualdomain | PROVED |
| `C2PastGeodesicChain` | 实际原family incoming QL chain及cell长度上界 | PROVED |
| `C2PastChainLength` | 所有incoming finite block参数序/累计长度上界 | PROVED |
| `C2GSegReverse` | 真实segment及CLIn反射，原metric不变 | PROVED |
| `C2FutureGeodesicChain` | 同family future QL chain及累计长度上界 | PROVED |
| `C2ChainNoLonger` | 任意同侧/mixed vertices no longer originalPW TL | PROVED |
| `C2TwoSidedNearMaxChains` | 实际compact hits，同family/U/m/x双侧chain非空 | PROVED |
| `C2TimelikeLengthAlgebra` | 原PWTL正长度/concat/保留strict threshold的mixedpushup | PROVED |
| `C2CornerTimelike` | 实际nonunit causal corner→严格更长原PWTL | PROVED |
| `C2ChainAlignment` | 从corner与nearmax实际推出同侧与anchor正比例 | PROVED |
| `C2FutureChainDevelopment` | ONE实际maxGeo/maxDom、域内cofinal/精确长度 | PROVED |
| `C2NoTwoSidedVertexMaximum` | 任意共轭pair外选两侧vertices，真实SG30矛盾 | PROVED |
| `C2PastChainDevelopment` | 同一G/D的实际反射发展/coinitial/精确past长度 | PROVED |
| `C2DisconnectionTimeReverse` | 真实SC/disconnection/PastTrapped时间反射 | PROVED |
| `C2TwoSidedDevelopment` | 同一G/D双侧共初共尾、mixed精确长度和noTL | PROVED |
| `C2HP1970CausalCoreProof` | noCompactDisconnection，原p538未来/过去核心 | PROVED |
| `C2ClosedTrappedHP` | 原闭陷俘面分支¬complete与真实有限maxDom端点 | PROVED |

全部公开声明的准确 Lean 参数和结论保存于 `logs/hp_core_public_declarations_20261124.json`；生产消费者 `audit/C2HP1970CausalCoreCheck.lean` 实际调用冻结核心及完整端点类型，并检查实际BounceWindow一般GoalWitness。

## 验证与控制状态

24检查全部同一数学提交、同一783项manifest，pre/post/current每文件SHA一致、实际HEAD一致、退出0、结构完整性PASS。manifest SHA `680560d4842d7a426147f3da1cfde28086f69676b57f0ba7a1269ce21548c936`。root9259jobs；scan560 production/audit files、0 findings；全库12271constants/9387public的公理闭包只含propext/Classical.choice/Quot.sound；17新增module非fresh leanchecker PASS。完整逐步命令/rc/绑定见 `logs/hp_core_closed_trapped_checkpoint/receipt.json`。

命令均由 `bash scripts/sg_scoped_verify.sh <唯一tag> <下列command>` 串行运行，完整log及独占原run保留：

```text
hpc_committed_b_goal_regression_r1 : lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean  # rc=0
hpc_committed_consumer_audit_r1 : lake env lean -DautoImplicit=false audit/C2HP1970CausalCoreCheck.lean  # rc=0
hpc_committed_frozen_goal_audit_r1 : lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean  # rc=0
hpc_committed_global_audit_r1 : lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean  # rc=0
hpc_committed_kernel_c2chainalignment_r1 : lake env leanchecker SingularityLab.Geometry.C2ChainAlignment  # rc=0
hpc_committed_kernel_c2chainnolonger_r1 : lake env leanchecker SingularityLab.Geometry.C2ChainNoLonger  # rc=0
hpc_committed_kernel_c2closedtrappedhp_r1 : lake env leanchecker SingularityLab.Geometry.C2ClosedTrappedHP  # rc=0
hpc_committed_kernel_c2cornertimelike_r1 : lake env leanchecker SingularityLab.Geometry.C2CornerTimelike  # rc=0
hpc_committed_kernel_c2disconnectiontimereverse_r1 : lake env leanchecker SingularityLab.Geometry.C2DisconnectionTimeReverse  # rc=0
hpc_committed_kernel_c2futurechaindevelopment_r1 : lake env leanchecker SingularityLab.Geometry.C2FutureChainDevelopment  # rc=0
hpc_committed_kernel_c2futuregeodesicchain_r1 : lake env leanchecker SingularityLab.Geometry.C2FutureGeodesicChain  # rc=0
hpc_committed_kernel_c2gsegreverse_r1 : lake env leanchecker SingularityLab.Geometry.C2GSegReverse  # rc=0
hpc_committed_kernel_c2hp1970causalcoreproof_r1 : lake env leanchecker SingularityLab.Geometry.C2HP1970CausalCoreProof  # rc=0
hpc_committed_kernel_c2notwosidedvertexmaximum_r1 : lake env leanchecker SingularityLab.Geometry.C2NoTwoSidedVertexMaximum  # rc=0
hpc_committed_kernel_c2pastchaindevelopment_r1 : lake env leanchecker SingularityLab.Geometry.C2PastChainDevelopment  # rc=0
hpc_committed_kernel_c2pastchainlength_r1 : lake env leanchecker SingularityLab.Geometry.C2PastChainLength  # rc=0
hpc_committed_kernel_c2pastgeodesicchain_r1 : lake env leanchecker SingularityLab.Geometry.C2PastGeodesicChain  # rc=0
hpc_committed_kernel_c2radialgseg_r1 : lake env leanchecker SingularityLab.Geometry.C2RadialGSeg  # rc=0
hpc_committed_kernel_c2timelikelengthalgebra_r1 : lake env leanchecker SingularityLab.Geometry.C2TimelikeLengthAlgebra  # rc=0
hpc_committed_kernel_c2twosideddevelopment_r1 : lake env leanchecker SingularityLab.Geometry.C2TwoSidedDevelopment  # rc=0
hpc_committed_kernel_c2twosidednearmaxchains_r1 : lake env leanchecker SingularityLab.Geometry.C2TwoSidedNearMaxChains  # rc=0
hpc_committed_legacy_regression_r1 : lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean  # rc=0
hpc_committed_root_r1 : lake build SingularityLab  # rc=0
hpc_committed_scan_r1 : python3 -I scripts/sg_abv_source_scan.py audit/C2HP1970CausalCoreCheck.lean audit/C2CompactLengthNearMaxCheck.lean audit/C2HorizonDisconnectionCheck.lean audit/C2StrongCausalityHPCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean  # rc=0
```

开发失败保留：FutureGeodesicChain r1仅Nonempty拆分、ChainNoLonger r1缺include及积分split名字、CornerTimelike r1仿射lambda表达式、ClosedTrappedHP r1显式S参数；各新tag修正通过，旧日志不改。回执聚合首次把8列STEP_MANIFEST误作9列，修正聚合读取后逐项核验24原始记录；没有修改原run。

语义复核 `logs/two_sided_development_reverse_semantic_review.md`，SHA `ca08e82d6d8d9297a3fd0dcd0d6a3db6854879c4004f68082216caa8b3a32813`：4个root独立模块经独立审查，其余13个draft作者与生产对照；root另精读数学。此为增量复核，不冒称最后全定理独立复核或V。

| 分类 | 本轮状态 |
|---|---|
| 已证明 | 同family双侧/实际maxDom发展/累计与mixed长度、corner/alignment、noCompactDisconnection、原p538未来+过去核心、原闭futuretrapped面有限端点 |
| 中间显式条件 | QL chain/family/U/orderedparams/percellbounds/maxGeo初值等只在中间消费者；最终noCompact/core/closed面已实际构造或由原假设推出 |
| 控制对象 | 旧Minkowski/独立witness仍独立，不替代真实奇性时空；不删除、不新增外部control作为HP前提 |
| 正向弱化B | BounceWindow.actual_goalWitness及spacetime_incomplete_endpoint复用94884642，冻结H/Old/New与全部测试族全称量词不变；一般证书已证，旧强both-negative证书不声称 |
| 未闭合 | 原all-ray再会聚光锥的几何→Jacobi/膨胀桥及trapped reduction；同一真实compact spacelike hypersurface分支；完整C2HP1970RicciStatement及时间方向审计 |
| 最终V | OPEN，未运行isolated clean build或fresh全闭包；仅当A、B全部完成才执行 |

## 下一条可执行数学义务

先验 `logs/C2SpacelikeEmbeddedLocalDraft.lean`、`logs/C2SpacelikeHyperplaneAlgebraDraft.lean`、`logs/C2FaithfulCompactHypersurfaceDraft.lean`（本检查点均未编译，不计已证）：任意d的actualsource/C²surfRead/spacelike正定足够localnormality与localachronality；Fin3正定切平面无非零null正交；actualEFutoutside生成线与该代数矛盾，从同嵌入carrier推出EFut⊂carrier→compactEFut→faithfulinner→core矛盾。不得用旧弱C2CompactSpacelikeHypersurfaceLocal替换实际嵌入输入；保留旧wrapper。

再完成原光锥所有相关生成线量词与Jacobi/膨胀的忠实桥、归一化方向紧性/共同聚焦界/compacthorismos，按其past时间方向接core；组装冻结原三支总目标。非紧Cauchy仅属于另有该假设的独立Penrose子定理。当前未得到完整原三支HP、SCC或WCCC；后两者仍需相应EFE解/MGHD/延拓正则性/渐近结构与genericdata定理链，不由本块局部或全局因果定理自动推出。
