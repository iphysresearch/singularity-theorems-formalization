# 全体过去类光射线与冻结 C² HP Ricci 三支目标（2026-11-24）

数学 `f43721c0502b5fb159c536c080b67e0518ab5247`，基 `11e3c019`/前数学 `68bc530a`，分支 `singularity-lab`。六模块586行均入生产根，13同提交检查通过。已证明冻结 `C2HP1970RicciStatement`（其光锥入口明确为实际全射线Jacobi/膨胀谓词）；这仍不代替原文字面光锥面积、vertex、首caustic的忠实桥。A 的该桥仍 OPEN，B 正向一般witness保持PROVED，最终V OPEN，总goal ACTIVE。

## 公开结果与全部假设

共同实际范畴仍是原 `LorentzSpacetimeC2 E X`，有限维实范数模型、Hausdorff/第二可数 charted space、smooth chart transition groupoid。实际C²metric/connection/curvature/maxGeo/maxDom/原有限PW曲线类关联保持。以下名称除特别说明外前缀 `SingularityLab.Geometry.LorentzSpacetimeC2.`。

| 模块 | 实际结果及显式中间假设 |
|---|---|
| C2PointNullDirections | `c2PointUnitNull S p` 为同物理p、preferred-chart norm=1、null、非正时间配对的实际向量集；由Fin0实际chartbundle投影证明compact，Lorentz代数将非正升级strictfuture；给定非零future null v实际正affine归一化；每个实际EFut{p} outsidepoint的原generator都被覆盖，实际dom/value不丢失 |
| C2FixedVertexFlow | `famC_fixedVertex` 为原相同初值；`continuousAt_pointMaxGeo ht` 仅在实际maxDom合法点由真实LocRep推出joint(k,t)continuity；紧K与Icc合法给compactimage，无全域continuity或flowprovider |
| C2ReconvergingRayExit | 同G/D metric-only maximal/nullframe/Jacobi/θ在orientationreverse下显式适配；complete与Ricci实际反演，chosenmaxGeo实际域相等/EqOn由唯一性证明；dim4+explicitcomplete+Ricci+实际pointsourceRec→逐ray SG31真实conjugate→原SG30实际Chronexit；消费原每个future-null v的pastmaxGeo，不用单ray代替forall |
| C2HorismosCompactExits | 透明条件中间定理：真正compactB、有限ι、compactdirectionsets、actualcontinuouscausalfamilies/causalmonotonicity/start∈B/eachactualChronexit/全部原EFutcoverage→compactEFut。finite邻域subcover给共同cutoff，不外加θ连续/统一负θ |
| C2PointConeCompact | 所有上行中间hyp由实际unitnulldirections/finitegenerator/flow/complete反设逐个推出；原frozen allpast-ray Rec+dim4+complete+Ricci→actualcompact EPast{p}；再加chrono给原非空闭achronal singleton pasttrapped；原hchr/Ricci/generic+Rec→¬complete/真实有限affine endpoint |
| C2HP1970RicciProof | 无外部core参数，逐支消费旧actualclosedtrappedsurface、actualallrayJacobi-pastcone、actualsamecarriercompactspacelikehypersurface，证明冻结三支目标 |

最终公开 `c2_hp1970_ricci : S.C2HP1970RicciStatement`，完整展开是：ConnectedSpace X、finrank E=4、C2IsChronological、C2RicciConvergence、C2CausalGeneric、C2HP1970Initial → ∃actualG/I，IsMaximalSpacetimeGeodesic G I，I上每点actual非零futurecausalcone，∃有限T，(IsLUB I T∧∀t∈I,t<T)或(IsGLB I T∧∀t∈I,T<t)。有限端上或下，不声称future-only/null-only。Connectedness未被此更强证明实际使用。无GH、非紧Cauchy、global-core、complete、uniformθ、额外控制hyp。

初始条件保持冻结三支原定义：Nonempty实际嵌入闭futuretrappedD，或存在p满足C2PastConeReconvergence，或Nonempty实际同carriercompactspacelikehypersurface。`C2PastConeReconvergence p` 的量词为每个实际非零future null v；测试 SAME S 的past-directed `maxGeo p (-v) 0`、真实maxDom，存在实际全域parallel nullframe与实际Jacobi J(0)=0/DJ(0)=screen、t₁>0合法、pointsource矩阵det≠0及θ(t₁)<0。没有改动此定义或加结论字段。用户要求的字面面积/几何到这一谓词的桥另列未闭，不能把证明冻结目标称为已验收全部原文几何。

各支另有公共 `C2PastConeReconvergence.hp_not_causallyComplete` 和 `.hp_finite_affine_endpoint`；只原Rec+dim4+chrono/Ricci/generic。旧两支端点/原p538未来+过去核心仍同提交导出。精确每个公共声明/源码SHA在 `logs/all_ray_typed_public_declarations_20261124.json`，实际消费者 `audit/C2HP1970RicciTypedCheck.lean` 打印冻结三定义、调用完整目标与实际BounceWindow一般GoalWitness。

## 时间方向、最大域与witness状态

orientationreverse只改原timeField，不反转本条G参数时θ号不变。`IsNullFrameAlong`是不同S参数的结构，必须显式重建9field；不得用无效Iff.rfl代替。chosenmaxGeo不是S/revS定义相等，由两边实际maxGeo_spec的初值唯一性给真实域相等和EqOn。complete反演时才反射参数与域，原future-null v被用于原past vector−v。C2RicciConvergence在−v的二次性明确消费。

每条真实射线各自有退出时间，未选择一个时间替代forall。该actualendpoint的Chron开放及legaldomain flowcontinuity给每方向邻域；compact单位方向有限cover给共同有限T，causalpushup覆盖所有更大合法t。所有EFutoutside点有实际finitePW生成线，norm归一化时参数乘norm并检查actualdom，所以compact开发包覆盖全部实际horismos。最后EFut=compactenvelope\openIFut，未假定JFut闭、GH或SC。

方向集compact与nonnullfuture均已证；没有额外Nonempty premise，也未在本块单列四维每点unit-direction集非空的独立定理。实际单点源{p}有witness p、closed(T2)、achronal由chrono；实际G/I有限端点由¬complete给出，不将空family当正向证书。B的完整timelike/null测试族各非空及同线负Ricci/补偿保持前已证。Minkowski/旧独立witness只作独立controls，未替代实际S。

## 同提交检查与公理

13checks rc0/完整性PASS：root9268jobs；scan568production/audit files/0findings；全库12319constants/9427public标准三公理；六新module非fresh kernels PASS。794项pre/post/current SHA与实际HEAD逐项一致，manifest SHA `487c35cba65e39c9655476c5f61e85ca5b9b9a63ad76ae90278dc336d68c12fd`；回执 `logs/all_ray_typed_hp_checkpoint/receipt.json`。前84新增A模块未改，累计90个入根。冻结P07PlusSpec SHA b26d46d1…，C2HPDefs/C2HP1970Statement自B未改。

所有命令均 root独占串行 `bash scripts/sg_scoped_verify.sh <unique-tag> ...`：

```text
hpt_committed_b_goal_regression_r1 : lake env lean -DautoImplicit=false audit/BounceWindowGoalCheck.lean  # rc=0
hpt_committed_consumer_audit_r1 : lake env lean -DautoImplicit=false audit/C2HP1970RicciTypedCheck.lean  # rc=0
hpt_committed_frozen_goal_audit_r1 : lake env lean -DautoImplicit=false audit/P07PlusGoalWitnessCheck.lean  # rc=0
hpt_committed_global_audit_r1 : lake env lean -DautoImplicit=false audit/SingularityLabAudit.lean  # rc=0
hpt_committed_kernel_c2fixedvertexflow_r1 : lake env leanchecker SingularityLab.Geometry.C2FixedVertexFlow  # rc=0
hpt_committed_kernel_c2horismoscompactexits_r1 : lake env leanchecker SingularityLab.Geometry.C2HorismosCompactExits  # rc=0
hpt_committed_kernel_c2hp1970ricciproof_r1 : lake env leanchecker SingularityLab.Geometry.C2HP1970RicciProof  # rc=0
hpt_committed_kernel_c2pointconecompact_r1 : lake env leanchecker SingularityLab.Geometry.C2PointConeCompact  # rc=0
hpt_committed_kernel_c2pointnulldirections_r1 : lake env leanchecker SingularityLab.Geometry.C2PointNullDirections  # rc=0
hpt_committed_kernel_c2reconvergingrayexit_r1 : lake env leanchecker SingularityLab.Geometry.C2ReconvergingRayExit  # rc=0
hpt_committed_legacy_regression_r1 : lake env lean -DautoImplicit=false audit/C2A3RepairCheck.lean  # rc=0
hpt_committed_root_r1 : lake build SingularityLab  # rc=0
hpt_committed_scan_r1 : python3 -I scripts/sg_abv_source_scan.py audit/C2HP1970RicciTypedCheck.lean audit/C2FaithfulCompactHypersurfaceCheck.lean audit/C2HP1970CausalCoreCheck.lean audit/C2A3RepairCheck.lean audit/P07PlusGoalWitnessCheck.lean audit/BounceWindowGoalCheck.lean  # rc=0
```

保留开发失败：PointNullDirections r1缺显式bilinear缩放/normalizedtime等式；RayExit r1 nullframe record不能rfl及revnorm显式转换；RicciProof r1仅Nonempty拆分；各修正后新tag通过，无修改旧日志。语义复核 `logs/all_ray_point_cone_semantic_review_20261124.md` SHA `7f9c4870c44e68b56851d244a1f802131ef5fc26735ad5e40b6c3860ea81a78a`：2root独立文件被审、4draft作者对照，root另完整精读；非finalV。

## 定理矩阵和下一义务

| 状态 | 内容 |
|---|---|
| PROVED | 原p538未来/过去核心、closed面/hypersurface有限端点、原frozen全rayJacobi光锥有限端点、frozen三支Ricci目标 |
| 中间条件已消解 | genericcompactexits的全部geometry/coverage/continuity，选maxGeo/complete仅反设，外部core不需要 |
| 独立结果 | 原Minkowski controls/独立witness保留，不能推出目标；B一般实际WindowGoalWitness已证，旧强证书不声称 |
| A OPEN | literal actual angular cone variation/Jacobi、Gram-area/logarea、vertex非退化/初始divergence、first-caustic/alreadyconjugate与原文reconvergence量词的忠实桥；原假设/时间方向最终独立复核 |
| V FINAL_OPEN | 未运行isolatedclean/fresh，只有完整faithfulA和B完成后执行 |

稳定未编译 `logs/C2PointConeVariationDraft.lean`、`logs/C2PointConeAreaDraft.lean` 只作下一块，不计已证；先检真实LocRep angular derivative是actualJacobi及初值，再检Gram=AᵀA、area=|detA|、derivlogarea=theta和vertex limits。首caustic/已共轭光线需独立证明到冻结Rec，不以更强前提替换用户原文。全部真实几何桥闭合后，才做全A/B原文量词/方向/曲线类别复核及最终同源码隔离clean/fresh验证。当前未声称SCC/WCCC；EFE/MGHD/延拓正则性/渐近/genericdata链保持开放。
