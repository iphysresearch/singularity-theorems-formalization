# Stage32：实际最大仿射域与同受限时空的完整类光解析证书

2026-11-25 +08，测试HEAD `84439f1e83d56a72f991964ddbddae15299a3c94`。**有界数学模块、生产根、实际类型/公理与扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE；原A∧B∧V验收保持。**

四新模块380行40public，累计133模块13041行1450public。四源已实际入根，只import SingularityLab的193examples消费者通过，完整实际类型/全部假设/逐声明公理见最终回执。私有parent非空proof不计公开声明，其依赖仍在public axiom审计中。名字提取显式保留comp_affine'的apostrophe。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| C2AffineMaximalDomain | 53/1 | `7a676d193b8f85e914d1dd0fd8d1754ec060bc8bbf7b5f4edefdedd7e0d4a87a` |
| RadialWarpRestrictedNullLine | 100/18 | `cb6e8fba63814bfc0497e49ece3ceb99cbf2fa4591a05caaa0b0b6664bc790db` |
| TidalHarmonicReflection | 41/6 | `dcb1c2f010051454e462436fed3d5915e5a21863212a888e58fe0af0849a5465` |
| RadialWarpRestrictedNullFrame | 186/15 | `c2a3c3129ef218431f0d461fa4198a253beeac7865088604c0bfe729d7c4d55c` |

## G1独立块：保留真实最大域的非零仿射迁移

actual `IsMaximalSpacetimeGeodesic.comp_affine'` 对任意α≠0、β，将实际G/D移到Ghat(s)=G(αs+β)、Dhat=φ⁻¹D。geodesic由既有actual C² comp_affine'得出。对于任意新H/J延拓，使用真实inverse affine ψ(t)=α⁻¹t−α⁻¹β拉回；证明D⊆ψ⁻¹J及原G/拉回H在D上实际相等，消费原hMax，最后将J点推回Dhat。没有输入completeness、D=R、最大延拓结论或端点。

该最大性定理允许负α，**不声称仍为原时间定向下的future**。完整fullparallel fields/frame、actualK、实际有限积分和负α时间反射的组合仍是后续义务；未来方向须按α符号与revC2适配。

## G1纯预定三函数反射

固定Hω=diag(1, [[cosω,sinω],[sinω,−cosω]])，逐项证明tidalHarmonic三个函数在1−u反射下的真实向量恒等式，以及Hω转置不变与双侧正交。指定tidalEndpointCutoff δ由原乘积定义直接证明χ(1−u)=χ(u)。不要求求得Jacobi解/焦点，也不假定任意χ对称；一般χ需显式χhat(u)=χ(1−u)。本模块只有纯basis事实，不冒充实际affine域/窗口/index缩放或六矩阵反射全链。

## G2独立块：实际新carrier的完整null测试与同线负Ricci

任意实际Vopen⊆Good及whole-image `hmem:∀s, nullCircleCoords(s)∈V`。新restrictedNullLine是真正ALLs落newCarrier的函数，geodesic由真实OpenMetric coordinate dictionary、实际restrictDomain geodesic equivalence及hmem证明，future/cone/null及固定仿射尺度数据来自同实际g/timefield/coordinate velocity。univ只为**该条具体构造曲线**证明，实际最大性随univ得到；没有强加给任意maximal G/D。

restrictedCarrier_nonempty_of_null_image在任何Nonempty instance之前，以真实raw(0)/hImage(0)构造newCarrier非空，不循环假设非空。有atlas的factory仍显式[Nonempty actualCarrier]；消费端可用该lemma安装，具体Good的hmem由nullCircleCoords_mem_good实际闭合。

真实newS.ricA(newLine)整函数与parent实际ricA相等，传递同线实际L1、处处严格负Ricci、负总积分。冻结NewFixed量词在这条真实completeNull上消费，twoSidedHalfPlateauAverage_iff在起点0的过去/未来两半与负总和矛盾，证明同newS的¬NewFixed。再用已验**同S** OldFixed⇒NewFixed证明¬OldFixed。没有假设所有线L1，也不声称平均条件在此线成立。

具体negativeRegionNullLine及negativeRegionSpacetime的这些结果无外hmem/V控制。模型空间虽名Minkowski.E4，实际metric是已计算非零负Ricci的ControlledTube度规，未将Minkowski平直控制模型当作新时空。

## 在同newS重新构造fullframe与实际负M→实际共轭

新carrier与parent是两个不同类型。分别用真实OpenMetric covDA/parallelAt coordinate字典及实际restriction Γ不变，证明new/old的vel、任意gA/covDA/riemA一致；whole-function rep_chart_id在公开字典中先于微分。一个私有**局部**parent Nonempty proof来自真实nullLine(0)，不引入外部实例控制或全局TC选择变化。

将parent实际parallel_l/e逐项经新字典转移，同时使用新曲线geodesic及真实newgA/vel，真正构造new Smooth fullnullframe，再由已验Smooth/C²同S字典给new C² frame。没有直接把旧carrier frame当新frame字段，也没有把旧Jacobi结论移植。

actualnew tidalA经pointwise gA/riemA与明确Smooth/C²桥证明等于parent actualtidalA；有限sixM仍原积分。由此前实际target矩阵等式与显式rotatingSixCoefficients负性，证明**newS/newLine**真实负sixM。使用该newframe和一般actual C²六矩阵判据重新得同new曲线在固定(9,L+11]的实际conjugate pair。

Good特例公开new C² frame、真实负sixM与actualconj。negativeRegion_nullLine_certificate将**同一指定newLine**的completeNull/L1/负总Ric/实际共轭四事实合取，全部由定理给出，无negative/frame/Jacobi/core provider。

## 控制状态与准确边界

| 项 | 状态 |
|---|---|
| 一般actual G/D、非零α/任意β | 明确数据，真实最大性已证；无complete/端点hyp |
| 任意V的open/subsetGood/whole null-image | 明确集合/函数包含控制；新carrier非空从真实image0证明 |
| 具体Good的这些控制 | 由实际isOpen_good/good及nullCircleCoords_mem_good闭合 |
| newS complete null/future/nonzero/affine全线 | 已实际证明，不是独立不同S的witness |
| newS同线L1/负Ric/负M/actualconj | 已证明，真实newframe/新一般判据消费者 |
| newS ¬OldFixed/¬NewFixed | 已证明；并非旧P07PlusGoalWitness（后者的NewFixed正向BounceWindow验收仍保持） |
| newS whole紧S3/chrono/ALLmax G/D HPgeneric | stage29/27同negativeRegionSpacetime已验，可同S消费 |
| 该Good carrier连通/实际completeTL族/最终gates/component/ALL N | 本阶段未证明；最终G2 OPEN |
| 未取到有限仿射端点/G3新N总定理 | 未由本阶段推出，仍OPEN |

## 实际命令与失败历史

tidal_affine_restricted_null_reflection_r2：lake build 三初始模块，真实rc0/integrityPASS，9205jobs/987项。affine最大域稿直接Built；r1只因null模块缺open MatrixODE，以及3×3反射orthogonality的norm_num未化简Fin3最后vecCons项。显式simp/cons_val_two与namespace修复后通过；不改数学hyp。

tidal_restricted_null_old_failure_r1：lake build RestrictedNullLine，真实rc0/integrityPASS，9206jobs/987项，新增同S ¬OldFixed。

tidal_restricted_null_frame_r4：lake build RestrictedNullFrame，真实rc0/integrityPASS，9207jobs/988项。r1父carrier standalone vel缺非空TC、dependent factory大范围rw/直接rfl递归深；使用真实parent point的私有local instance、分别public coordinate字典+Γ等式、小步Smooth/C²桥。r2剩parent reader/bridge匹配；r3 dependent rep rewrite仍失败，改new/old各自parallelAt字典再trans，r4全部通过。没有提高recDepth/heartbeat。

tidal_restricted_null_certificates_r1：同目标，真实rc0/integrityPASS，9207jobs/988项；补whole-image→非空桥、Good显式M负性/同线四事实证书，私有parent proof用theorem及local attribute。所有失败run原样保留。

## 剩余证明链

G1 actual affine covDA/parallel/frame/K/ricA及有限积分正负尺度、一般χ反射、六矩阵F=H⊗O和|α|因子、实际时间定向/最大域一致性；70行affine covDA稿285f3a6a仍NOTCOMPILED。bundle topology/更完整connection结构仍未宣称。

G2实际Good/gates/component连通、wholeΣ0/参考null/高速completeTL同分量、所有complete causal的cosmic clock覆盖/两门强迫初值紧性/实际geodesic+parallel ODE有限窗口连续性→全部N；同actual canonical线的全球K=P−r_eff Id/固定方向Q≥0仅计划0386057d，尚未证明。

G3 N冻结、旧条件确实蕴含逐线/各几何入口预算、actual TL矩阵criterion、原三支与时间对偶/有限未取到最大仿射端点；一手文献比较（Borde原文仍UNKNOWN）与新最终isolated clean/fullfresh V OPEN。原ABV验收不借作本新goal的V。

## 最终实际阶段回执

三run全部FINISHED、八字段真实rc0、外部integrityPASS；989项source pre/post/current逐字节一致，统一manifest SHA `326187e49114287527ad411b1deb694b229db9608187cafbe5d795e5fc4ef86e`。

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage32_root_r1 | lake build SingularityLab | rc0，9428jobs |
| tidal_stage32_consumer_r1 | lake env lean -DautoImplicit=false audit/AffineRestrictedNullCheck.lean | rc0，1450实际公开类型/逐项允许公理，193examples |
| tidal_stage32_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/AffineRestrictedNullCheck.lean | rc0，723生产/audit文件，0findings |

完整实际类型/全部假设与逐声明公理 `logs/tidal_stage32_public_declarations_20261125.json` SHA `9a5dd744f3332d92c61fc0bccbc46336dbca95307177ad839175c73035975ea9`。1450项全部只用propext/Classical.choice/Quot.sound或子集。新增9examples包括actualmaxG/D任意非零α/β、预定harmonic/指定cutoff、同Good新S同指定完整null四事实证书/Old与NewFixed失败、whole-image实际非空安装、新实际M负性，及**同newS任意another合法frame**经stage30迁移再一般actualconj消费者。这是本有界阶段V；未冒充新最终isolated clean/fullfresh V。

## 独立最终有界复核

SUPPORTED_BOUNDED_STAGE32_ACTUAL_AFFINE_MAXIMAL_DOMAIN_AND_SAME_RESTRICTED_NULL_CERTIFICATES，无阻断。review `logs/tidal_g1g2_stage32_independent_review_20261125.md` SHA `e74ae0a98849a83f606ad3c87eec3c4db811c7b5baad9f11d2a9d53789d53de3`；snapshot SHA `d5eba7bfcf891d2dcbc34f9abc373c2e0c0210f9e45aa29d4b78df6dae67c790`；readback SHA `341f8c0da07f24d902851d32a5c85829d8fc5a69dfe898204b20bcc5c4a464ff`。snapshot绑定本节追加前reportcecf17fae5d2ce06934a8e4f55ef1c132892d17b176b4b52e9ff56660f1b1006及pre-reviewbcaf3707，989项/1450实际类型公理/193examples全部实配。future affineCovDA/globalfixedQ计划和旧txt仍NOTCOMPILED/NOTPROVED排除。
