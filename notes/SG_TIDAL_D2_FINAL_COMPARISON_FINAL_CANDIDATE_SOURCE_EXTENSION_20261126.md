# FINAL_CANDIDATE source map 扩展建议：E51 HE 层

2026-11-26。**作者只读source及既有真实回执的增量映射；不运行新audit，不是finalV。**
对应主稿 `SG_TIDAL_D2_FINAL_COMPARISON_FINAL_CANDIDATE_20261126.md`。
不覆盖旧244行稿、旧55声明source-map或旧seal。Stage51真实有界kernel/type/value/axiom/lexical回执现已只读核对并追加，
不从生产文件存在、build消息或audit源码反推通过。独立最终矩阵/最终合并及新finalV仍root-owned。

## 旧 E0/E46/E48/E49/E50 精确复用

旧映射 `notes/SG_TIDAL_D2_FINAL_COMPARISON_SOURCE_MAP_20261126.json`，SHA
`aca90b664a1da66e3ac2bacc1f3752d4e7ea4278d384670ab823e61eac644694`，含55条既有实际
printed types/source/axioms及对应inventory哈希，保持原文。旧主稿SHA
`86e1ac672db9e852ea3a62cea4ea8c6dabe9cd1b7a594d3e764c98f533650410`、旧seal
`b803db9a57621119f4da64a43ca3c3a67d8676b5d58ff3418ecfd6f77ab7cc9c` 不回写。
root可在新最终库存追加E51并逐项比较旧sourcebytes，不将已变root入口SHA伪称历史相同。

## E51 实际生产文件只读字节

| Module（前缀 `SingularityLab.Geometry.`） | actual source | 当前只读 SHA256 |
|---|---|---|
| `RadialWarpHEEnvelopeLength` | `SingularityLab/Geometry/RadialWarpHEEnvelopeLength.lean` | `afb7dd20f889972204807066fef39c46e353992f68bceb5749094c6e78468a45` |
| `RadialWarpHEContinuousSRay` | `SingularityLab/Geometry/RadialWarpHEContinuousSRay.lean` | `a1b9b24d6906a89a85b94ab5c220f77feb5e85e5c67a1fc49dea00a2dd8c2ad9` |
| `HEWithinC1Approximants` | `SingularityLab/Geometry/HEWithinC1Approximants.lean` | `609e21a1b3469d8cf6fbe6ce4364263a90bac38f9d6d638a60f5dc68800779a9` |
| `HEWithinC1SRay` | `SingularityLab/Geometry/HEWithinC1SRay.lean` | `d15237735c2a8ee3443e7110c930151b7f4468049d6abbb7428556a896c1b342` |
| `HEActualNormalComparison` | `SingularityLab/Geometry/HEActualNormalComparison.lean` | `d5f9ff4ab7eaca8feae7b8611446bf950af2a3c8f03e15cd7e317dd93444a77b` |

这些是本作者读回的sourcebytes；E51实际接受源码点、root/audit最终bytes由root绑定。
前两module采用旧 `IsPiece` approximants；within两module提供严格更大且不依赖域外storage
的closed-within-C¹类；最后joint在同G/D上同时保留两种envelope的各自结论。

## 应追加的核心公开声明/量词

以下 `HE` 全名为
`SingularityLab.Geometry.RadialWarp.ControlledTube.Gate`；`LN` 为
`SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal`。
source行是本次生产文件的行号；实际kernel printed type、axiom和declaringmodule现从Stage51实际库存59项追加至
`SG_TIDAL_D2_FINAL_COMPARISON_FINAL_CANDIDATE_SOURCE_MAP_20261126.json`；本表source说明仍不是打印type的替代。

| 公共名 | actual source:line | actual source中关键类型与用途 |
|---|---|---|
| `HE.HEOpenImageNeighborhood` | RadialWarpHEEnvelopeLength:30 | actual ambient open region包含整个image；不是variable endpoint neighborhood |
| `HE.HEActualTimelikeLengthSet` | RadialWarpHEEnvelopeLength:44 | 旧actualIsPieceTCone、fixedendpoints、wholeimageU及actualproperTimeofReal |
| `HE.HEWithinC1TimelikePiece` | HEWithinC1Approximants:22 | a<b；rawContDiffOnℝ1于Icc；TCone仅Ioo；没有端点外C¹/域外storage吻合前提 |
| `HE.HEWithinC1TimelikePiece.rawAC` | HEWithinC1Approximants:35 | 前者→actualrawAC(a,b)，直接消费MathlibclosedC1On→AC |
| `HE.HEWithinC1TimelikePiece.ae_causalOrZero` | HEWithinC1Approximants:52 | volume-a.e. t∈Icc⇒actualvel=0或actualCCone，只discard端点singletons |
| `HE.HEWithinC1TimelikePiece.properTime_le_clock` | HEWithinC1Approximants:64 | actualproperTime≤sameGateclockdifference，直接消费既验ACmetricbound |
| `HE.heTimelikePiece_to_withinC1` | HEWithinC1Approximants:73 | 旧IsPiece是provedsubclass，非反向等价 |
| `HE.HEWithinC1TimelikePiece.congr` | HEWithinC1Approximants:84 | closedEqOn保证新class不依赖域外任意storage |
| `HE.heWithinC1_properTime_storage_invariant` | HEWithinC1Approximants:97 | 同closeddata的实际properTime相等 |
| `HE.HEWithinC1ImageEnvelopeLength` / `HEWithinC1EnvelopeLength` | HEWithinC1Approximants:110/115 | 同fixedendpoints、ambient-openwholeimage inf/sup ENNReal，insert0处理emptybranch |
| `HE.heWithinC1EnvelopeLength_le_clock` | HEWithinC1Approximants:144 | **任意**目标函数c和a,b的envelope上界；不对c求导 |
| `HE.heImageEnvelopeLength_le_withinC1` | HEWithinC1Approximants:152 | 每个相同U下oldapprox⊆withinapprox⇒oldenvelope≤within；无任意trace恒等结论 |
| `HE.positiveNormalHalf_heWithinC1EnvelopeLength` | HEWithinC1Approximants:195 | actualsmoothnormal每个s≥0的新envelope=ofReals |
| `HE.HEWithinC1ContinuousConnectionLengths` | HEWithinC1SRay:19 | allcontinuousmaps的**length比较superclass**，不是把所有maps宣告causal |
| `HE.positiveNormalHalf_heWithinC1Continuous_S_distance` | HEWithinC1SRay:84 | 对每个ε>0、s≥0，同wholeS³起点至normal(s)的ambient新distance=ofReals |
| `HE.positiveNormalHalf_old_and_withinC1_envelopes` | HEWithinC1SRay:101 | 仅在actualnormal每段上，两envelope各自=s；不合并任意trace定义 |
| `HE.positiveNormalHalf_same_extension_heWithinC1_SRay` | HEWithinC1SRay:111 | 输入hmax/J⊆D/EqOn，返回同actualmaxG/D、nofutureEnd、futuremembership、actualproperTime/newenvelope/distance=s及所有continuouscompetitor界 |
| `LN.same_actual_maximal_normal_all_comparisons_he_envelope` | HEActualNormalComparison:32 | 原GS/FG/FK31/FK44同G/D数据加oldHEenvelope全continuous上界及distance，不重选curve |
| `LN.same_actual_maximal_normal_all_comparisons_he_withinC1` | HEActualNormalComparison:79 | 前者加withinC1相同量词，保留同G/D和全部oldfailure；有真实legalpast段，不设D=ℝ |

## 已只读核对的 Stage51 有界接受与剩余字段

库存 `logs/tidal_he_envelope_stage51_actual_inventory_20261126.json` SHA
`4a7030dd7e9f553e7580ec436d8f1b0b4bb00303fd3e0015788b3b4e0e850ea9`。
5源846行，59actual declarations/std3，10root-onlyactualterm消费者，12TYPE+VALUEtargets、
17directVALUEedges、823production/auditfiles词法0。对应四whole-commandrun：

| Run | 真实退出/外部integrity |
|---|---|
| `tidal_he_root_r2` | commandexit0、scopedcommandfail0、externalpass=true/failures[] |
| `tidal_he_consumer_r1` | 同上；actual59printedtype/std3/10terms在接受库存中 |
| `tidal_he_dependencies_r1` | 同上；日志尾明确12targets/17actualVALUEedges |
| `tidal_he_scan_r1` | 同上；真实日志823files/0findings |

库存及其声明/source/audit哈希、四run的FINAL/EXIT/integrity/pre-post字节见新的source map。
作者仅readexistinglog/sha，没有运行compiler/scanner/validator。root最终接受本新矩阵与
独立d3reviewhash尚待；same-finalcommitisolatedcold/fullrootfresh及最终V仍root-owned。

建议保留的证明依赖核对重点（先核actualVALUE，不能仅名字在type里出现）：
joint_within→joint_he_envelope及same_extension_within；joint_he_envelope→原全部比较和
same_extension_heContinuous；withinapproximantclock→actualgateACclock；rawAC→Mathlib
closedC1OnAC；normalEnvelope的upper来自actualapproximantclock、lower来自actualnormal
self-approximant；sameextension保留原G/D；最终FG失败字段沿原sameGactualRic/actualmean。
若其中某边是跨辅助声明的传递依赖而非直接VALUE，按实际环境输出如实分类，不能伪填direct。

## 原页/独立审查与声明边界

HEp11存在open-neighborhoodextension约定。原HEC¹approximant限制到closed段给within-C¹，
任意totalstorage只须closed段吻合；原sourceproperTime等于actualintegral由interiorgerms和
measure-zeroendpoints给出。原continuouscausaltrace只是allcontinuouslengthsuperclass
的子类；actualsmoothnormal保留原C¹成员资格取下界，夹逼literalraylength资格。
不需要一般C⁰→Lip，也不声称任意traceold/source/within三种envelope恒等。

原页/primaryprovenance与普通数学独立审查见
`notes/SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md`、
`notes/SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md`。
后者review两个within模块，不自动覆盖后来joint或本最终矩阵。
I³acausality不由compactspacelike自动推；备注所有版本的完整适用条件未一概判定。
此追加不会改冻结23ID、原域、方向、等号、物理输入或结论，也不增加strictgeneralization/
SCC/WCCC主张。最终真实receipt和goal状态由root控制。
