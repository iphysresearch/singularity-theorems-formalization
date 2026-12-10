# Stage20：同一全域时空中的完整null、平行标架、紧切片与chronology

2026-11-25 +08。**本有界阶段根构建、实际类型/公理消费者及源码扫描全部通过；最终独立复核另登记。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保留，不替新最终V。测试HEAD `7c799345e25f0558685de816a1662a4d9f5fbf55`；本地checkpoint及post回读另绑定。

新5模块461行44公开声明，无新private helper；累计81模块8679行988公开声明全部入根。真实完整类型、全部函数数据/假设与逐项公理见 `logs/tidal_stage20_public_declarations_20261125.json`，SHA `aa22b5c0a32ad5b39ac13c97fb317d10183ce3c9977474f0e9275fc4751cae34`。

| 新模块 | 行 / public | 实际源码SHA256 |
|---|---:|---|
| RadialWarpTubeSpacetime | 40 / 6 | `f5e167316b35fd26711ef35545195a72a1e784d0f5b70d1c64632e15c3a6d75e` |
| RadialWarpTubeNull | 113 / 14 | `66277c95d5cbd7f1626deed76707e3d357f24e8257bcbfdbcc77c62b9d287422` |
| RadialWarpTubeFrame | 140 / 9 | `dca1f4500008a5791b62bb0417002e423f77a91a7faaa263f2bb891076a27558` |
| RadialWarpTubeSlice | 99 / 11 | `b355f21d46a5d1e5fadcaaedae419b3e24afd4c7c120cfab67a65ee0c660d6a4` |
| RadialWarpTubeChronology | 69 / 4 | `6cedff30c935cc5cb4a1b271450382401d4365e94ff917298c40988a51c471ca` |

## 1. 实际同一全域carrier和时空

`Tube.carrierNonempty` 用实际P(0,0)∈domain构造 `OpenMetric.Carrier (Tube.metric ...)` 的Nonempty。`carrierPathConnected` 通过**实际Tube.metric.U=原domain的定义身份**复用原已证明punctured-domain的PathConnectedSpace，拓扑均为同一实际subtype拓扑；没有从局部angular载体或孤立witness转移连接性。

`Tube.spacetime` 真正对这个新metric/own carrier调用已验OpenMetric工厂。输入数据只有实际a:C∞、∀t a(t)>0、Q/L每个分量C∞；时间场T=X的实际连续与timelike由Stage19已经证明的同一metric结果供给。另用有精确M.U/g类型的 `metric_time_timelike` 保持工厂字典在implicit transparency层类型正确，没有新增结论假设。

公开新S同I geodesic字典；对实际非零、实际g_new-causal V证明S.IsFutureVec iff radialU>0。未来方向判据保留V非零/新causal输入，不把它扩大为任意V上的等价。实际atlas/metric/time来自同一对象，没有外供因果core、完整性或端点字段。

## 2. 同一新S中的实际完整null测试族

额外∀t,1≤a(t)时，已验真实积分时钟与其逆给原坐标函数γ=nullCircleCoords。每个实际γ(s)都以R>0成员证明提升到新metric的own carrier，定义 **`Tube.completeNull`**。实际新metric在每个γ(s)的零阶/一阶jet等于原径向度规，从而真实Γ相同；调用 `IsGeodesic.of_firstJet`，新域的所有像成员另行证明，得到同I实际affine方程。

真实整条γ已构造在新域内，才得到 **新S.IsMaximalSpacetimeGeodesic γ univ**。这只证明此指定曲线的实际最大域univ；没有给任意最大测地线D预置R，也没有从properI上的局部接触自动转移最大性。

实际vel=已计算canonical nullCircleVelocity，范数0、速度非零、时间场配对负逐项证明，组成新S的实际CCone和冻结 **`P07PlusSpec.IsCompleteNullLine S γ`**，因此证明此同一新S完整null测试族非空。实际ricA及同一S.toC2.ricA为

**`RicA(s)=2C(τ(s))+traceQ(τ(s))/a(τ(s))²`**。

没有从旧bare S或Stage18局部S的nonempty witness直接冒充新S成员。这里未证明新S完整timelike族非空、全部最大因果线generic或全部complete线满足新N。

## 3. 实际fullparallel、潮汐矩阵与新S矩阵消费者

`Tube.completeNull_gA/covDA` 对同一实际坐标γ与每个实际沿线场函数V/W证明新旧配对/协变导数相等。仅用实际0/1metricjet识别Γ；不对点上Γ等式求导。whole rep=id字典与精确actual covDA保证ParallelAt iff，因而将原显式l/e的真实fullparallel性搬到同一新S/γ。新九字段IsNullFrameAlong包含实际geodesic、两个parallel部分与全部真实Gram关系。

实际二阶metricjet/真实cutoff-one邻域给新S.tidalA，矩阵是

**`K(s)=C(τ(s))Id+[Q(τ(s))+Q(τ(s))ᵀ]/[2a(τ(s))²]`**。

真正调用actual tidalA_trace_null得到trace(actualK)=actualRicA；同一S.toC2的实际fullframe/tidal字典也给出。

**`Tube.completeNull_conjugate_of_prescribed_matrix_neg`** 用上述实际K的整函数相等式重写控制条件，调用一般 `c2_null_pair_of_prescribedTidalSixMatrix_neg`。额外全部假设是u<v、预先选定δ/ω、0<δ<1/2、该实际K形成的预定6×6矩阵存在负方向；输出同一**Tube新S.toC2/γ/univ**上u到某t∈Ioc u v的实际IsConjugateAlong。现在这一物理消费者确实作用于Stage19构造的全域metric，不借Stage18局部S。

**hneg仍为透明有限矩阵控制条件**；本阶段没有为最终固定Q/L证明负方向，也未输入Jacobi解/焦点/共轭点结论。仅有本conditional消费者不完成G2。

## 4. 同一新carrier上的真实完整紧切片

`Tube.unitSlice` 精确定义为新OpenMetric.Carrier内radiusSquare(val x)=1的集合。证明其实际val-image等于原坐标unitSliceCoords，通过新val的实际IsOpenEmbedding和已验coords compact证明新切片compact/closed；实际ev0构造nonempty。对每个u²+v²=1，明确构造同一carrier中的 **![0,0,u,v]** 成员，保留整条原angular图补集W=0圆；每个slice点实际cosmicTime=0。

对任意实际z∈domain，a>0且V≠0、radialU(V)=0，W内用实际DoubleNullUpdate.positiveRemainder_pos与真实self_eq_positiveRemainder、timeCoordinate=radialU=0消掉交叉项，证明真实g_new(V,V)>0；W外使用真实field=g0和已验g0正性。这个plane正性只需a正与真实domain/nonzero/orthogonality，P正性不是输入。

进一步给切片上真实metric和新S.met/preferred chart版本的radial/edot正交平面消费者。

**仍未构造 `C2EmbeddedCarrierChart` 的实际三维参数图、局部精确image、IsEmbedding，或证明其实际fderiv像等于该平面。** 因此不能把当前compact+plane正性称为已建立 `C2EmbeddedCompactSpacelikeHypersurface` 或HP几何入口。下一最小义务为每个x∈unitSlice，构造真实σ:ℝ³→同一carrier、u₀、σ(u₀)=x、C²SpacelikeHypersurfaceAt和精确同carrier embedded chart。

## 5. 从实际时钟证明新S chronology

`TubeChronology` 对项目冻结的实际 **IsPiece CCone**：从其真实c1条件及新包含图得到实际坐标导数，以同一新S.CCone的非零/范数/future数据调用已证future iff radialU>0，再用实际cosmicTime的真实Frechet导数给沿曲线时钟导数严格正。于是时钟在每个实际piece端点严格递增。

对有限PW causal曲线的两个实际constructor（piece/trans）穷尽归纳，得到每条该类未来causal曲线的时钟端点严格序。Chron用实际timelike→causal转换，最后实际lt_irrefl推出 **`Tube.spacetime_isChronological`**。不是只测几条geodesic，也没有把旧S的chronology定理按载体身份直接搬来；新cone输入在每段都实际使用。所覆盖曲线类别准确为项目定义的该有限piecewise类，不额外声称所有未定义低正则连续曲线。

本节只完成参数化新S的一项实际H条件；全部最大因果generic、实际紧嵌入入口和新曲率N仍需各自证明。

## 6. 命令、真实回执和生产消费者

root经唯一互斥 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行运行。最终三run FINISHED、八字段STEP_MANIFEST真实rc0、外部integrity PASS，925项pre/post/current实际字节一致，统一manifest SHA **`82ff56f6c2e61c4d15a77c8e968c38ab08bbf2af41b8339d282a1f9e64038540`**。

| 最终run | 命令 | 真实结果 |
|---|---|---|
| tidal_stage20_root_r1 | lake build SingularityLab | rc0，9376jobs，integrity PASS |
| tidal_stage20_consumer_r1 | lake env lean -DautoImplicit=false audit/TubeSpacetimeCheck.lean | rc0，988实际types/axioms、89 examples，integrity PASS |
| tidal_stage20_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/TubeSpacetimeCheck.lean | rc0，671 files，0 findings，integrity PASS |

仅import SingularityLab的audit保留73旧examples，新增16个实际消费：samecarrier pathConnected、新S chronology/ALL该finitecausal类clock、实际max/completeNull/nonempty/非零/Ric、fullframe/C²/tidal/trace、**新Tube实际负矩阵⇒实际共轭点**、compact与nonempty同slice、整W0圆、actualS plane正性。全部988公开声明实际公理并集恰为 `{propext,Classical.choice,Quot.sound}`；5新模块真正入根。

增量PASS：tidal_tube_spacetime_r1(8885jobs，早期factory版本)、tidal_tube_null_r1(8887)、tidal_tube_frame_slice_r1(8964，实际rebuild修复后factory/null+两目标Frame/Slice)、tidal_tube_chronology_r1(8886)。失败历史 **tidal_tube_frame_r1** 保留：factory lambda的domain/M.U implicit透明度及geodesic调用把hQ误放hlower位置引发200k；用精确typed metric_time_timelike和正确参数顺序修复，**没有提高heartbeats**。最终root/types/scan覆盖同一修复后源码。历史factory/slice txt继续标NOT COMPILED，不以新回执回写。

这些是scope回执，不是新goal的隔离干净/fresh全依赖最终V。原ABV最终回执不被借用。

## 7. 开放链

实际compact slice的嵌入三图/切映射首先推进；固定最终Q/L及control函数正则、allaxis allcausal Ric<0、Good开性/同component/gates、ALL doublecomplete TL/null曲率N、实际双族非空、同指定null负L1+实际负矩阵/¬NewFixed和最终固定G2 witness仍OPEN。现有新S是明确构造的参数化metric family，不能说固定最终profile已完成。

G1 quotient/任意parallelframe/affine±、G3 N冻结/旧条件蕴含/TL及三原量词分支到primaryCore/实际有限端点、新最终isolated/fullfresh V保持OPEN；Borde原文全文UNKNOWN/PRIMARY_ACCESS_OPEN不变。goal只有G1∧G2∧G3∧V全闭合才完成，当前ACTIVE。

最终独立复核 **SUPPORTED**：`logs/tidal_g2_stage20_independent_review_20261125.md` SHA `983f9296d7c8dcc298ad778e2696b8e57bf93861ea486d88376c8072957cf7e3`，snapshot `c2a7cc8514bf1e0592738346e3eb3214fbb4af0f2e50ad889bdea449ffc99d33`，readback `9aa107d8f0afd22645ed059826836f2a30695f967c345e67921edf4658dc8f47`。独立封存覆盖925项/988实际type及公理/89消费者/最终3run，不等待root报告；本报告SHA由阶段receipt另绑定，独立历史不回写。
