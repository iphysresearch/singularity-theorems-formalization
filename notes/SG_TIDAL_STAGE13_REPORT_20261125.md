# G2 第十三阶段：同完整类光线的 Ricci 与背景 L¹ 失败谓词

2026-11-25 +08。**新goal ACTIVE；G1 PARTIAL；G2/G3/最终V OPEN。** 验证基线singularity-lab@ad061f442f7b92ace757c6015035c2548c49360e。两个新生产模块132行15公开声明；累计46模块5062行598声明全入根。全部真实类型/参数/公理见 `logs/tidal_stage13_public_declarations_20261125.json`，SHA256 **f4bc243f2afccf75f4073967ea7f68884ea0c68be8d1f0a05a7a6233aecda8f8**。

## 实际结论和全部假设

`RadialWarpNullRicci`消费同一已构造actual度规的 `ricci_eq`、同一实际完整null affine曲线 `completeNullCircle` 的preferred velocity，以及已证实际u/q和cosmicTime字典。一般输入仍仅为a:ℝ→ℝ真实C∞及∀t,1≤a(t)。τ是实际积分时钟的全局逆，α=τ′=1/(sqrt2 a(τ))、β=α/a(τ)，A=a(τ)、P=a′(τ)、B=a″(τ)。公开

`completeNullCircle_ricA : actualRicγ=(AB+2(1+P²))β²−3(B/A)α²`。

`nullTimeSpeed_sq`核对actualα²=(2A²)⁻¹（包括sqrt2仿射尺度），公开 **completeNullCircle_ricA_scalar** 给同一真实仿射s下

**`actualRicγ(s)=(1+P²−AB)/A⁴`**。

它不是对cosmicTime重新参数化后的Ricci，也未独立输入一个scalar曲率函数。实际Ricci来自同一metric的Γ/Riem/trace；最大域univ是阶段12该显式曲线的已证结论，没有对任意最大域D附加完备性假设。

实际τ′=α>0给 `nullTime_strictMono`；真实homeomorphism的inverse恒等式τ(clock(1))=1给 `nullTime_ge_one_on_tail`：s≥clock(1)⇒τ(s)≥1。没有假设一个不明的asymptotic inverse。

`RadialWarpNullRicciTail`命名同一实际collarNullCurve、actual `collarNullRicci(s)=collarSpacetime.ricA collarNullCurve s`，并给两个实际实参数clock(0)、clock(1)。这些是透明实际对象，不是外部witness字段。

对每个t>1/2，真实开邻域u>1/2上原collarWarp_flat给a(u)=1。`collarWarp_eventually_one`提供真正的函数germ，`collarWarp_tail_jets`用germ.deriv_eq及germ.deriv.deriv_eq证明a(t)=1、a′(t)=a″(t)=0。未从单点值推导导数。

取实际阈值S=clock(1)。每个s≥S的实际τ(s)≥1>1/2，代入上述actualRicci标量式，公开 **collarNullRicci_tail**：

**`∀s≥S, collarSpacetime.ricA collarNullCurve s=1`**。

因此公开 **collarNullRicci_not_integrable** 证明精确失败谓词

**`¬MeasureTheory.Integrable (collarSpacetime.ricA collarNullCurve) volume`**。

证明将假设的全线L¹限制到真实Ici S，以逐点尾部等式替换成常数1；实际volume(Ici S)=∞与integrableOn_const_iff矛盾。没有把非可积的实值Bochner总化积分声称为+∞或严格正值。

同一真实inverse恒等式τ(clock(0))=0和阶段11真实collar二阶jet给公开 **collarNullRicci_zero_parameter**：actualRicγ(clock(0))=−3。`collarSpacetime_negativeRicciOnCompleteNull`真实消费阶段12同一actual complete-null test，得到冻结P07PlusSpec.P07PlusNegativeRicciOnTestLine。负点、完整性、尾部与非L¹均在同一S/同一曲线上，未跨控制模型拼接。

## 精确判退边界

**bare背景g0与本阶段选定的这条actual完整null，不能组成所要求的“同一完整null上L¹且负总Ricci”实例**：反证的是这个具体(S,G)的L¹输入；没有证明g0不存在另一条满足目标的null。它同时展示局部负Ricci不保证负全线积分。此失败谓词没有声称所有null线都不可积，也不自动推出¬NewFixed、¬H、¬N或任何全局不完备结论。

本判退不能转移给计划中的Q/L扰动、Good/gated最终时空。后者仍是独立待构造的同一完整几何对象；需要实际曲率/连接接触、非空/所有完整线N、全部最大因果genericity和几何入口的逐项证明。既有nongeneric平面波也不能充G2。

## 生产入口、真实命令和消费者

两模块全import SingularityLab；最终三个互斥run：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage13_root_r1 | lake build SingularityLab | 9341jobs，rc0 |
| tidal_stage13_consumer_r1 | lake env lean -DautoImplicit=false audit/RadialWarpNullRicciCheck.lean | 598实际types/axioms、10消费者，rc0 |
| tidal_stage13_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpNullRicciCheck.lean | 636files、0findings，rc0 |

FINISHED、真实rc、八字段STEP_MANIFEST/pre-post和完整性在阶段receipt绑定，统一源码SHA从真实文件计算。598声明的实际axioms均为标准 `{propext,Classical.choice,Quot.sound}` 子集。root-only消费者实际调用同null实际Ricci标量式、τ严格单调、真实尾部阈值、actual tail jets、actual Ricci=1、raw actual RicA的¬Integrable、actual负值−3、冻结complete-test负点见证、同线两个实参数不同符号和same S.toC2的同一非L¹结论。

增量Ricci r3通过首版公式；补实际标量式后tail_r2同时构建Ricci和Tail通过（8843jobs）。所有旧失败原样保留：Ricci r1/r2为actual CircleCoords与CirclePoint的展开顺序；tail_r1为inv_pow方向，修正后真实通过。旧未编译草稿不回写，r3不替标量扩展后的新回执；style/unused warnings保留。没有本阶段最终isolated/fresh声称。

## 剩余链

下一步在同一actual null线上构造真实parallel null frame、实际screen潮汐K及Ric=trK，核对fixed affine尺度后才能转到最终Q/L二阶度规扰动。bare背景两测试族非空/时序性与本次失败谓词，不替最终S的任何全称H/N。

最终G2仍需actual完整Q/L扰动g的Lorentz/temporal、Good开域/同component、整个S³实际嵌入图/切空间、双门、全部最大因果线genericity、所有double-complete TL/null逐线N及各自真实非空、同一完整null实际L¹负Ric/负矩阵及¬NewFixed。G1 quotient/任意frame O2/actualD affine±反射与矩阵congruence，G3 N冻结/NewFixed⇒N/TL3normal/shape Robin/allcone/三支对偶/actual有限端点和新最终isolated clean/full fresh V均OPEN。原ABV保留已验收、不替新V。Borde原文精确量词等既有文献OPEN边界未由本次Lean结果关闭。

固定Lean4.33.1/原Mathlib，root唯一串行validator，只本项目；未知untracked与旧失败保留。独立有界review/receipt/自动三note回读和checkpoint后绑定另存。
