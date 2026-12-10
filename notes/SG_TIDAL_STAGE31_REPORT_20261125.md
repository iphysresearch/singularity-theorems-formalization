# Stage31：实际商截面导数的代表下降与平行坐标

2026-11-25 +08。测试HEAD `1d33054d11a6213e8c5ef9af8afcd286d0f5e8b3`。**有界数学模块、生产根、实际类型/公理和扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE；原A∧B∧V验收保持。**

四新模块340行27public；累计129模块12661行1410public。四模块已入生产根，只import SingularityLab的184examples消费者通过；完整真实类型/全部假设/逐声明公理见最终回执。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| C2NullScreenDerivative | 70/6 | `0f7e3d5172adfbcdeceab50075d870d4c723efa709b7e8529762e08a9f676a17` |
| C2NullScreenSectionGauge | 108/12 | `9bc42efad4367931e89fa776dea803951d61d661dcedebe357003cc2004e4473` |
| C2NullScreenParallel | 78/5 | `aa91f52c008d5cdbd0b8970afc790d2b516b0d4df9e841a33fed84cacf9ac64b` |
| C2NullScreenSectionDescent | 84/4 | `e73d04435e823022ff5424aabfcbf9a5ce472bd1d8c80c323dd8271f24b9d7e4` |

## 真正的Perp/Ray商与任意场导数

pure addTangent在实际Perp(b,k)内构造v+rk，所需bkk=0明确输入；用真实Quotient.eq与mem_ray_iff证明实际商类不变。未用任意非零perp向量必正等错误命题。

对实际C²仿射geodesic γ/原D，k=velγ fullparallel。任意V只要求在所用点真实AlongDiffAt以及**邻域**gA(k,V)=0；实际gA乘积法则与Dk=0给g(k,DV)=0。若全D正交，则先由D真实open取germ再消费，不能从单点正交值微分。这个任意V lemma不额外需要nullness或四维；null沿D只在后续tangent gauge内实际使用。

真实covDA_add/fsmul、实际AlongDiffAt乘积给D(V+fk)=DV+f'k。frame coordinate derivative同样由actual product rule与fullparallel e_i得 `deriv gA(e_i,V)=gA(e_i,DV)`。不重做既有physical index gauge证明。

## whole-field到实际dependent quotient section

nullPerp/nullScreen是每个实际γ(s)处、实际preferred-chart metric及实际velγ(s)的真Perp/Ray/Screen，未将null证明或frame藏入类型。perpSectionValue/nullScreenSection从整条V及全D真实perp条件得到s:D上的实际截面值；perpCovDAValue的membership由上述实际定理证明，nullScreenCovDA是其真实Quotient.mk。这个算子**输入整条场和可微数据**，不是仅点q↦[DV]的endomorphism。

显式微分f乘k后，首先证明新场在D上实际AlongDiffAt/perp；value商类与derivative商类均在**同一实际fiber**中不变。没有输入DV∈Perp或商导数不变字段；均用actualcovDA与真实point quotient helper证明。

## 一般代表下降，非单点伪下降

若V/W全D实际AlongDiffAt/perp且全D逐点代表同一quotient section，使用真实fullnullframe的companion l定义显式 `f=gA(l,V)-gA(l,W)`。两个真实hasDerivAt_gA之差证明f在D可微，未任意逐点选择可能不连续的标量。

对每个s∈D，quotient.eq及Ray定义给V(s)-W(s)=c k(s)，真实metric symmetry/cross=-1给f(s)=-c，因此W=V+fk于全D。再由Dopen先得真实neighborhood germ，actual covDA_congr把W导数与gauge导数联系起来，消费已验商gauge恒等式，证明 `nullScreenCovDA(V)=nullScreenCovDA(W)` 对所有s:D成立。

该结论不假设point classEq足够决定导数。V(s)=(s-t)e(s)的点类为0而其导数类可非零，故定义一直保留wholefield/germ。也没有从AlongDiffAt(V)自动声称DV再次AlongDiffAt/C1或二阶可微。

## 实际frame等价与商平行性

四维下nullScreenFrameEquiv由stage28真实screenEquiv和同一实际fullparallelframe在每个s:D的真实配对构造，非自由trivialization字段。实际projection/linearEquiv计算给截面坐标gA(e_i,V)，商导数坐标恰为其真实deriv。

线性等价的单射性证明商导数=0 iff两个实际坐标导数都为0。再用原geodesic的Dopen/preconnected及显式t0∈D，证明全D商导数处处为0 iff所有frame坐标在D上等于锚点值；反向先从Dopen得到坐标恒值germ，再取导数。保留原D，不预设univ或参数完备。

这里给的是actual quotient-section derivative和parallel-coordinate接口；尚未引入完整bundle topology/connection structure，亦未声称任意商值有可微lift。先前actual fullparallel frame/O(2)/index invariance继续由stage30消费；两者不混淆fullparallel lifts与gauge representative。

## 假设状态与新消费者

实际C²时空、原atlas/finiteDim模型、实际geodesic/原开连通非空D、真实AlongDiffAt/perp/null条件及标量DifferentiableAt均明确定义。pure point/tangent和一般perp DV不要求dim4；代表下降需要实际null companion/fullframe，无额外dim4；完整frame等价/两个坐标充分性才明确要求finrank4和合法anchor。

final消费者新7examples直接消费point quotient gauge、任意V实际DV正交、samefiber value/derivative gauge、whole-section equality到derivative equality、actual frame-equivalence derivative与全D平行坐标刻画，不仅#check。完整真实类型/公理见最终回执。

## 增量真实命令与失败

tidal_quotient_derivative_r1：lake build SingularityLab.Geometry.C2NullScreenDerivative，真实rc0/integrityPASS，8782jobs/980项。root73行NOTCOMPILED稿剥头后70行直接通过。

tidal_quotient_section_gauge_r1：lake build SingularityLab.Geometry.C2NullScreenSectionGauge，真实rc0/integrityPASS，8783jobs/981项；root加actual quotient-coordinate两lemma后tidal_quotient_section_coordinates_r1同目标，真实rc0/integrityPASS，8783jobs/981项。

tidal_quotient_parallel_coordinates_r1：lake build SingularityLab.Geometry.C2NullScreenParallel，真实rc0/integrityPASS，8784jobs/982项，root真实frameEquiv/zero iff/全D常数刻画直接通过。

tidal_quotient_section_descent_r2：lake build SingularityLab.Geometry.C2NullScreenSectionDescent，真实rc0/integrityPASS，8784jobs/983项。r1唯一失败是hlk写成let k别名，simp没有把实际velγ(s)识别成该let项，留下c*b(l,k)导致linarith失败；把hlk的type显式写真实velγ(s)后通过。没有增加hyp/提高heartbeat/引入sorry或axiom；旧r1目录保留。

## 准确剩余义务

G1实际D的affine平移/非零正负缩放、fullparallel fields/frame、actualK及真实六矩阵的尺度/时间反射；wholebundle拓扑及更完整联络结构包装尚OPEN。新的actual affine maximal-domain57行NOTCOMPILED稿fd9be91c正在后续准备，不算本阶段结果。

G2新S的complete null/test/L1负Ric/负M/actualconj转移需actual whole-image proof；88行restrictedNull稿6fc17ac1未验。最终Good/gates/component连通、wholeΣ0/参考NL/高速完整TL同分量、全部complete causal clock/gates/有限窗ODE连续性→N；G3 N冻结、NewFixed⇒N、TL矩阵/原三支对偶/有限未取到最大仿射端点；文献量词/实例失败谓词及新最终isolated clean/fullfresh V仍OPEN。

## 最终实际阶段回执

三run全部FINISHED、八字段真实rc0、外部integrityPASS；984项source pre/post/current逐字节一致，统一manifest SHA `36638e55881df323e6539a595c064704b8d62a426c56075ac5c7dc6b1b620951`。

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage31_root_r1 | lake build SingularityLab | rc0，9424jobs |
| tidal_stage31_consumer_r1 | lake env lean -DautoImplicit=false audit/NullScreenSectionCheck.lean | rc0，1410实际公开类型/逐项允许公理，184examples |
| tidal_stage31_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/NullScreenSectionCheck.lean | rc0，719生产/audit文件，0findings |

完整实际类型/全部假设与逐声明公理 `logs/tidal_stage31_public_declarations_20261125.json` SHA `b08785650b55a6707b28b4c06327af316b2c54ce3c367b6259690871a6061f9d`。全部只用propext/Classical.choice/Quot.sound或子集。新4源均入根；新7examples真实消费actual point quotient gauge、任意V的DV perp、同fiber value/derivative gauge、全D sectionEq→derivative Eq、actualframe coordinate derivative及商平行全D刻画。此为有界阶段验证；新最终isolated clean/fullfresh V仍OPEN。

## 独立最终有界复核

SUPPORTED_BOUNDED_STAGE31_ACTUAL_NULL_SCREEN_SECTION_DERIVATIVE_DESCENT，无阻断。review `logs/tidal_g1_stage31_independent_review_20261125.md` SHA `59cefddd3651f8f7c7f68b3434cff6a6fdd5e6a409c06380686a3a2237ac92ff`；snapshot SHA `71fbbd0e443faf6a28b0ab1cb4250cd4c52284942a19a97e7dc11908b269a76c`；readback SHA `87be0cfc67625e2edac3c79e7eef5413d1fe41b60a5034d96ea560279ecb69cd`。snapshot绑定本节追加前reportb4480fd48df8275073401d2b05d2321196745055f79e99366c990917b1d74a9b及pre-reviewa75a9f8f，984项/1410实际类型公理/184examples实配。未来affine/harmonic/restrictedNull/实际canonical固定方向转移计划仍NOTCOMPILED或NOTPROVED排除。
