# Stage30：同一实际D的平行屏幕标架、潮汐矩阵与六维积分证书相容

2026-11-25 +08。测试HEAD `d88114fda2df2a4b7db18e56157a21c8e75664df`。**有界数学模块、生产根、实际类型/公理与扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE；原A∧B∧V验收保持。**

六新模块494行34public；累计125模块12321行1383public。六新模块已实际入根，只import SingularityLab的177examples消费者通过；公开真实类型/全部假设/逐声明公理见实际Lean输出清单。

| 模块 | 行/public | 实际SHA |
|---|---:|---|
| C2NullParallelFrameChange | 114/9 | `b34b8f95175f11e5342ccac954f9166665f8932d2701b49a8530d06fc3c8c26d` |
| C2TidalFrameCovariance | 60/2 | `9ef6850d014ca26aeeb4e4fb1408aa630ca7f3d5b3cd602f9425cc8248e97a0e` |
| ScreenOrthogonalIndex | 92/9 | `3efa857ecb134f646e5bd17608f9f34afaf4b679d79c737ce47a1b31e08703e6` |
| C2SixFrameCongruence | 48/1 | `952817b7d1e5385acd63ca505280ff02fa4bb2343b9bfd57d709bed3ed3da381` |
| SixOrthogonalFullMatrix | 118/10 | `7c83da737d2dfbd416e858ab9965ef8d06304d3fb811ead9d3fcfaa31284c4e2` |
| C2SixFrameInvariant | 62/3 | `dfbe8ccce8eda3fea3fde5bc6360abeb92200229c50ec7d4830b2fc5d1edd6b6` |

## 同一实际曲线与实际域的常数正交变换

给定同S、同γ、同实际D上的两套full parallel null frame (l,e)/(l',f)，finrank E=4及显式t0∈D。IsNullFrameAlong实际包含geodesic、Dopen/preconnected/nonempty、沿实际曲线的正则性/全parallel、k=velγ null、实际cross=-1及screen正交/orthonormal。没有预设D=univ或最大域完整。

定义实际常数Oij=gA(e_i,f_j)(t0)，ηj=-gA(l,f_j)(t0)，不供frame-change矩阵字段。既有真实gA_const给这些配对在D上恒定，逐点actual null_expand给 `f_j(t)=Σ_i Oij e_i(t)+ηj k(t)`。实际新screen正交性代入展开给OᵀO=Id；真实方阵左右逆交换引理给OOᵀ=Id。允许screen旋转、反射、companion变化及fullparallel切向差，不附加orientation约束。

此处η常值来自**full parallel lifts**。不把任意quotient-parallel代表元错误地称为fullparallel；可变η(t)的商联络包装是后续独立义务。

## 从实际Riemann导出的K协变

actual metric/Riemann点态helper由actual riemOp线性与R(k,k)k=0杀输入ηk，g_riem_tangent杀配对槽ηk；逐项有限和证明实际 `g(f_i,R(f_j,k)k)= (Oᵀ K_e O)ij`。未供K/Γ/curvature/provider字段。

沿actualγ/D应用真实展开，得到 `S.tidalA γ f t=Oᵀ*S.tidalA γ e t*O` 对每个t∈D。所有等式仅在D宣称，没有把外部任意field extension当成在全R相容。

## 原实际积分定义上的六矩阵合同与负性双向迁移

纯MatrixODE层证明真实dotProduct、tidalPair、indexIntegrand的常数正交变换律。indexForm保持原interval integral定义，integral_congr给实际积分恒等式。明确 `TidalSix=Fin3×Fin2`，定义 `T((m,i),(n,j))=if m=n then Oij else0` 即I3⊗O。证明原sixBasis线性组合及其真实sixBasisPrime系数变换（同χ/ω/无量纲区间尺度），进而由原tidalSixMatrix_quadratic得到每个c的**实际积分**二次型恒等式。

T转置、乘法、Id逐项证明，得到TᵀT=TTᵀ=Id。负证书新c映旧Tc；旧d映新Tᵀd，均明确计算，负证书非零也单独证明。正交/负迁移不额外需要K对称。

对真实对称矩阵，单位基及两基之和的二次型值恢复每个元素；pure generic-index极化证明矩阵相等，不将Fin d助手误用于product index。原actual-integral M的对称性与∀c等式推出**完整矩阵合同** `Mnew=Tᵀ*Mold*T`。M从始至终仍是原有限积分定义，未被重定义成合同，也未把该结论设为输入。

## 同一实际S/D有限窗口及实际共轭消费者

C2SixFrameCongruence保留合法a<b、Icc a b⊆D、t0∈D。K协变只在该实际窗口使用integral_congr；实际tidalA连续性来自同γ/geodesic及frame沿线正则性，限制到uIcc。C2SixFrameInvariant使用actual tidalA_symm（对实际metric每点已证明）给两真实M对称，消去pure层的外hKsym，从实际二次型推出fullM与负性iff。

root新增 `c2_null_pair_of_tidalSixMatrix_neg_after_frame_change` 真正把旧frame负证书经新负性iff移到另一实际fullparallel frame，再调用原actual C² six-matrix conjugacy theorem，输出**同γ、同原D、同有限窗口**的实际共轭点对。公开χ∞/χ(0)=χ(1)=0及ω都事先参数，无Jacobi解/焦点输入。

最终root消费者含：抽象sameS/D的O/向量展开、actualK/fullM/negativeiff及实际conjugate输出；另在具体ControlledTube实际完整nullLine上，使用此前已证预定χ/ω/rotatingSixCoefficients的负矩阵，允许任意另一真实null frame，实际调用新路径得到原固定窗口共轭点。该具体线的univ是先前真实构造结果，不强加给一般G/D。

## 全部假设和准确边界

通用C²时空/实际atlas/有限维normed模型与realDim4明确；两套actualfullparallelframe、sameγ/D、anchor成员、实际有限窗口、预定χ∞和frequency是公开数据。实际K/quotient/Riemann identities、O正交、T正交、实际matrix/indexcongruence、负性迁移均由定理证明；通向实际conjugacy才需公开χ两端零及真实负矩阵证书。具体ControlledTube的负证书此前由真实profile估计闭合，非外hneg控制。

**G1仍PARTIAL。** stage28点上真实kperp/span(k)、正定metric/actualA/selfadj/traceRic已验；本阶段闭合任意fullparallelframe/O(2)/η与真实六矩阵相容。沿D商联络、quotient-parallel非fullparallel代表的实际包装、affine平移/正负缩放/时间反射及实际最大域变换仍OPEN；不称本阶段已构造完整拓扑bundle。

G2最终Good/gates/component连通、同最终S完整高速TL及NL、全部complete因果线门控与有限窗口ODE连续性→N；G3 N冻结/旧条件蕴含/TL判据/原三支对偶有限未取到最大仿射端点、文献完整比较和新最终isolated clean/fullfresh V仍OPEN。stage29具体Good新carrier whole紧S3/chronology/HPgeneric原量词保持，不自动继承完整测试族/负矩阵。

## 增量命令与真实失败

tidal_parallel_frame_change_r4：lake build 四原模块，真实rc0/integrityPASS，8830jobs/976项。r1/r2裸lambda矩阵乘法HMul失败（type ascription仍不足）；使用锁定Mathlib Matrix.of实际包装后frame模块通过。r3 actualK求和多余sum_comm把索引交换错，删除；整体Eq的Matrix/function半透明改用Matrix.of及沿S逐项ext/simp得到准确scalar等式。r4全部通过。pure ScreenOrthogonalIndex在r1已Built，但总体失败仍如实保留。

tidal_six_orthogonal_matrix_r1：lake build SingularityLab.MatrixODE.SixOrthogonalFullMatrix，真实rc0/integrityPASS，8715jobs/977项，全部pure稿直接通过。

tidal_six_frame_invariant_r1：lake build SingularityLab.Geometry.C2SixFrameInvariant，真实rc0/integrityPASS，8832jobs/978项；root追加真正共轭消费者后tidal_six_frame_consumer_r1同目标，真实rc0/integrityPASS，8832jobs/978项。未提高heartbeat、未增加数学hyp或axiom/sorry；旧失败run不动。

## 最终实际阶段回执

三run全部FINISHED、八字段真实rc0、外部integrityPASS；979项source pre/post/current逐字节一致，统一manifest SHA `e54f140b678588f4406b1056ee6bc6ca0a7ac0bb8af7665cb10eeb4126681041`。

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage30_root_r1 | lake build SingularityLab | rc0，9420jobs |
| tidal_stage30_consumer_r1 | lake env lean -DautoImplicit=false audit/NullFrameInvariantCheck.lean | rc0，1383实际公开类型/逐项允许公理，177examples |
| tidal_stage30_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/NullFrameInvariantCheck.lean | rc0，715生产/audit文件，0findings |

完整实际类型/全部假设与逐声明公理 `logs/tidal_stage30_public_declarations_20261125.json` SHA `0aad98b451f74003e9587adeb18fca69087db9f9e6fe5db7ae8ea6d0d2fc6a92`。全部只用propext/Classical.choice/Quot.sound或子集。六模块实际入根，新7examples包含通用sameγ/D的实际O展开/K/fullM/negativeiff/共轭输出，具体ControlledTube同线预定负证书经过**新frame-transfer路径**在任意另一合法真实frame中得同窗共轭对，以及pure实际index integral恒等式。未运行/冒充新最终isolated clean/fullfresh V。

## 独立最终有界复核

SUPPORTED_BOUNDED_STAGE30_ACTUAL_PARALLEL_FRAME_TIDAL_SIX_MATRIX_INVARIANCE，无阻断。review `logs/tidal_g1_stage30_independent_review_20261125.md` SHA `7ca242071ad1187cf9d076a0b907d2edd38d68a4fad57def2b40707fe484dcac`；snapshot SHA `c9a376cc5ef653bb99b63576ddd958dac51a096eda0a7e619d50c6ff99fd3843`；readback SHA `9c306f1b43892d22b3d3a78e0abb9b49e75ce7630d67143a0f9455c2f35ea163`。snapshot绑定本节追加前report5633d0b3dd3bcd921e6ef2792f5c01ed5d96d28b05f3489c2848be72084dfeb8及pre-review f1138f28，979项/1383实际类型公理/177examples实配。后续quotient-covDA/DerivativeBridge与restrictedNull稿均NOTCOMPILED排除。
