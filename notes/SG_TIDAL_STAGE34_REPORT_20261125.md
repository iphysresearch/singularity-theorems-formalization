# Stage34：原六积分矩阵的完整仿射反射与实际消费者

2026-11-25 +08，测试 HEAD `10f7beee747321f35ada8d175b8178a9f334dedc`，singularity-lab。**五新数学模块、生产根、实际类型/公理消费者和扫描 PASS；独立复核另登记。原 A∧B∧V COMPLETE 不变。G1 此前仿射/反射缺口已由本有界块闭合，整体覆盖核对尚待回执；G2/G3/新最终 V OPEN，goal ACTIVE。**

新增525行31public；累计141模块13766行1494public，207个only-root examples。模块均直接入生产根。

| 源 | 行/public | SHA256 |
|---|---:|---|
| TidalSixAffinePositive | 113/9 | `1a131b4a3be0058d535d4b1dcc872979b2fc2b8cd3e74fbc0d341d7257f02ef9` |
| TidalSixReflection | 167/13 | `8ffebc99815056794b8f2b740b83fe6934f011b7056f85fec525f2a135128ae1` |
| C2FiniteTimelikeTidalConjugate | 85/2 | `4ab2c95850927c31ccf34a49daf72ae0716d2a97081ac0098db113d3f94870b2` |
| C2SixAffineInvariant | 96/6 | `7e1612edfa33467a8b3cef0c1f335107ef7f55093144a7b21e1c57cc13ee6465` |
| RadialWarpRestrictedAffineCertificate | 64/1 | `5c4ee617b8d061894533d35bb34fce53132fdb010ab7c85336fca5b5f839eb2d` |

## 新定理、定义与全部数学假设

完整公开名称、实际 Lean 类型和全部假设逐项登记于 `logs/tidal_stage34_public_declarations_20261125.json`。公共 Lorentz 几何环境仍是实际 C² spacetime、有限维实模型、Hausdorff/第二可数光滑图册；实际共轭判据另显式 dim=4，未增加 GH/Cauchy/global-core/完备性。

1. `TidalSixAffinePositive`：先证整个无量纲参数、每个原 basis/basisPrime、有限常系数测试场的真实 affine composition；由实际 bilinear tidalPair 的 α² 密度和 `intervalIntegral.integral_comp_mul_add` 得原 finiteTidalMatrix 的 signed α 公式。任意 α≠0 的原 sixM signed-window 公式和正 α 双 ascending 公式均由原积分推出；没有将新 M 定义成缩放。此纯恒等式不宣称非可积函数可积；实际几何有限窗的连续性后续由 frame/geodesic 推出。
2. `TidalSixReflection`：新定义 `harmonicSixChange H=H⊗I2`，证明转置、乘法、单位与双侧正交。χ 任意光滑时使用 χrev(u)=χ(1−u)，由整个测试场相等和真实导数唯一性得到整个 prime 测试场相等，再用实际 indexForm/quadratic 与 integral_symm 证明 descending matrix = −Rᵀ M(χrev,ascending) R。对称矩阵用所有二次型恢复全 entry 矩阵；要求 K 在原有限窗连续且实际对称，而不是把所需矩阵等式放进输入。
3. 同模块 `tidalSixMatrix_comp_affine_neg` 对 α<0、a<b、原 ascending 窗 [αb+β,αa+β]，从 signed affine + 真实 window 翻序和 χrevrev=χ 推出 **Mnew=|α| Rᵀ Mold R**。负号不能由猜测 abs 替代。R=Hω⊗I2 已证正交，试探函数和 ω 不依赖 Jacobi/焦点。另证实际 quadratic 的正 scalar 负性等价。
4. `C2SixAffineInvariant` 的六 public：同 actual S 的 actual K 两号矩阵公式、两号负方向 iff、两号负M→**在新真实曲线和原 D 的 literal affine preimage 上重新构造的实际共轭点**。负号使用 revC2 S 和 χrev。负号的 K 连续性由原 full null frame/geodesic/Dopen 推出，对称性由 actual Riemann 给出，没有自由 K/provider；new fullframe 来自 Stage33 的 α⁻¹ companion 拉回。维数仅实际共轭消费者需4。hsub 原有限窗⊆D、α号、χ∞/两个 endpoint=0 和原实际 M 负是明示数据，既不输入 J 也不输入全局结论。
5. `C2FiniteTimelikeTidalConjugate`：实际 unit timelike full3平行标架、同实际 geodesic/I、有限指标族及真实逐坐标导数/prime连续/两端0/负finiteM，内部用 actual point_source.1 构造3个Jacobi列→负index→detzero→actual J 和非零初 covDA；公开 sameG/I 的 pair。无 Ricci符号、genericity、completeness、negative direction provider之外的焦点/因果输出假设。任意有限测试族可以内嵌两个方向，但整三维 Jacobi ODE 保留，不假定二维子平面沿 Riemann 不变。
6. `RadialWarpRestrictedAffineCertificate`：无外参数，消费既定 Good 新 S 的同条 NL 和旧实际负 sixM；从 actual Smooth/C² cone 字典得原未来性，Stage33 负 affine 定理给反向时间定向后的真实最大/非零未来曲线，Stage34 新负M iff给 reflected 负sixM，再调用本轮 actual criterion 得实际共轭点。窗口为 [−(L+11),−9]，domain univ 只因该条具体实际完整 NL 已证；一般定理始终保留原 D/preimage，没有给任意最大线假设 D=ℝ。

## 生产消费者和控制状态

`audit/SignedAffineTidalCheck.lean` 只 import SingularityLab，1494真实type/逐项axiom、207examples。新7例覆盖原integral正负公式/R正交、任意actual-D负 affine后的共轭、actual unitTL有限矩阵、上述具体 max/future/negativeM/conj 证书，并将**这个真实新反射负M**传到同曲线任意另一合法 full parallel frame 后再调用 Stage30 一般实际共轭消费者。矩阵路径真实可达，没有只打印未导入文件。

旧1463实际类型/公理逐字相同，旧136源哈希未改。所有显式 hF/χ regularity/hsub/α号均在公开类型中；实际 K 连续、对称、正 scalar 与 R 正交由已证定理给出。具体 Good reflected certificate 无这些外控制参数；它仍只是单线结果，**不证明最终 G2 H/N/连通性/全部测试线条件或不完备端点**。

## 实际命令/真实退出与失败保留

| run | 命令 | 结果 |
|---|---|---|
| tidal_stage34_root_r2 | lake build SingularityLab | rc0 / integrityPASS，9436jobs |
| tidal_stage34_consumer_r2 | lake env lean -DautoImplicit=false audit/SignedAffineTidalCheck.lean | rc0 / integrityPASS，1494types/axioms/207examples |
| tidal_stage34_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/SignedAffineTidalCheck.lean | rc0 / integrityPASS，731files/0findings |

三run均FINISHED/八字段真实rc0，999项统一 pre/post manifest SHA `5e71cab7331abaffe96fd48abf399d2ef1cfc868ba2b00dd3ffc6fe1871594a3`。清单 SHA `8690e2c3a5bc4157c0bcadbc2f89d6750833403697987f83b5a141de7a49644f`，逐项仅标准允许公理 propext/Classical.choice/Quot.sound 或子集。

positive_r1、reflection_fields_r1、full_reflection_timelike_r2、actual_six_affine_invariant_r1、restricted_actual_affine_certificate_r2 均增量 PASS。full_reflection_timelike_r1 唯一失败是 add_lt_add_right 实际输出 β+αb 的加法顺序，改显式 linarith；该旧run虽TL Built仍按整体FAIL留存。restricted_certificate_r1 缺 leaf import C2AffineCausal，r2真实通过。consumer_r1 只有新 audit 的 MatrixODE 短namespace解析问题，改完整 namespace 后重跑同源码root_r2/consumer_r2，才与scan组成统一回执；数学hyp不变。全部旧失败目录不改。

## 仍未闭合的主目标

本阶段关闭 G1 的有限矩阵 affine/reflection 旧缺口；点quotient、actual trace/self-adjoint/Jacobi符号、屏幕代表/平行frame covariance以及实际plane-wave同线三性质和parallel-null nongeneric使用已验模块。是否覆盖 G1 全部原数学要求由独立复核另列；更强的未请求 bundle topology 不冒充已证，也不自动增设为 G1 完成条件。整个goal的新isolated clean/fullfresh最终V尚未执行。

G2 final connected/gates/component、实际高速 completeTL与NL同一最终S、ALL N、邻近TL负Ricci积分或新充分判据；G3 N冻结、NewFixed⇒N及严格性、原三支及时间对偶和有限未取到最大仿射端点；Borde原文UNKNOWN及文献全量适用状态、新最终V仍OPEN。TL finiteM criterion 已闭但不能代替 G2 全称证明。canonical globalK/reff120行草稿0fa90ea2仍NOTCOMPILED，fixedQ后续未证；原ABV最终fresh不借作新V。

## 独立FINAL与G1数学链覆盖

SUPPORTED_BOUNDED_STAGE34_ACTUAL_SIGNED_AFFINE_SIX_MATRIX_AND_TIMELIKE_CRITERION，无数学阻断。review `logs/tidal_g1g3_stage34_independent_review_20261125.md` SHA `59a9b56096e099e7f8461f7fc6f961039628eef065f256c84165780cd6ca1d33`；snapshot `bc2d05d3a971f984a331b44744fc1b1ed9084dbc466c7a9f1d6255bef6917b49`；readback `caf8682abe003150b4d56dbb2c045ac209b8d44c13ff64c23a7694acc6b638b0`。绑定追加前report `4d54546a5a0a8e1bea8ba23ac5491c42ea5a3d12feb3dccb58ad11f1798555de`，999项/1494types/std3/207examples全实配。旧1463记录与136源码逐字不变。独立逐public映射核G1原文：**G1=MATHEMATICAL_CHAIN_COVERED_PENDING_COMBINED_FINAL_V**。1494清单内研究API与两个旧core actual point_source/tidal_null源码签名单列，后者未冒称本轮#check打印；更多未请求bundle拓扑不增设为完成条件。G2/G3/新最终V OPEN，总goal ACTIVE，原ABV COMPLETE保持。
