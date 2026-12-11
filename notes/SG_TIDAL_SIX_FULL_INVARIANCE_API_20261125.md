# 实际六空间全矩阵/负证书不变性：草稿 API（2026-11-25 +08）

**NOT COMPILED。** 两份历史txt均未由作者运行Lean/lake/validator/scanner，不因root转生产后新run追认txt通过。只写notes/logs，未改生产/root/audit/scripts/HEAD/旧回执，未开代理。引用当前生产前置模块和锁定Mathlib，读时SHA在独占snapshot。

- `SG_TIDAL_SIX_ORTHOGONAL_FULL_MATRIX_20261125.lean.txt`：120行，SHA5540b71ccb79b63cd35424cedd6cf48a9a38bfa26cf02e5fccbdb67765652016，root已复制拟生产`MatrixODE.SixOrthogonalFullMatrix`独占验证。
- `SG_TIDAL_C2_SIX_FULL_CONGRUENCE_20261125.lean.txt`：52行，SHA0bb6db0c47fa28817030a95713e7551aee82093a96cf97595858a658667253e1，拟生产`Geometry.C2SixFrameInvariant`，真实import指向上面第五模块及C2SixFrameCongruence。

## 最小真实代数链

T=screenSixChange O仍是显式TidalSix=Fin3×Fin2上的I3 tensor O，旧basis方向在行、新方向在列。逐项有限sum证明T(A B)=T(A)T(B)、T(1)=1及T(O)ᵀ=T(Oᵀ)；实际OᵀO=1给TᵀT=1，square finite-matrix inverse theorem给TTᵀ=1。没有把T正交当输入字段。

已有dotProduct_congruence只写在Fin d，不能把Fin3×Fin2默认为Fin6直接调用。因此新matrix_quadratic_congruence明确任意有限索引ι，实际证明c·(TᵀAT)c=(Tc)·A(Tc)。矩阵参数和T均有显式Matrix类型，不用bare lambda作为HMul一侧，避免锁定Matrix semireducibility的已知问题。

负证书双向迁移的公开输入是实际∀c二次型等式和TTᵀ=1：新c映旧Tc；旧d映新Tᵀd，由T(Tᵀd)=d直接保留严格负值。没有选择eigenvector/Jacobi解，且实际负二次值强制该系数非零，单独有witness_ne_zero候选。pure actual-integral消费者调用前置tidalSixMatrix_orthogonal_quadratic（真实χ∞、K局部continuous），所以矩阵仍由真实积分计算。

## 完整真实矩阵等式

matrix_eq_of_symmetric_quadratic对任意有限实方阵A/B，显式输入Aᵀ=A、Bᵀ=B及∀c二次型相等。以c=e_i得到diag相等，以c=e_i+e_j得到交叉项和相等，对称性给2Aij=2Bij，linarith恢复矩阵相等。这是证明，未定义B:=A，也没有从一般非对称矩阵的对角二次型错误恢复反对称部分。

pure tidalSixMatrix_orthogonal_congruence额外明确实际profile每点K(t)对称，真实积分M由已有tidalSixMatrix_symm对称；右侧TᵀM T对称来自实际transpose_mul。结合真实∀c积分quadratic定理，证明原定义Mnew=TᵀMoldT，不改finiteTidalMatrix/tidalSixMatrix定义。正交与negative iff不需要K对称，完整矩阵极化处才使用它。

## 同actualS、同真实D的消费者

第六模块只输入同S/γ/D两套真实fullparallel null frames、dim4、t0∈D、a<b、Icc(a,b)⊆D、χ真实C∞、指定ω；O取实际t0 pairing，非外供控制。sameactualS的前置∀c窗口定理给真实M二次型相等。实际`S.tidalA_symm γ e/f`是已证每点Riemann pair symmetry，即使D外fields没有parallel条件也成立；因此消费者无需新增外部hKsym或D外geodesic假设。

`tidalSixMatrix_nullFrame_congruence`证明两套实际frame的原积分矩阵全等式；`tidalSixMatrix_nullFrame_negative_iff`证明存在严格负实际系数的双向等价。仍保留actual D/t0/finite window，不设D=R；cutoff端点为零若用于共轭判据，另由原criterion明确消费，不在本矩阵等式中伪加结论。

锁定API：Matrix.mulVec_single_one（Data/Matrix/Mul:846）、single_dotProduct（:183）、mulVec_add/add_dotProduct/dotProduct_add给基向量评价；transpose_mul（:1164）及transpose_transpose给实际对称；mul_eq_one_comm_of_card_eq（:1251）给双侧逆；S.tidalA_symm（C2AlongFrame:138）是actual曲率接口。main finite-index极化与负迁移均不需要额外拓扑/compactness/regularity字段。

本轮新稿仍NOT COMPILED，根方当前增量不替代未来最终root/types/scan/独立review。G1 quotient bundle/connection、实际D affine/reflection与原定六函数时间反射仍OPEN；G2/HN/G3/finalV/总goal仍OPEN。Stage30最终回执通知到齐后优先只读审查，本稿不证明endpoint、不构造新G2 witness。
