# 真实有限six积分矩阵 affine / time-reflection 路线

2026-11-25 +08。**NOT COMPILED / NOTES ONLY；负α整链尚NOT LEAN PROVED**。首个最小正向草稿 `notes/SG_TIDAL_SIX_AFFINE_POSITIVE_20261125.lean.txt`（111行），SHA `06fd99449c7b60257b02c9da53ca5ada255ed8dac53c55e1ea4f3a5dff2ef227`，拟生产 `MatrixODE/TidalSixAffinePositive.lean`。只读生产/mathlib，只写新notes/logs；本代理没有运行Lean/lake/validator，没有修改production/root/audit/scripts/HEAD/旧回执，没有开代理。新Stage33回执不自动覆盖本稿。

## 正α最小块：先整测试函数，再原积分

本稿选新ascending window [a,b]、a<b，旧window [A,B]=[αa+β,αb+β]，α>0，因此无需先引入除法端点。Knew(s)=α²•Kold(αs+β)，χ和dimensionless ω保持相同。whole dimensionless parameter恒等式是

`uOld(αs+β)=uNew(s)`，其中u=(s−a)/(b−a)。

先对每个真实TidalSix=Fin3×Fin2证明old/new basis整函数相等、basisPrime新=α•旧复合，再证明任意常系数c的whole finiteTestField及whole prime field的相同关系。没有从单点值微分，prime关系直接展开原长度分母；χ′可任意用于该代数中间式，最终tidalSixMatrix仍使用真实deriv χ，而非外供导数字段。若用于实际物理HasVDerivAt，另外消费现有`tidalSixBasis_hasDerivAt`及χ的实际可微/∞，不由本纯积分式偷造正则性。

原pair密度实际计算为

`tidalPair (α²•K) v w (α•p) (α•q)=α²*tidalPair K v w p q`。

对原`finiteTidalMatrix`逐entry积分；真实affine substitution给ds的α⁻¹，因此原矩阵等于α•旧矩阵。最后将已证明whole basis/prime等式代入**现有原定义**tidalSixMatrix，得

`Mnew=α•Mold=|α|•(I6ᵀ*Mold*I6)`。

没有把M定义为该结果。此entrywise证明不需要K对称、不需要先极化quadratic；对实际six integrals证明full matrix等式。最小稿共8个拟public声明（unit parameter、basis、prime、whole field、whole prime field、pair scaling、generic finite matrix、positive actual six matrix）。

对用户固定旧窗口[A,B]，代入a=(A−β)/α、b=(B−β)/α；α>0给a<b，field_simp证明φa=A、φb=B即可。实际D用户另需[Icc a b⊆φ⁻¹D]或等价像包含，不能把这项隐藏进纯MatrixODE定义。

## 已读准确Mathlib / Matrix API

| 实际源码接口 | 类型与边界 |
|---|---|
| `IntervalIntegral/Basic.lean:968 intervalIntegral.integral_comp_mul_add f hc d` | hc:c≠0；`∫x in a..b, f(c*x+d)=c⁻¹•∫x in c*a+d..c*b+d, f x`；E-valued接口，real特例scalar smul=乘法。没有Integrable前提，正负c均允许，但右端为**有向**区间。 |
| `Basic.lean:973 smul_integral_comp_mul_add f c d` | c任意，`c•∫f(c*x+d)=∫(c*a+d)..(c*b+d) f`。本稿选非零版本，避免将c=0错误解释为可逆参数变换。 |
| `Basic.lean:817 integral_const_mul r f` / `:799 integral_smul` | real division scalar乘法可直接移出总积分，无Integrable前提；不因此声称被积函数可积。 |
| `Basic.lean:684 integral_symm a b` | `∫x in b..a, f x=−∫x in a..b, f x`；负α得到绝对值的关键翻序。 |
| `finiteTidalMatrix` / `tidalPair` | 真实entrywise intervalIntegral、实际双线性密度，未供matrix identity字段。 |
| `Matrix.smul_mulVec`, `smul_dotProduct`, `dotProduct_smul` | 直接证明密度α²缩放；新矩阵仅scalar smul，不引入裸lambda HMul。 |
| `matrix_quadratic_congruence`, `matrix_eq_of_symmetric_quadratic` | 既有真实有限索引矩阵工具，若负α选择quadratic→fullM路线，必须显式使用K对称等真实假设；不能从一般非对称矩阵quadratic相等推出fullM。 |
| `tidalHarmonic_reflect` / Hω双侧正交 | 已生产的真实3维1/cos/sin反射；尚不单凭此得到6矩阵积分反射。 |

纯entrywise总积分等式不需要Continuity/Integrable，这与物理criterion的正则性边界分开。负α若展开有限和再积分，用`integral_finsetSum`必须真实证明每项IntervalIntegrable，可由hχ∞与K在测试有限uIcc上的ContinuousOn取得；禁止省略这些假设。

## 负α ascending 版本的精确目标与系数

以下是后续数学路线，**尚无本稿Lean证明**。令新窗口[u,v] ascending，φ(s)=αs+β、α<0，旧ascending窗口[A,B]=[φ(v),φ(u)]。则uOld(φ(s))=1−uNew(s)。必须定义

`χhat(r)=χ(1−r)`，且实际`deriv χhat(r)=−deriv χ(1−r)`（在实际可微条件下）。

不能将一般χ当作对称。指定tidalEndpointCutoff δ的χhat=χ才可消费已证`tidalEndpointCutoff_reflect`。dimensionless ω不变。

在真实index `TidalSix=Fin3×Fin2`上定义harmonic lift

`Rω (m,a) (n,b)=if a=b then Hω m n else 0`，Hω为已证显式3×3反射。Hω对称正交，所以Rω亦对称双侧正交；这是待证明的明确有限矩阵函数，不是自由F字段。无额外screen frame change时F=Rω。若同时有真实常数O(2)换frame，则

`F (m,a) (n,b)=Hω m n * O a b = (Hω⊗I2)*(I3⊗O)`，相应Knew=α²•(Oᵀ*Kold(φs)*O)。

正确的whole field恒等式是

`Wnew(c)(s)=Wold(F*c)(φs)`（O=I），一般O版本为`O*Wnew(c)=Wold(F*c)∘φ`。

由实际whole函数恒等式、χ∞、每个basis实际HasVDerivAt及constant F，链式法则得`Pnew(c)=α•Pold(F*c)∘φ`（O=I）。这避免只从单点反射值声称导数关系。也可先证明hω′(1−r)=−Hω*hω′(r)，但同样必须真实推导，不能仅有h的反射就省略prime。

密度再给α²，实际substitution先得α乘旧**descending**积分；随后integral_symm给−α=|α|乘旧ascending积分。最终要证明的是原积分矩阵

`Mnew(Knew,χhat,u,v,ω)=|α|•(Fᵀ*Mold(Kold,χ,A,B,ω)*F)`。

这不是将正α公式中的α替换成abs。可用entrywise双线性/有限和积分（需真实可积）证明fullM；或在实际K对称前提下先证明∀c真实quadratic等式，再用已有对称极化工具。所有K/χ/regularity谓词必须数学定义明确，不把目标M等式、actualframe、Jacobi、共轭或端点存为输入。

## 未完成与目标边界

正α111行稿未运行Lean；负αRω/whole prime/ascending积分/fullM、正负统一定义、|α|正性下negative certificate双向、实际S/D/window/frame/time方向消费者均OPEN。本稿不涉及Jacobi解、focal point、G2候选几何或最终N/H。不用纯harmonic反射冒充actualaffine-index链。参考源SHA、读时HEAD及草稿/API/snapshot实际SHA均见独占snapshot/readback。
