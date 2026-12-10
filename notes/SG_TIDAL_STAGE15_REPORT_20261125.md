# Stage15：实际度规 jet、二次共向量扰动与屏幕曲率正号

2026-11-25 +08。**本有界阶段已通过根构建、真实类型/公理消费者及源码扫描；独立复核另附。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保留，不作为本轮最终V。验证基线HEAD `84128423f66ead1af9f50739134559eaa6b64472`；本阶段checkpoint另以post-checkpoint回读绑定。

新7模块532行44公开声明，累计56模块5962行681声明全部进入生产根。每个真实Lean类型及全部假设、公理列表在 `logs/tidal_stage15_public_declarations_20261125.json`，SHA `daa3b883631037eebf509f56aaac2ec3b9fd95dd29ac22cbe5fcbe53fd87c25c`。以下不以草稿代类型。

| 新模块 | 行 / 公开声明 | 实际源SHA256 |
|---|---:|---|
| MetricJetComparison | 100 / 8 | `a513cab5ecdd94132a894d466d26b0143c3a4ebdaf4132accc015a4836e6bf71` |
| MetricJetAlong | 43 / 3 | `7aff2824342e0f562fcd1262bff2d09f63679e99459461eb4f7c22fffc037f2e` |
| ScalarSmulJets | 60 / 3 | `26e5418d1c5a100fd439932a29ed7beb740d066225bcaf954bb900d4b497df86` |
| QuadraticScalarJets | 49 / 4 | `38cfe242a086577bce504a7bcc411633ee709af3feef0b837848b9031a08a6ff` |
| CoframeSquareJets | 55 / 8 | `2e41c32df11eeddfdf87d336648a1df8ef6d242236e4b615254c4bc5b6644429` |
| DoubleCoframeMetricJets | 137 / 11 | `8874cac0213e945483efbc8eab5f2c5d0451348fbce57dcc2374df289960f728` |
| BrinkmannWaveMetricJets | 88 / 7 | `9968e22bf8063cd33b4b623ecb48a531701a12db4caf2b675d5aa8c837363fe0` |

## 实际度规与导数

`MetricJetComparison` 的M/N均是实际 `LorentzMetric E`，不是给定Γ/Riem字段。Γ的一阶jet确定性只需同点g及真实fderiv g相等；凡使用微分兼容式、二阶导对称或曲率比较，均明确要求x∈M.U∩N.U。E为实normed space，相关曲率/trace层带真实FiniteDimensional实例；不假设维数四以外的新几何。

`g_fderiv_Γ` 从三条已证真实compat_deriv配合Γ/DΓ对称隔离

`g(D_eΓ(a,b),c)=½[D²g(e,a;b,c)+D²g(e,b;a,c)−D²g(e,c;a,b)]−Dg(e;Γ(a,b),c)`。

外层g的导数项保留。定义 `secondMetricJetDifference M N` 精确为真实D²N.g−D²M.g；其前两方向槽对称来自两套实际度规C²。由g/Dg相等，只消去同点Γ及ΓΓ项，证明真实lowerRm差为

`½[H(u,w;v,z)−H(u,z;v,w)−H(v,w;u,z)+H(v,z;u,w)]`。

**没有对仅在一点成立的Γ相等式求导。** 完整实际0/1/2jet相等进一步给向量Riem相等（用真实Lorentz非退化）及实际Ricci相等（普通线性trace）。

`MetricJetAlong` 对同一实际γ、同一实际参数集I传递covD和affine方程，要求每个s∈I的g/Dg接触和接收度规真实域成员。保留I的原开性/连通性/非空；**不把proper I的最大性直接转移**。另一个显式univ特例在已经给出整条接收曲线真实成员时证明univ最大性；不能用它把未知最大域预设为R，也没有时间定向或全局因果转移结论。

## 真实乘积与二次扰动

`ScalarSmulJets` 允许任意实normed codomain F（可取真实双线性CLM空间），只需A/B在x真实C²、A(x)=0、真实DA(x)=0，证明实际D1(A•B)=0和实际D²(A•B)(U,V)=D²A(U,V)•B(x)。先保留邻域中的真实product fderiv公式，再沿实际直线求导及用导数唯一性；不是将点上的D1=0再求导。

`QuadraticScalarJets` 对真实连续线性坐标l/m和可变真实C²系数C，在l(x)=m(x)=0时，证明D1(C·l·m)=0及D²=C(x)[l(U)m(V)+m(U)l(V)]。C的导数项由真实零坐标消失，没有冻结任意Hessian输入。

`CoframeSquareJets` 定义真实CLM张量θ⊗θ并证明其C²与加权乘积的真实jet。`DoubleCoframeMetricJets` 的实际扰动是δg=−Aθ²−Bψ²，A/B及θ/ψ均为真实C²函数，A=B=DA=DB=0。对实际N/M要求**真实定义germ** `N.g =ᶠ[𝓝x] (M.g+δg)`、x∈M.U；推出实际g/Dg相等及真实Hessian差。actualRm消费另要求x∈N.U和两个屏幕向量被θ/ψ消去，给

`ΔRm(e_j,k,k,e_i)=½[D²A(e_j,e_i)θ(k)²+D²B(e_j,e_i)ψ(k)²]`。

全体条件逐项出现在公开真实类型，Hessian/Γ/Riem不是结构输入。它尚不证明某个径向Q/L候选的Lorentz性、域成员、coframe尺度或Hessian数值；特别是只有真实θ(k)=1/a及真实HessA=Q+Qᵀ后才有Sym(Q)/a²，对称性另证才写Q/a²。

## 实际Lorentz控制消费者

`BrinkmannWaveMetricJets` 直接使用已构造的实际smooth Lorentz度规 `BrinkmannWave.metric H hH` 和**同一offdiag H=0基线**，未误用diag Minkowski形式。独立从实际常度规证明Γ=0/Riem=0；N.g实际等于M.g加上述双共向量扰动（第二振幅0）。对任意实际C∞ H，若H(x)=DH(x)=0，公开 `Rm_screen_of_flatHeight` 真正调用新doubleCoframe_Rm_screen→Rm_sub_of_firstJet。

闭合的 `unitTransverseHeight_Rm` 用实际H(y)=y₂²、实际0点、k=e₀、e=e₂，真实DA=0且真实D²=2，得 **g(e₂,R(e₂,e₀)e₀)=+1**。此模块未导入旧Brinkmann connection/curvature，未把旧screen结果作为此计算前提；新jet路径因此有实际Lorentz实例消费者。这仍是平面波控制，不是G2。

## 实际命令与退出码

所有命令均由root串行通过 `scripts/sg_scoped_verify.sh <唯一tag> ...`，真实STEP_MANIFEST八字段、FINISHED及外部integrity逐项核对；source pre/post一致且当前895项实际字节零差异。统一manifest SHA `5a028106c537a38d0c4464c3d88e70b3bd6e3b0b746db63fbca5245c4b774738`。

| 最终run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage15_root_r2 | `lake build SingularityLab` | rc0，9351jobs，integrity PASS |
| tidal_stage15_consumer_r2 | `lake env lean -DautoImplicit=false audit/MetricJetCheck.lean` | rc0，681实际类型/681公理列表、22 examples，integrity PASS |
| tidal_stage15_scan_r1 | `python3 -I scripts/sg_abv_source_scan.py audit/MetricJetCheck.lean` | rc0，646 files、0 findings，integrity PASS |

consumer仅import SingularityLab：10个已验frame消费保留，11个新jet消费者使用实际jet/secondJet/Ricci、同I及univ方程传递、真实scalar/coframe/二项屏幕式、真实Brinkmann H=x²；另1个实际调用已证 `rotatingPulse_axis_conjugate`，其值经负6×6矩阵进入一般共轭点判据。公理并集恰为 `{propext,Classical.choice,Quot.sound}`。

增量通过：metric_jet_comparison_r1/r2、metric_jet_along_r1、scalar_smul_jets_r2、quadratic_scalar_jets_r2、coframe_square_jets_r1、double_coframe_metric_jets_r3、brinkmann_metric_jets_r4（tag均有tidal_前缀）。失败历史原样保留：scalar_smul_jets_r1的连续性类型标注；quadratic_scalar_jets_r1的Pi.add rewrite；double_coframe r1/r2缺显式include/函数β规约/ℕ∞上界；Brinkmann r1/r2/r3的常函数导数API、filter推断、依赖metric参数rewrite及数值norm_num；stage15 consumer_r1漏嵌套CLM所需maxSynthPendingDepth=2。已在新tag修复，不覆写旧目录。root_r1虽通过，因最终audit字节改变改用root_r2统一最终清单。

## 保持OPEN的证明链

G2：实际径向共向量场、实际Q/L振幅及截断/0/1/2jet；最终实际Lorentz/smooth时空与sameCarrier；完整负L1 null/新负矩阵；全部最大因果generic；Good开域/同component；整个S³的实际嵌入图/切空间；双门和全部完整TL/null的N、两个测试族各自实际非空、sameS ¬NewFixed及无外供实例。阶段13指定bare(S,G)的L1失败不扩大为其他曲线的排除。

G1：真实quotient、任意full-parallel frame的常O(2)+null gauge、真实最大域下仿射平移/缩放及反射/矩阵congruence仍OPEN。G3：冻结N/同H及同data的NewFixed⇒N，实际TL3normal与II/Robin/全体cone生成线及三支/对偶到primaryCore和有限未取到端点仍OPEN。Borde原文全文及精确量词仍OPEN。只有数学闭合后才做新最终同源码提交isolated clean/full-fresh V；本次scope-only回执不替最终V。
