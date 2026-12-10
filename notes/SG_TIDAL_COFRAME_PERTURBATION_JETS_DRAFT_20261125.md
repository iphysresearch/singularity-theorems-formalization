# 真实scalar/coframe product jets与screen修正：最小草稿交付

2026-11-25 +08。仅新notes/logs；未运行Lean/lake/validator，未改生产/root/audit/scripts/HEAD/旧回执。**以下txt保持NOT COMPILED / NOT IMPORTED历史草稿状态**；主侧生产copy的实际通过必须绑定各自新run，不能回写草稿状态。G1 PARTIAL；G2/G3/最终V OPEN。

## 三个可实施段

- `SG_TIDAL_SCALAR_SMUL_PRODUCT_JET_20261125.lean.txt`：63行，SHA **44cb548a003894524bad3cd452f7a3571a051f3d523537ddee4a8cb8687e5948**。一般A:E→ℝ、B:E→F，F可actualboundedbilinearCLM；真实C² atx、A(x)=0、actualDA_x=0推出actualD0/D1=0及D²(A•B)(U,V)=D²A(U,V)•B(x)。保留一阶fderiv_fun_smul的真实邻域等式再求导，不对点值D1=0直接求导。主侧已另建ScalarSmulJets并修Continuous类型标注，历史txt不改。
- `SG_TIDAL_COFRAME_SQUARE_JETS_20261125.lean.txt`：58行，SHA **80e7a7f212c549e361e0a822b71bab151218b94094d5872ece31bde8f3648f3a**。实际smulRightL θ θ给boundedbilinearθ(W)θ(Z)，用actualCLM连续复合证明C²；消费前段得到真实weightedSquare一、二阶jet。coframe的导数项由真实A0/DA0消失，不把它们删成假设字段。主侧生产copy单文件r1PASS的报告不接受本txt为已编译。
- `SG_TIDAL_DOUBLE_COFRAME_JET_CONSUMER_20261125.lean.txt`：131行，SHA **ddd19b3170aca2730c7cfa1f1315422591c05fbf8e5e8cc60b91d03b5477f918**。actualsecondJet_add/sub/neg及δg=−Aθ²−Bψ²，再从实际N.g的定义germ推出actualg/Dg/H差，最后调用actualRm_sub_of_firstJet得到screen正号。syntax/rewrite/参数推断仍需生产真实编译修正。

## 精确输入与输出

scalarproduct段只需一般normedreal E/F，不需CompleteSpace或FiniteDim；后面LorentzMetric比较才加入真实FiniteDimensionalE、x∈M.U∩N.U。函数数据是actualA/B/θ/ψ，四者各自`ContDiffAt ℝ 2 ... x`；A(x)=B(x)=0、actualfderivA_x=actualfderivB_x=0。

metric输入是透明实际定义关系

`N.g =ᶠ[𝓝x] (fun y=>M.g y+δg(y))`。

这是实际构造度规后应证明的邻域关系，不是一个Γ/Riem提供者，也不能仅以单点值等式代替。消费者从中推得N.gx=M.gx、actualDg_Nx=actualDg_Mx；再真实二阶微分得到

`H(U,V;W,Z)=−D²A(U,V)θ(W)θ(Z)−D²B(U,V)ψ(W)ψ(Z)`。

H是已验MetricJetComparison中**actualsecondMetricJetDifference**，并非结构字段。二阶方向顺序U/V始终保留；产品引理不需要偷换Hessian对称性。

对任意真实k,ei,ej（本代数比较不额外要求它们形成frame），仅加θ(ei)=θ(ej)=ψ(ei)=ψ(ej)=0，实际lowerRm给

**`ΔRm(ej,k,k,ei)=+1/2[D²A(ej,ei)θ(k)²+D²B(ej,ei)ψ(k)²]`**。

sameg0的实际对称性把它读为actualscreenpairing的变化；没有输入一个Hessian、Γ或Riem结论作为字段。

## Q/a²尺度：用真实二次函数，不输入Hessian字段

主侧QuadraticScalarJets已给真实可变系数乘两个线性坐标的二阶jet，此处不重复实现。最省实际函数是

`A_Q(y)=spatialCoefficient a y * Σᵢⱼ Q(cosmicTime y)ᵢⱼ y(i+2)y(j+2)`，

其中actualspatialCoefficient=a(t)²/R。这等于原a²qᵀQq，但无需先微分sqrtR归一化坐标。axis上两个真实横向坐标为0，QuadraticScalarJets证明实际A_Q与DA_Q为0；D²沿实际screen exp(t)/a·ev2/3求值时，系数a²/R与screen的exp(2t)/a²相消，得到

`D²A_Q(ej,ei)=Qij+Qji=2Sym(Q)ij`。

若真实coframe满足θ+(k)=1/a、θ−(k)=0，则ΔK=Sym(Q)/a²。**Q另有真实对称性定理时才是Q/a²。** θ+(k)不能错用cosmic速度α=1/(sqrt2*a)。这里Q/a²是从实际函数定义及二次jet推导的目标，不作为Hessian假设字段；最终coframe/域上的真实定义、Q光滑性与axis坐标身份仍须生产实现。

## 最小actualLorentz sanity consumer

可以选同一Brinkmann型actualH=0 **offdiag** Lorentz度规为M，与actualH=xᵀK(u)x的N比较；不能以diagMinkowski取代M再声称g0相等。axis真实H=DH=0，θ=du、另一振幅B=0，actualHessian为Kij+Kji，θ(k)=1，故新路径给actualscreenΔK=SymK，与既有actualBrinkmann曲率公式核对。它验证一条真实Lorentz控制路径，不构造最终Q/L模型。

本次交付不扩论文/新模型范围，不宣称finalperturbedmetric已满足Lorentz/smooth/Good/gates或H/N；共同点域、真正carrier及samecurve落入新域、最大域/完整性仍由实际几何证明。先前bareg0指定(S,G)的L¹失败保持原范围。下一阶段root/types/scan到齐后再对新生产范围做bounded审查，不借旧回执或以incrementalPASS替最终V。
