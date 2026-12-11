# 下一步：双null共向量扰动的实际Lorentz与时间函数估计（解析草案）

2026-11-25 +08。以下尚未Lean实现/验收，不构成G2。Stage15真实jet已通过，其独立复核/checkpoint另登记。本note仅推进实际度规构造，不借任何全局H/N结论。

给真实Lorentz双线性形式b0、实际T/S，b0(T,T)=−1、b0(S,S)=1、b0(T,S)=0。定义真实线性共向量u=−b0(T,·)、η=b0(S,·)，θ±=(u±η)/sqrt2，b=b0−Aθ+²−Bθ−²。只要求实际数值 **−2<A+B<2**（比各自小振幅更弱），令c=1+(A+B)/2>0，d=1−(A+B)/2>0。

对实际V置U=u(V)、E=η(V)、W=V−U T−E S，先由双线性证明b0(T,W)=b0(S,W)=0及b0(W,W)≥0，V非零时

`P=b0(W,W)+c U²+d E²>0`。

实际展开给 **b(V,V)=P+2 U b(T,V)**，以及b(T,T)=−c。若b(T,V)=0，直接得b(V,V)=P>0；这正好构造IsLorentzian b的真实T witness，未输入Lorentz结论字段。对非零causal V，由b(V,V)≤0推出U*b(T,V)<0，故

`b(T,V)<0 ↔ u(V)>0`。

这同时给实际时间定向的future iff dt>0；不必声称同一T仍为unit，也不能由点值曲率自动转移chronology。

径向实现可在W={X0²+X1²>0}上取

`η=a(log sqrtR)*(X0 dX1−X1 dX0)/(sqrtR*sqrt(X0²+X1²))`。

对应实际unit S=sqrtR/(a sqrt(X0²+X1²))*(−X1,X0,0,0)，T=X，u为已证实际D cosmicTime。η的C∞必须在这个真实W证明。它与历史raw a dφ 在中心同值，故对A=B=DA=DB=0的中心二阶metric jet完全相同（Stage15真实product lemma只用coframe点值），但offaxis是真实不同构造，正式候选必须记录此选择，不能混用场。

在全punctured域中设q²=(X2²+X3²)/R，真实Σ=Σij(Qij²+Lij²)，例如固定 **ρ²=1/[100(1+a²)(1+Σ)]**。用实际固定C∞阶跃F定义χ=F(2−2q²/ρ²)，其plateau χ=1于q²≤ρ²/2、χ=0于q²≥ρ²。令A=χ*a²*qᵀQq，B=χ*a²*qᵀLq。由|q_i q_j|≤q²、|Qij|≤(1+Qij²)/2等显式估计得|A+B|≤4/100<2。ρ²<1/4使χ非零处circleSquare/R>3/4；在W补集邻域χ恒零，需独立证明真实tensor乘积的C∞拼接。由plateau近中心恒1保留实际0/1/2jet，并非假设cutoff导数零。

后续仍必须实际构造LorentzMetric/Spacetime、沿同一中心线验证域成员与0/1jet；Good开域/连通分支/全S3嵌入/双门/allmaxgeneric/allcomplete N及族非空/负L1 null仍OPEN。这里不提供或预设任何全球因果核心、焦点、端点或不完备字段。
