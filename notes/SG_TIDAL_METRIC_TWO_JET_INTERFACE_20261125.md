# 两个实际度规的2-jet比较：最小lemma图

2026-11-25 +08。只读源码/仅新notes与logs；未运行Lean/lake/validator，未改生产/root/audit/scripts/HEAD。**以下是可实施引理图，尚未生产实现/验收。** G1 PARTIAL；G2/G3/最终V OPEN。Stage14 audit一到优先，不扩长代码。

## 已有API与不适用的捷径

原`Spacetime.lean:44`的`LorentzMetric.Γ_eq_of_eqOn`和`:53`的`riem_eq_of_eqOn`要求开邻域W上实际g相等。它们适于germ不变性，**不适于本次同点0/1-jet相等、2-jet允许非零差**的目标；不能把同点Γ相等直接求导成DΓ相等。

已有`LeviCivita.lean`：actualΓ由`(g x).inverse`与`koszulL(Dg x)`构造（:101）；`g_Γ`（:108）、`differentiableAt_g`（:85）、`contDiffAt_fderiv_g`（:88）、`differentiableAt_Γ`、`hasFDerivAt_apply₂`/`fderiv_apply₂`（:49/59）。`Curvature.lean`提供actualRiem/Rm（:52/:128）、`hasDerivAt_line`、`minSmoothness_two_le_top`、`compat_deriv`（:131）和真实C²二阶导数对称的使用范式（:169）。

## 最小新引理顺序

设M,N为**实际LorentzMetric E**，[FiniteDimensional ℝ E]，x∈M.U∩N.U，

`h0:N.g x=M.g x`，`h1:fderiv ℝ N.g x=fderiv ℝ M.g x`。

1. **actualΓ的一阶jet确定性。** 新命名候选`Γ_eq_of_firstJet`，直接`simp only [LorentzMetric.Γ,h0,h1]`得N.Γx=M.Γx。不必求inverse导数，也不输入Γ提供者。这个代数等式本身甚至无需域成员；后续曲率步骤必须保留两个真实域成员。
2. **单度规actualDΓ配对式。** 对M证明

```text
g_x(D_UΓ(V,W),Z)
 = 1/2 [D²g(U,V;W,Z)+D²g(U,W;V,Z)−D²g(U,Z;V,W)]
   −Dg(U;Γ(V,W),Z).
```

这里D²g(U,V;W,Z)准确指`fderiv ℝ (fderiv ℝ M.g) x U V W Z`：前两槽direction，后两槽metric。最后一项来自对外层g求导，不能漏掉。

实现可直接仿`compat_deriv`的actualHasDerivAt/clm_apply范式：在真实line(s)=x+sU上对`M.g_Γ`求导。U开性给line⁻¹M.U∈𝓝0，先在这个germ中使用Koszul恒等式；实际g、Dg、Γ的differentiability由现有定理供给。不要对一个仅在x成立的数值等式求导。compat_deriv已有的是对metriccompat的导数，包含两个DΓ配对项；若走其组合路线，还需DΓ_symm/g_symm消去，不是直接可替代此新隔离式的同名API。

3. **actualDΓ差配对。** 定义真实H而非自由输入：

`H(U,V;W,Z)=D²g_N(U,V;W,Z)−D²g_M(U,V;W,Z)`。

步骤2对N/M相减，h0/h1和步骤1使残余Dg(Γ,·)完全相消：

`g_M((DΓ_N−DΓ_M)(U;V,W),Z)=1/2[H(U,V;W,Z)+H(U,W;V,Z)−H(U,Z;V,W)]`。

H前两槽对称由**两个实际g的真实二阶Frechet导数对称**证明，使用`contDiffAt_g.isSymmSndFDerivAt minSmoothness_two_le_top`，不是将H的对称性作为未经证明字段。

4. **actuallowerRiem差。** 展开原actualRiem，h0/Γpoint相等使全部ΓΓ项相消，再用步骤3两次及H(U,V;W,Z)=H(V,U;W,Z)，得到

**`Rm_N(U,V,W,Z)−Rm_M(U,V,W,Z)`**

**`=1/2[H(U,W;V,Z)−H(U,Z;V,W)−H(V,W;U,Z)+H(V,Z;U,W)]`**。

此处Rm准确是g(R(U,V)W,Z)，差的顺序是N−M，与冻结R=D_UΓ(V,W)−D_VΓ(U,W)+ΓΓ−ΓΓ一致。可以先用同一g_M配对R_N−R_M，再用h0重写为两个actualRm之差，避免隐式混用两套g。

5. 可选实际2-jet完全相等推论：H=0先给actualRm相等，以同一点M.lorentz.injective升级actualRiem向量相等，进而actualriemOp相等/traceRicci相等。**本次Q/L目标需要保留非零H，不能提前使用此特殊推论。**

## δg=−Aθ+²−Bθ−² 的实际应用

θ±应是实际CLM-valued coframe函数，scalar A/B与θ±都具明确真实C²（实际光滑构造可用C∞）；g_N−g_M在x邻域等于该真实tensor表达式，才可计算actualD²差。仅给x点上的δg值不够。

若由实际函数证明A(x)=B(x)=0、D A_x=D B_x=0，则真实product rule使全部含Dθ、D²θ的项在x消失：

`H(U,V;W,Z)=−D²A(U,V)θ+(W)θ+(Z)−D²B(U,V)θ−(W)θ−(Z)`。

因此同点g/Dg保持，actualΓ保持。对实际null k和实际screen e_i满足θ±(e_i)=0，把步骤4代U=e_j,V=k,W=k,Z=e_i，仅−H(e_j,e_i;k,k)/2存活，得到

**`ΔK_ij=+1/2[D²A(e_j,e_i)θ+(k)²+D²B(e_j,e_i)θ−(k)²]`**。

正号与actualBrinkmann的−Hdu²产生+Hess(H)/2 screen曲率一致。若中心实际affine k使θ+(k)=1/a、θ−(k)=0，则ΔK=Hess_screen(A)/(2a²)。这里θ+(k)不是cosmicTime速度α=1/(sqrt2*a)，不能混同；coframe定义/波幅内是否已有a²须在实际Hessian中体现。

这些仅为点态actualjet比较：它们不自动构造N的Lorentz性/光滑性、真实Good域、samecomponent、完整曲线/最大域、parallelframe或全局H/N。沿同一实际曲线逐点0/1jet一致并且曲线确实落在两个域内，才可转移其局部affine方程；任何域变小后的最大性/完整性、全局carrier字典均需另证。screen修正也不能代替全因果cone上的actualRicci比较，后者仍须由完整H与实际trace算子证明。
