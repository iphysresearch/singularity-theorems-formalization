# 同一实际接收度规的 null Ricci 消费草稿

2026-11-25 +08。**NOT COMPILED / NOT IMPORTED**。候选代码 `notes/SG_TIDAL_RADIAL_QUADRATIC_RICCI_20261125.lean.txt`，79行、3个公开引理候选；SHA `a9865eb7ace9d8105cd4710087969c27eea6c598133f83cc4dd53506e62708cd`。只读源码/mathlib、只写新notes/logs；未运行Lean/lake/validator，未修改生产/root/audit/HEAD/旧回执。此前Stage16回执不覆盖此新增草稿。

准确已有接口是 `Geometry/Frame.lean:167 LorentzMetric.ricci_null`。它要求同一实际metric N、同一点P∈N.U、实际k/l null、cross=−1、k/l与screen正交、screen正交归一、dimE=d+2。结论是actual N.ricci(P,k,k)=Σi N.gP(ei,N.riemP(ei,k,k))。这里不是外供Ricci/trace等式，也不要求平行性、测地线或沿线frame。

最小新证明链：

1. 从实际 `nullPointK` 展开和 `nullCircleVector_g` 实算 `g0(P,k,k)=0`；只有a(t)≠0，用固定α=1/(sqrt2 a)、β=α/a，不重置affine尺度。
2. 使用Stage16实际 `quadraticMetric_firstJet ... hform` 的第一项得到N.g(P)=g0(P)。用它把同一实际P/k/l/e_i的所有点配对搬到N；l-null、k/l cross、screen单位及正交全部消费 `RadialWarpNullScreenPoint` 的真实证明。对称配对方向用实际g_symm。没有额外假设frame Gram。
3. `N.ricci_null (d:=2)`，维数用实际 `Minkowski.finrank_E4`；其右边按真实Matrix.trace定义就是 `(quadraticPointTidal N a t φ).trace`。
4. 消费Stage16已证 `quadraticPointTidal_eq`，再用实际 `Matrix.trace_add/trace_smul/trace_transpose/trace_one` 和Fintype.card(Fin2)=2，得

**`N.ricci(P,k,k)=2*nullPointTidalScalar a t + (Q t).trace/a(t)^2`**。

实际matrix correction=(Q+Qᵀ)/(2a²)，取trace使Qᵀ的trace等于Q的trace，所以不需要任何Q对称假设。L项的消失仍来自Stage16已证明的θ−k=0及实际productjet，不由此草稿重新假定。

完整精确输入仍为：a全线C∞、∀t a(t)>0；Q/L每个实际标量分量全线C∞；同一个实际N:LorentzMetric E4；实际t/φ；P∈N.U；真实邻域定义germ `N.g =ᶠ[nhds P] quadraticMetricField a Q L`。实际hN、germ和N存在性不被此结论消去。a(t)≠0由严格正性推出。

本证明只点态；没有构造N，没有证明一整条曲线在N域中，没有转移N上的geodesic/maximal/fullparallel或构造Spacetime。也没有声称负Ricci、L1、allcomplete H/N、紧S³、Good/gates、G2实例或最终V。实际径向S与η=b0S由root独立推进，未重复。若root转生产编译，实际结果须用新tag独立记录；本txt保持未编译历史状态。
