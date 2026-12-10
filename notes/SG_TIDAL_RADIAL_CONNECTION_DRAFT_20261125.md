# G2 径向 warp 的下一步：实际 LC 联络草稿

2026-11-25，Asia/Shanghai；首次本轮 clock `2026-11-24 16:12:29 UTC`。读取 HEAD `d441c03e48bee4b6715c788142fd385249a3eebe`。本轮只读生产/mathlib，只写新的 notes/logs；未运行 Lean/lake/validator，未修改生产/root/audit/scripts/HEAD/旧回执。

交付 [未编译代码草稿](SG_TIDAL_RADIAL_CONNECTION_20261125.lean.txt) 与 [源 SHA 清单](../logs/tidal_radial_connection_readback_20261125.json)。草稿是拟议 proof blocks，不是 Lean 结果，不进入 root。其 import 指向父任务正在正式检查的 `RadialWarpMetric`；对应基础模块是否通过，只能看父任务的新回执，不能由本草稿反向宣称。

**解析核对结果：所给 Γ₀ 公式正确，未发现符号或尺度失败谓词。** 全部式子使用实际 radial g；未输入 Γ/Ricci/H/N/焦点等字段。

## 统一记号

R=ΣXᵢ²>0，t=logR/2，`A=a(t)`、`P=deriv a(t)`、`H=P/A`。其中 deriv a 是对实际 cosmic-time 参数 t 求导，不能换成对半径 sqrtR 求导而保留同一 H。

`u_X(V)=dot(X,V)/R`，`q_X(V,W)=dot(V,W)/R−u(V)u(W)`。

此处 u 是径向实际时钟的导数 `dt`，**不是**先前 G2 tube 报告中的 null coframe Θ₊；v、w 仅为 `u(W),u(Z)` 的缩写，没有引入新全局 u/v 坐标图。dot 仍为显式四坐标欧氏双线性积，沿用原 E4 Pi 范数。

实际 metric 的代数表达式为

`g_X(V,W)=A² q(V,W)−u(V)u(W)`。

草稿 `g_eq_radial_angular` 从现有 actual g_apply 证明这个式子；它并未将 metric 重新定义成一个附带任意 q 的对象。q 全部展开回相同 X/R/dot。

## 实际 scalar、coordinate-CF 与 metric 导数

以 Z 为 ambient coordinate direction，V/W 固定，`w=u(Z)`：

| 实际函数 | 实际方向导数 |
|---|---|
| R | `2 dot(X,Z)=2Rw` |
| t=logR/2 | `w` |
| A=a(t) | `P w` |
| u(V) | `dot(Z,V)/R−2wu(V)=q(Z,V)−wu(V)` |
| q(V,W) | `−2wq(V,W)−u(V)q(Z,W)−u(W)q(Z,V)` |

代码先给 actual line identities `R(X+sZ)=R+2s dot(X,Z)+s²R(Z)` 和 dot 的 affine 展开，再证明相应 `HasDerivAt`。R/time/warpValue 的 actual fderiv 用 `PlaneWave.fderiv_eq_of_line` 和**已知实际 DifferentiableAt** 得到。不是从 Gateaux 方向导数存在直接推断 Fréchet differentiability：time/metric 的实际 ContDiffOn 加 U 开，先供给该 differentiability。

coordinate-CF form

`P_X=Σᵢⱼ XᵢXⱼ •cf i j`

的 actual map-valued derivative 是

`D_ZP=Σᵢⱼ(ZᵢXⱼ+XᵢZⱼ) •cf i j`，

其实际求值为 `dot(Z,V)dot(X,W)+dot(X,V)dot(Z,W)`。草稿给出真实 bounded bilinear form 值的 line derivative 和 fderiv，而非只在几个向量上拟定一组独立 jet。

由上述实际乘积、除法、log 链式法则得

```text
D_Z g(V,W)
 = 2A(P−A) w q(V,W)
   −(1+A²)[u(V)q(Z,W)+u(W)q(Z,V)]
   +2w u(V)u(W).
```

代码中的 `metricDerivative` 是这一透明计算式；随后 `g_apply_hasDerivAt_line`、`fderiv_g_apply` 将它证明为 actual g 的 actual derivative。它不是一个当作假设提供的 DG 字段。

q 对应 `dy·dy` 的精确后续接口可定义 actual `y(X)=X/sqrtR`，证明

`D_Vy=(V−u(V)X)/sqrtR`，因此 `dot(D_Vy,D_Wy)=q(V,W)`。

这需要 sqrtR 在 U 的实际 derivative 与 sqrtR²=R，且不需要把 R×S³ 当成一个 E4 chart。本轮 Γ proof 只使用已展开的 q 数值公式，不把尚未正式证明的 angular-map dictionary 当作额外假设。

## Koszul 配对与实际 Γ 的识别

所给 candidate 为

```text
Γ₀(V,W)
 = (H−1)[u(V)W+u(W)V]
   +[(1−2H)u(V)u(W)+(1+AP)q(V,W)]X.
```

直接用同一个实际 metric 计算其与 Z 的配对，利用 g(X,Z)=−u(Z) 和 A²(H−1)=A(P−A)，得到

```text
g(Γ₀(V,W),Z)
 = A(P−A)[u(V)q(W,Z)+u(W)q(V,Z)]
   +u(V)u(W)u(Z)
   −(1+AP)u(Z)q(V,W).
```

另一方面，actual `LorentzMetric.g_Γ` 的右侧是

`½[D_Vg(W,Z)+D_Wg(V,Z)−D_Zg(V,W)]`。

代入 actual Dg 后，同一 scalar expression 精确出现。最后对全部 Z 比较，用实际 Lorentz form 的 `IsLorentzian.injective` 得

`(metric a ha hpos).Γ X V W=Γ₀(V,W)`。

因此无需先把 Γ₀ 包装为 bounded bilinear map，更无需把它作为 connection 数据字段输入。输出是 constructed Levi-Civita Γ 的实际公式。最小前提为实际 a 的 C∞、a 正（基础 metric 的构造前提，亦保证 H 分母非零）、X∈实际U；没有 chronology、genericity、complete、compactness 或 N 假设。

内部解析检查：

* `Γ₀(X,X)=−X`，所以 radial time field 的 actual covariant acceleration候选是 `D_X X+Γ₀(X,X)=0`。
* `Γ₀(X,V)=(H−1)V−H u(V)X`；对 u(V)=0 为 `(H−1)V`，与 ambient angular coordinate vectors 随半径伸缩的单位因子一致。
* a 是任意正常数时 H=P=0，Γ₀=`−u(V)W−u(W)V+dot(V,W)X/R`，不依赖该常数。这与静态 product 中空间 constant rescaling 不改变 LC 的直接计算一致。
* `(1+AP)` 中的1是实际 ambient angular geometry 所需项，不能无声删掉；q 已含 R 的尺度，不应额外再除一次 R。

以上为普通解析核对，**不是**这些 sanity identities 的新 Lean theorem 回执。

## 准确现有 Lean API 图

| 已读取接口 | 准确条件与用途 |
|---|---|
| `HasDerivAt.log`，Mathlib Log/Deriv:112 | `hf` 加 `f x≠0`；导数 `f′/f(x)`。本 U 的正 R 足够，注意 t 还有额外1/2 |
| `ContDiffOn.contDiffAt`，ContDiff/Defs:963 | `hf` 加 `U∈𝓝X`；由 `isOpen_domain.mem_nhds hz` 提供 |
| `ContDiffAt.differentiableAt`，:998 | 准确条件 n≠0；这里 n=∞，用 `by simp` |
| `HasDerivAt.fun_sum`，Deriv/Add:218 | 有限和，codomain 可为一般 normed space，故适用于 CLM 值 form |
| `HasDerivAt.smul_const`，Deriv/Mul:149 | scalar 实际导数乘固定 bounded form cf；无需 complete codomain 假设 |
| `PlaneWave.fderiv_eq_of_line`，PlaneWaveCurvature:76 | **先有 DifferentiableAt**，再由 actual line derivative识别该方向fderiv |
| `fderiv_apply₂`，LeviCivita:59 | 固定实际 V/W 后求 scalar derivative 与 actual bilinear-map-valued derivative一致 |
| `LorentzMetric.differentiableAt_g`，LeviCivita:85附近 | 只在 actual metric U 内提供 actual g differentiability |
| `LorentzMetric.g_Γ`，LeviCivita:108 | 配对顺序 `g(Γ(V,W),Z)`；actual Dg 的方向顺序 V/W/Z 如上 |
| `IsLorentzian.injective`，Lorentz:109 | 由 `∀Z,g(Γ,Z)=g(Γ₀,Z)` 识别向量；`Γ_symm` 已使用同 proof pattern |
| `LorentzMetric.Γ_unique`，LeviCivita:130 | 可选另一接口：候选CLM、torsion-free与actual metric-compatibility→唯一Γ；本草稿选择更省包装的逐点注入法 |

基础模块的 U 不是 univ；不能照搬 PlaneWave 的 `mem_univ`，必须传 `hz : X∈domain`。以后对 constructed Γ 求导时，Γ_eq 只在 U 成立，须用 U 开取得 actual neighborhood 的 `EventuallyEq` 再取 fderiv；不能从域内逐点等式直接宣称全 E4 函数恒等。

## 实施与保留义务

建议 root 在基础 metric/spacetime 的新有界回执后，按以下顺序正式加入：实际 R/time/warp/CF calculus →u/q derivative→actual Dg→candidate配对→actual Γ_eq。草稿所有 block 都尚未编译；可能需要修正的仅在新run实际出现后登记，不能预填通过。

后续 actual Riemann/Ricci 必须从刚识别的 constructed Γ 的实际坐标导数推导，保留 round-S³ 曲率项；actual affine radial/null curves、cosmic-time orientation/geodesic字典也须独立证明。没有从这里得到 H、all-maximal generic、N、双门筛选、same-component compact carrier、完整TL/null两族、负 L¹光线或有限端点结论。

原 [G2同一模型报告](SG_TIDAL_G2_MODEL_20261124.md) 的 Q/L buffers、Good实际Ricci开域、整轴和同一紧S³保留、all complete causal cosmic-time exhaustion、双门/near-null/negative-index全称估计，以及 G3/最终 V 全部仍 OPEN。新生产声明0、root导入0、编译命令0；本交付只为下一实际 LC 检查提供可核对代码和 lemma 图。
