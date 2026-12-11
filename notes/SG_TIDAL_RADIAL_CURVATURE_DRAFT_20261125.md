# 径向 warp 的实际 Riemann / Ricci：接续草稿

2026-11-25 +08。**解析推导；Lean 草稿 NOT COMPILED / NOT IMPORTED。G1 PARTIAL；G2/G3/最终 V OPEN。** 本交付没有运行 Lean/lake/validator，没有修改生产/root/audit/scripts/HEAD。读时生产 HEAD 为 Stage9 checkpoint `6146daaeed3af62b2ba0913844e98d96274f3dd8`。父代理正在独占编译 Stage10；其回执不用于本份尚未编译的曲率草稿。

代码候选为 `notes/SG_TIDAL_RADIAL_CURVATURE_20261125.lean.txt`，193行。它给出实际连接导数、完整 Riemann 和实际 trace Ricci 的定义/定理候选与证明尝试，**没有 axiom、sorry、外供 Γ/Ric/Jacobi/provider**。尚未宣称其 elaboration、tactic 或 import 已通过。精确源/草稿 SHA 见 `logs/tidal_radial_curvature_readback_20261125.json`。

## 1. 冻结符号及实际曲率方向

对同一实际穿孔域 U={R>0}，R=ΣXᵢ²、t=logR/2，记

- A=a(t)>0，p=a′(t)，b=a″(t)，H=p/A，Acc=b/A；
- u(V)=dot(X,V)/R=dt(V)，q(V,W)=dot(V,W)/R−u(V)u(W)；
- h(V,W)=A²q(V,W)，g=h−u⊗u，T=X，u(T)=1、q(T,·)=0；
- S(V)=V−u(V)X，实际空间投影。

这里 u 是 **dt**，不是早先双潮汐管中的类光 coframe θ⁺。仍使用现有 E4 的 Pi norm；R 是显式平方和，没有另设内积范数实例。

`Geometry/Curvature.lean:52` 的实际定义是

`R(V,W)Z=D_VΓ(W,Z)−D_WΓ(V,Z)+Γ(V,Γ(W,Z))−Γ(W,Γ(V,Z))`。

`:114–131` 定义 `riemOp X W Z : V↦R(V,W)Z` 并取 `LinearMap.trace ℝ E4` 得 actual Ricci。**变化槽是第一槽，trace 是实际 endomorphism 的普通 trace，无额外 Lorentz 符号权重或独立 Ricci 函数字段。** C2Defs 的对应定义同式。

## 2. DΓ 的明确有限公式

已给的实际连接目标为

`Γ(V,W)=(H−1)(u(V)W+u(W)V)+[(1−2H)u(V)u(W)+(1+Ap)q(V,W)]X`。

为便于代码复用，定义

`du(Z,V)=q(Z,V)−u(Z)u(V)`，

`dq(Z,V,W)=−2u(Z)q(V,W)−u(V)q(Z,W)−u(W)q(Z,V)`，

`dH=Acc−H²`。

真实 profile 导数是 D_Zp=b u(Z)、D_ZH=(Acc−H²)u(Z)、D_Z(1+Ap)=(p²+Ab)u(Z)。实际方向导数为

```text
D_ZΓ(V,W)
 = dH u(Z)[u(V)W+u(W)V]
 + (H−1)[du(Z,V)W+du(Z,W)V]
 + {−2 dH u(Z)u(V)u(W)
    +(1−2H)[du(Z,V)u(W)+u(V)du(Z,W)]
    +(p²+Ab)u(Z)q(V,W)+(1+Ap)dq(Z,V,W)} X
 + [(1−2H)u(V)u(W)+(1+Ap)q(V,W)] Z.
```

最后一行是对 **移动的 X** 求导。漏掉它会错误丢掉单位 S³ 的空间曲率常数 1。

可复用精确 API：`PlaneWave.differentiable_deriv_q ha` 提供真实 deriv a 可微；与已证 `cosmicTime_hasDerivAt_line` 复合得到 p 的线导数。`HasDerivAt.div` 加 A≠0 得 H′。u/q 的真实线导数来自 `RadialWarpDerivatives`。

`Gam_hasDerivAt_line` 先计算实际表达式的线导数。随后只在 `line⁻¹ U∈𝓝0` 上使用 `Γ_eq`：U 开且 line 连续给 eventual equality；`HasDerivAt.congr_of_eventuallyEq` 转到 actual Γ，`LorentzMetric.differentiableAt_Γ` 与 `fderiv_apply₂`、`PlaneWave.fderiv_eq_of_line` 转成 actual fderiv。**不得在全 E4 rewrite Γ=Gam，再对被排除的原点求导。**

两个消去嵌套 ΓΓ 的有限代数恒等式：

`u(Γ(V,W))=−u(V)u(W)+(1+Ap)q(V,W)`，

`q(Γ(V,W),Z)=(H−1)[u(V)q(W,Z)+u(W)q(V,Z)]`。

它们只需 R>0 和 u/q 线性、u(X)=1、q(X,·)=0，不需把 Γ 作为输入字段。

## 3. 完整 ambient Riemann 公式

令 D=1+p²，则

```text
R(V,W)Z
 = [D q(W,Z)−Acc u(W)u(Z)] V
 − [D q(V,Z)−Acc u(V)u(Z)] W
 + (Ab−D)[u(V)q(W,Z)−u(W)q(V,Z)] X.
```

等价投影式：

```text
R(V,W)Z
 = B [h(W,Z)S(V)−h(V,Z)S(W)]
 + Acc {u(Z)[u(V)S(W)−u(W)S(V)]
        +[u(V)h(W,Z)−u(W)h(V,Z)]X},
B=(1+p²)/A².
```

符号检查：`R(V,T)T=−Acc S(V)`；空间切向 E,F,Z 的 Riemann 为 `B[h(F,Z)E−h(E,Z)F]`。a=1 时是静态 R×单位 S³，空间曲率为 +1，而含 T 的曲率为 0。不是把平直空间误当作本模型 a=1 尾部。

本次另写一个 **纯 Python Fraction 的形式多项式展开**，仅以 aa=A²、H、Acc 和独立 u/q 符号比较 DΓ−DΓ+ΓΓ−ΓΓ 与上式；四个形式向量系数残差均为零，两个 u/q Γ 消去残差也为零。程序与输出是 `logs/tidal_radial_curvature_polynomial_check_20261125.py/.json`。它没有验证 Frechet 导数、actual Γ 的识别或 Lean 公理；只是可复现的有限代数核对，不能替代实际 Lean 曲率定理。

草稿的全坐标 `simp/field_simp/ring` 是一种候选证明尝试。若展开过大，先增加 u/q 的 add/smul lemmas，再用上述两个收缩式消去嵌套 Γ，会比一次展开全部坐标更稳定。草稿尚未运行，相关 tactic 顺序必须由主侧实际编译决定。

## 4. 从实际 riemOp 到实际 Ricci

定义实际 bounded forms

`radialUForm=R⁻¹ • euclideanForm X`，

`angularRightForm(Z)=R⁻¹ • euclideanForm Z − u(Z) • radialUForm`。

它们作用于 V 分别为 u(V)、q(V,Z)。由 Riemann 公式，actual riemOp 是以下 endomorphism：

```text
[D q(W,Z)−Acc u(W)u(Z)] id
 − [D q(·,Z)−Acc u(Z)u(·)].smulRight W
 + (Ab−D)[q(W,Z)u(·)−u(W)q(·,Z)].smulRight X.
```

准确 mathlib API：

- `LinearMap.smulRight f X V = f V • X`（End.lean:316）；
- `LinearMap.trace_smulRight f X = f X`（Trace.lean:272）；
- `LinearMap.trace_id ℝ E4 = finrank ℝ E4`（Trace.lean:199）；
- `Minkowski.finrank_E4=4`（Minkowski.lean:88）；
- trace 自身是线性映射，使用通用 `map_add/map_sub/map_smul`。

先 `ext V` 识别 **actual** riemOp，而不是直接给一个点态 scalar 公式命名 Ricci。其 trace 为

`4[Dq−Acc uWuZ]−[Dq−Acc uWuZ]+(Ab−D)[q·1−uW·0]`，故

**`Ric(W,Z)=(Ab+2(1+p²))q(W,Z)−3Acc u(W)u(Z)`**。

等价为 `Ric=(Acc+2B)h−3Acc u⊗u`。特别 `Ric(T,T)=−3Acc`，null k 满足 `Ric(k,k)=2(B−Acc)u(k)²`。

备用路径是现有 `PlaneWave.ricci_eq` 与 `BrinkmannWave.ricci_eq` 的 `LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin4))`，沿四个真实坐标对角项求和；不需要引入 signature 权重。

## 5. 与 G2 collar / affine 尺度相容

取实际单位空间方向 E1、屏幕 E2,E3，U=(T+E1)/sqrt2、V=(T−E1)/sqrt2，du=θ⁺、dv=θ⁻（这两个才是 null coframe），c=B−Acc，则

- unit U 的 screen K 为 c I/2；
- Ric(U,U)=Ric(V,V)=c；Ric(U,V)=−2Acc−B；
- Ric(Ei,Ej)=(Acc+2B)δij。

G2 原中心线的实际 affine k=U/A，故 **K_affine=c I/(2A²)**，α=du(k)=1/A。若双管 Q 的单位-U 增量是 Q，则目标 affine K 满足 `Ktarget=(cI/2+Q)/A²`，因此 **Q*=A²Ktarget−cI/2** 的尺度正确。不能直接把 unit-U K 当成 affine K。

在已固定内 collar（t²≤1/16），a=sqrt(1+4t²)，所以

`Acc=4/(1+4t²)²`，`B=(1+20t²)/(1+4t²)²`，

`c=(20t²−3)/(1+4t²)²≤−28/25`，`Acc+2B>0`。

若非零 causal W 满足 g(W,W)≤0，则 h(W,W)≤u(W)² 且 u(W)≠0（否则与实际 T⊥正定矛盾），从而

**`Ric(W,W)≤2c u(W)²≤−56/25·u(W)²<0`**。

这是整个同一 S³ collar 的严格 Ricci 锥上负性解析估计，未使用仅轴结论。仍须先通过 actual Ricci 定理，再把 profile 的实际二阶导数、局部相等和 causal 类型桥形式化，才能成为 Good 开域保留整个 compact carrier 的生产输入。本报告没有声称该项 Lean 已闭。

## 6. bare 背景不能冒充最终 G2

Stage9/10 实际对象仍只有 g0。其完整径向 unit-TL 族为 γ(s)=exp(s)y，R(y)=1，实际 cosmic time=s、速度 T=γ。Γ(T,T)=−T 抵消 γ″=T；主侧正在独立验证同 Carrier 的实际最大 univ 版本。

对 dot(y,vi)=0 且 dot(vi,vj)=δij，实际平行 unit normal 是 Ei(s)=exp(s)/a(s)·vi，潮汐矩阵为 **−Acc I₃**。对任意 smooth compact f（或端点为0的有限段），逐分量 Picone 恒等式给

`∫(|f′|²+Acc |f|²)=∫a² |(f/a)′|²≥0`。

因此 bare 背景沿此完整 TL 没有有限负 normal index，不能靠“有紧 S³”自动满足新矩阵选项。对具体 nonconstant collar warp，H=a′/a 为 compact support，`∫Ric(T,T)=−3∫(H′+H²)=−3∫H²<0`，是另一个准确解析诊断。这里尚未映射任何旧平均定义的全部权重/量词，不把该总积分诊断直接重命名为已证 ¬NewFixed。

这说明后续 Q/L perturbation、Good 限制、双门和全部 double-complete 初始数据筛选都有实质数学作用。Stage10 的 chronology 或实际完整 TL 非空也不能单独解决 H/N 全称条件。

## 7. 仍开放的生产证明链

实际连接通过后，应依次新增：actual profile 二阶导数 → actual DΓ → actual Riemann 全式 → actual trace Ricci → 同一 carrier/spacetime 字典 → actual collar 锥上严格负与 Good 开性。然后才是双管 Q/L 的实际曲率、metric 缓冲估计、samecomponent/compact embedding、双门全线筛选、真实完整测试族、全部最大因果线 genericity 和完整 TL/null 的 N。实际最大域 D 不能被任何轴线 univ 特例替换。

本曲率草稿不供应 global core、all-conjugacy、focal 或 endpoint 字段。N 的 TL 三维/二维可嵌负场、surface shape Robin、cone 全部 generators 与原量词仍依原独立报告保持 OPEN；最终 V 仅在全部数学与同源码提交条件满足后执行。
