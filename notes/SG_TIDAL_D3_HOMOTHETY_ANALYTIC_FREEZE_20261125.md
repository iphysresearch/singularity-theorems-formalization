# D3：常数正 homothety 的数学冻结候选

2026-11-25。这是 **数学试算与 Lean 接口准备**，不是已检查的新生产定理。只新增 notes/logs；没有运行 Lean、lake、scanner 或 validator。基线实际源码为 `2bc142b2f79eeaf37c9e21a325e07910a14e0e03`，当前 metadata HEAD 为 `24674a2d8f2c3db298f2a36943311c8e216ef5ef`。保留原 G1/G2/G3、ABV、旧 V 回执；新增 D3 及新最终 V 仍 OPEN。

## 1. 固定对象与参数顺序

令 `(X,g₀,T₀,I₀)` 为生产代码 `RadialWarp.G2Strict` 的**同一个**已验收实例：

- `X = ControlledTube.Gate.GateCarrier G2Strict.radius`，`radius` 从已证明的 `exists_gate_wholeLineMix` 一次选定；
- `g₀` 是 `G2Strict.spacetime` 的实际 chart metric，`T₀` 是其实际 timeField；
- `I₀ = {x : X | radiusSquare (x : E4)=1}`，为原完整嵌入 S³，含原 W=0 圆；
- `χ = G2Strict.cutoff`、`ω = G2Strict.frequency`，沿用原先先于 Jacobi 解、焦点及曲线所固定的截断和无量纲频率。

在**全部曲线量词之前**固定

\[
 J=(-1,1),\quad p_0=0,\quad \lambda_p=e^p,\quad
 g_p=\lambda_p^2g_0,\quad T_p=\lambda_p^{-1}T_0,\quad I_p=I_0.
\]

同一 carrier、topology、atlas、chart domains 与初始嵌入图均保留。`J` 非退化且 `0∈J`；`g_p` 的正缩放构造实际上对所有 `p∈ℝ` 都有效，选择 J 不依赖随后任何曲线。基准处 `λ₀=1`，metric/timeField 等于旧值；若 Lean 结构证明字段不发生定义相等，使用结构 extensional equality 或逐 field equality，不需要新时空 witness。参数 p 不是旧类时样例族的 momentum 参数；文档及源码建议把后者记为 `momentum`。

## 2. 最容易失败的全体单位类时测试线：精确对应

固定任意 `p∈J`，再取**任意**实际完整 future unit-timelike 仿射测地线 `γp:ℝ→X`。定义

\[
 \gamma_0(t)=\gamma_p(\lambda_pt).
\]

因为正 homothety 保持 Levi-Civita connection，`γ₀` 是 g₀ 的实际完整仿射测地线；其速度为 `λp γp′(λp t)`，且

\[
 g_0(\gamma_0',\gamma_0')
 =\lambda_p^2 g_0(\gamma_p',\gamma_p')=-1.
\]

`g_p(T_p,v)=λp g₀(T₀,v)`，所以 future 定向保持。该构造是所有完整单位测试线之间的双射；逆为 `γp(s)=γ₀(s/λp)`。它覆盖任意大 boost、任意近类光单位类时线，不从有限个样例或极限连续性推全称。

对旧全称 `WholeLineMix` 在 `γ₀` 上的两个可能分支分别处理。

**标量左支。** 设 `r₀(t)=Ric₀(γ₀′,γ₀′)`。对新线

\[
 r_p(s)=\lambda_p^{-2}r_0(s/\lambda_p).
\]

现成 `MatrixODE.PlateauAverageNonneg.comp_affine` / `plateauAverageNonneg_comp_affine_iff`，取 `a=λp⁻¹`、`b=0`，精确传递该分支。这个定理已处理所有 plateau 中心与任意 ε；不需要假设整线 Ricci 可积。

**矩阵右支。** 旧 witness 必须是原单位线上的实际 **full three-normal frame** `f₀:Fin 3→ℝ→E4`。定义

\[
 f_{p,i}(s)=\lambda_p^{-1}f_{0,i}(s/\lambda_p).
\]

三个场实际平行，且在 gp 下与 `γp′` 正交、相互正交归一。保留前两场形成原 `timelikeScreenTwoTidal` 主子块，得到

\[
 K_p(s)=\lambda_p^{-2}K_0(s/\lambda_p),\qquad
 M_p[\lambda_pa,\lambda_pb;\chi,\omega]
 =\lambda_p^{-1}M_0[a,b;\chi,\omega].
\]

同一个系数 c 保持严格负性。`χ` 与 ω 不变；**不得**把无量纲 ω 改成 `ω/λp`。不要在范数为 `−λ²` 的归一化中间线伪造 unit-timelike full frame。这里 full frame 先在原 g₀-unit 线上构造，再同时重标速度和三个法向场；沿用 `G2FrameCompletion` 的真实单位曲线策略。

所以任意新 unit-TL 测试线都获得 frozen N 的一个合法分支。不需要重新选择 gate radius，也不需要新的近类光支配估计。原 gate 的全部曲线定理在 g₀ 上先经实际双射应用，之后做精确代数传递。

## 3. 全部类光测试线

对任意新 future nonzero null 完整仿射线 γ，**同参数同 γ** 已是旧时空的一条适用测试线。Ricci contraction 不变。若旧 null frame 为 `(k=γ′,l₀,e₀)`，取

\[
 l_p=\lambda_p^{-2}l_0,\qquad e_{p,i}=\lambda_p^{-1}e_{0,i}.
\]

则 `gp(k,lp)=−1`，两个 screen 场正交归一、实际平行，且 `Kp=K₀`、`Mp=M₀`。因此标量左支和负矩阵右支都逐线传递。无需选择 null 起点尺度。若选择改变 affine 参数，也必须同步改变 l，不能只缩两个 screen。

该证明覆盖 frozen `WholeLineMix` 的**所有**完整 nonzero future null 测试线，不只 canonical negative line。初始分支始终是同一紧超曲面，因此 frozen `C2TidalHPInitial.boundaryBudget` 在这个分支为原定义的 `True`；这不删改未来/过去陷俘面或再会聚光锥分支的预算量词。

## 4. 实际几何与最大域

对任意 chart metric M，令 `Mc=c M`（`c>0`）。从实际定义证明：

1. `D(cg)=c Dg`；由 Levi-Civita compatibility/uniqueness 得 `Γc=Γ`。
2. 在真正 open-domain germ 上 `Γc=Γ`，**先**取 germ 的导数，再得实际 `(1,3)` Riemann 不变。不要仅从一个点的 Γ 相等推导 DΓ。
3. `Ric_c(v,w)=Ric₀(v,w)`，因为这里 Ricci 是实际 Riemann endomorphism 的 trace；没有逆 metric 参与该 trace。
4. `Rm_c=c Rm₀`；实际 HP genericity tensor 有三个 covariant-metric 因子，因此固定 v 时 `genTensor_c=c³ genTensor₀`。族中即 `λp⁶`。
5. 同一实际 `G:ℝ→X` 在同一实际 `D⊂ℝ` 上是测地线当且仅当旧时空中如此。最大性对 X 中**所有更大域延拓**量化，故相同 `(G,D)` 的最大性亦双向等价。D 的非空、开、连通性质原样保留；不令 `D=ℝ`。

因此连通、非空、四维及光滑结构来自同一 carrier/atlas；度规在 `(p,x)` 中联合光滑，`Tp=λp⁻¹T₀` 的实际所需连续性直接来自旧 timeField。这个具体模型的 `T₀(x)=x` 是 raw 线性场，沿初始嵌入图可另外证明光滑；不要把“任意 LorentzSpacetime 的 timeField”擅自升级为光滑。

原 chronology 由同一类时曲线集合推出；分段 C¹ 曲线的正则性不受 metric 常数缩放影响。可先证明 `Chron_p(x,y)↔Chron₀(x,y)`，再转 primary-curve chronology。原 all-maximal causal genericity 可用两条路线：genericity tensor 精确缩放；或复用 `c2_hpCausalGenericAntisym_of_ricci_neg`，因为 actual Good region 对所有非零 causal v 的 Ricci 严格负性在 gp 中保持。第二条路线直接针对新度规的实际全部最大线，无新增全局 witness。

I 的原嵌入图、chart overlap、载体 image、compact/closed/nonempty 不变；切向正定式乘 `λp²>0`，得到同一 I 的新 `C2EmbeddedCompactSpacelikeHypersurface`。原 smooth patch 谓词同样逐字段传递。因此原 `HFixed` 和所需 C² primary hypotheses 都在同一 `(Sp,Ip)` 成立。

## 5. 一个实际变化的内禀量：初始曲面的单位法向 Ricci

不能只说 `gp≠gq` 或固定坐标矩阵变化。下面给出 **数据对 `(Sp,Ip)`** 的坐标不变量，并明确排除的等价类型。

现有实际源码链为：

\[
 \texttt{metric\_unitSlice\_germ}\Rightarrow
 \texttt{metric\_unitSlice\_ricci\_eq}\Rightarrow
 \operatorname{Ric}_0(V,W)=6Q_x(V,W)-12U_x(V)U_x(W)
 \quad(x\in I).
\]

`collarWarp_unitSlice_jets` 给 `a(0)=1,a′(0)=0,a″(0)=4`，`radialU_self` 给 `U_x(x)=1`，`angularQ_radial` 给 `Q_x(x,V)=0`，故

\[
 g_0(x,x)=-1,\qquad \operatorname{Ric}_0(x,x)=-12.
\]

在实际同一曲面图上，`rawGraph_radialU_fderiv_eq_zero` / `RestrictedSlice.graph_val_radialU_fderiv` 证明所有切向 `w` 满足 `U_x(w)=0`。又 `g₀(x,w)=−U_x(w)`；故 `x` 正是 I 的 future unit normal。gp 的 future unit normal 为

\[
 \nu_p(x)=\lambda_p^{-1}x,\qquad
 \operatorname{Ric}_p(\nu_p,\nu_p)=-12e^{-2p}
 \quad\text{对所有 }x\in I.
\]

它在 I 上为一个常值，所以无需 compact maximum 或 supremum API；νp 的唯一性来自 spacelike 3-plane 的一维 timelike 正交补及 future 选择。每个实际图上的正则性来自 raw 图光滑和常数缩放。

函数 `p↦−12 exp(−2p)` 严格递增（`p<q⇒−2q<−2p`，exp 严格递增，再乘负数），因此参数可由该常值恢复。任意保持 time orientation 且把 `Ip` 映到 `Iq` 的 spacetime isometry 必须把唯一 future unit normal映到对应法向，并保持 Ricci；于是 p=q。这排除数据对 `(Sp,Ip)` 的常值族、参数改名及纯坐标 pullback。

**精确范围：** 这证明带规定初始载体的数据对非等距；没有声称忘掉 I 后的任意 ambient homothety isometry 都已排除。合同允许在规定初始数据上给出仿射/几何可观测量；公共 family theorem 必须保留这个 I。若另要证明不带 I 的 ambient 非等距，那是额外命题，当前不据此扩张主张。

## 6. 同一成员的完整负 Ricci 测试线与归一化

令 `γ₀ = G2Strict.negativeNullLine`，选择

\[
 \gamma_p(s)=\gamma_0(s/\lambda_p),\quad
 E_{p,i}(s)=\lambda_p^{-1}E_{0,i}(s/\lambda_p),\quad
 l_p(s)=\lambda_p^{-1}l_0(s/\lambda_p).
\]

这次 k、l、screen 都缩 `λp⁻¹`，因为同时重标了参数；与第 3 节**同参数**的 `lp=λp⁻²l₀` 不混用。实际归一化满足

\[
 -g_p(T_p,\gamma_p')=-g_0(T_0,\gamma_0')\circ(s/\lambda_p).
\]

所以保持由实际时间场测量的 null energy scale。该 line 在同一 X 中真实完整、非零 future-null，且实际最大域仍 univ（完整线本身不能延拓到更大实参数集合）。

\[
 \rho_p(s)=\lambda_p^{-2}\rho_0(s/\lambda_p),\qquad
 \int_{\mathbb R}\rho_p=\lambda_p^{-1}\int_{\mathbb R}\rho_0<0.
\]

L¹ 由非零线性变量替换证明；先证 integrable，再使用总积分公式。用 `G2Strict.negativeNullLine_ricci_integrable` 和同线 `...totalRicci_negative`；不能把 G1 plane-wave Ricci 数据移给这里。新预定矩阵在 `[9λp,(pulseLength+11)λp]` 上恰为 `λp⁻¹` 乘旧实际矩阵，仍由同一 `rotatingSixCoefficients` 给负证书。调用一般实际矩阵判据重建新线上的 Jacobi 共轭点，或用实际 Jacobi/affine/homothety 对应；不是仅命名一个新 numerical K。

¬NewFixed 的证明继续使用这一**同线**负 L¹ 总积分与原 ALL-start/both-directions half-average 条件。若两个 half integrals 在每个起点均非负，其在起点 0 之和给非负总积分，矛盾。完整类时非空另从旧 actual complete TL family 经 `s↦s/λp` 取实际 gp-unit witness；不把完整负 null line 当类时 witness。

## 7. 若需要的一致估计；哪些不需要

主全称 N 传递使用精确对应，无需对任意线积分取极限。对选定负线可以另证实用的一致界。`p∈J` 给 `e⁻¹<λp<e`，所以

\[
 \int_{|s|>R}|\rho_p(s)|
 =\lambda_p^{-1}\int_{|t|>R/\lambda_p}|\rho_0(t)|
 \le e\int_{|t|>R/e}|\rho_0(t)|\longrightarrow0.
\]

这提供区间族的一致 L¹ 尾界（若用于积分随 p 连续的证明，必须实际写变量替换及集合包含引理）。总积分和同固定系数 quadratic 的值均为 `e⁻p` 乘旧严格负值，因而有一致严格负裕量，例如旧值 Q₀<0 时 `Qp<e⁻¹Q₀<0`。没有把“连续”当作所有参数成立的替代论证。

## 8. 公开族结论及端点消费者建议

建议公开固定 `parameterDomain : Set ℝ := Ioo (-1) 1`、`baseParameter := 0`、`lengthScale p := exp p`、`spacetime p`、`embeddedInitial p`、`initial p`、`negativeNullLine p`。主结论应为透明合取定理，而不是把 H/N/negative/conjugate/endpoints 藏入 family structure 字段。所有数学证明完成后主定理形状为：

\[
 \forall p\in J,\quad H(S_p)\land N(S_p,I_p,\chi,\omega)
 \land \mathrm{NonemptyTL}(S_p)\land\mathrm{NonemptyNL}(S_p)
 \land \rho_p\in L^1\land\int\rho_p<0\land\mathrm{NegSix}(\gamma_p)
 \land\mathrm{ActualConjugate}(\gamma_p)\land\neg\mathrm{NewFixed}(S_p).
\]

另给 `finite_actual_affine_endpoint (p) (hp:p∈J)`，实际调用 `c2_tidalHP_finiteAffineEndpoint (initial p)`。输出新成员中的**实际最大** `G,D`，所有 D 中参数的非零 future-causal 速度，以及 finite T：

\[
 (\operatorname{IsLUB}(D,T)\land\forall t\in D,\ t<T)
 \quad\lor\quad
 (\operatorname{IsGLB}(D,T)\land\forall t\in D,\ T<t).
\]

不得把结论改成必然未来端、必然类光、D=ℝ、metric inextendibility 或 Einstein equation 解。这个不完备 `(G,D)` 和上节完整的 `γp` 必须使用不同 binder 和 theorem 名；两者同属 Sp，但不声称是同一条线。

只 `import SingularityLab` 的消费者须至少包含：(1) 任意 p∈J 调用透明主合取；(2) 同 p 调一般总定理提取 actual maximal G/D/end；(3) 基准 equality；(4) `p≠q` 的 normal-Ric invariant separation；(5) 同线 L¹/negative/M/conjugate。root 的 VALUE dependency audit 应证明消费者调用 family→frozen N / primary core，且 G2 数据没有走 G1 plane wave。

## 9. 尚未验收的最小义务与 promotion 层次

首选 homothety 没有发现数学失败谓词；不触发另换候选义务。但以下新 Lean 义务**全部仍未检查**，D3 不能因此标 COMPLETE。

1. `MetricHomothety`：实际 smooth metric 构造、Γ germ、Riem/Ricci/HP tensor scaling、同 G/D geodesic/maximal iff。已有 notes-only 无占位 proof draft。
2. `SpacetimeHomothety`：chart/timeField 构造、future cones、actual geodesic/maximal iff。已有 notes-only 无占位 proof draft。
3. C² lowering compatibility 与 actual parallel/null/full-TL frames，包含同参数 null 的 l 因子及仿射 pullback 的所有字面 preimage domains。
4. frozen `WholeLineMix` 的两个 ALL 曲线分支传递；scalar left branch、full3 TL right branch、full null frame right branch必须分别 proof。不可把旧右支推断为所有线都走右支。
5. 同 I 的 actual smooth/C² embedded hypersurface、原 H/primary chronology/all-maximal genericity。每个定义展开须保留原量词。
6. 同一负测试线的 L¹、精确积分、负矩阵、实际共轭点、¬New；类时/类光族分别非空。
7. actual unitnormal/normal-Ric 恒值、normal 唯一性及参数分离定理。若不形式化 full isometry API，至少公开“任何保持实际 metric/Ricci 与初始载体法向的数据等价蕴含 p=q”的实质代数消费者，不能只打印两个数。
8. 生产根导出、仅根消费者、真实 types/axioms/VALUE 路径，及所有新数学完成后的**新最终 V**。旧正式 V 不能验证这些新增代码。

## 10. 实际已读依赖与现有 API

| 角色 | 已存在的实际声明或模块 | 本候选使用方式 |
|---|---|---|
| 固定原实例 | `RadialWarpG2StrictInstance.lean` 全文 | 同 carrier/radius/I/χ/ω；不再 choose 新 gate |
| 实际 Γ 构造 | `LorentzMetric.Γ_unique`, `compat`, `g_Γ` | 正常数缩放后实际 connection 唯一性 |
| 实际 Riem/Ricci | `Curvature.lean`: `riem`, `riemOp`, `ricci` | 先 Γ germ 后导数；trace 不变 |
| genericity | `ClassicalFocusing.lean`: `genTensor`, `IsGenericVec`; `C2RicciGenericCurves` | c³ tensor 或 actual negative-Ricci route |
| 实际 N | `C2WholeLineMix.lean`: `NegSixTimelike`, `NegSixNull`, `WholeLineMix` | 原 full3 / full null frames 与 scalar OR |
| 类时 full3 | `G2FrameCompletion.complete_unit_timelike_preserving_two` | 原单位曲线上补全后缩放 |
| 正仿射矩阵 | `C2SixAffineInvariant`, `G2FrameCompletion.six_matrix_normalized` | 同 χ/ω/c；精确正数因子 |
| 标量 affine | `PlateauAverageNonneg.comp_affine`, `plateauAverageNonneg_comp_affine_iff` | unit-TL 对应的 scalar left branch |
| 平行/仿射域 | `C2AffineCovariant`, `C2AffineNullFrame`, `C2AffineMaximalDomain` | 原 D 的实际 preimage；l 正确缩放 |
| 同初始载体 | `Gate.gateEmbeddedUnitSlice`, `RestrictedSlice.embeddedUnitSlice` | 原图/embedding/compact/closed/nonempty复用 |
| 法向性 | `rawGraph_radialU_fderiv_eq_zero`, `RestrictedSlice.graph_val_radialU_fderiv` | 实际 tangent map，不用假定法向 |
| exact Ric-normal | `metric_unitSlice_ricci_eq`, `collarMetric_ricci_unitSlice`, `radialU_self`, `angularQ_radial` | 实际 −12，缩放 −12 exp(−2p) |
| H 桥接 | `RadialWarpSmoothHBridge.lean`, `Gate.gateSpacetime_HFixed` | 同 smooth/C² 及 same I |
| 负测试线 | `G2Strict.negativeNullLine_*` | 本线精确 affine/metric 缩放 |
| 真实端点 | `c2_tidalHP_finiteAffineEndpoint` | 所有新 hypotheses 证明后实际调用 |

本稿不构成独立复核，也不声称外部同行评审。无新增 Lean 命令/退出码；两份 Lean 文本仅可供唯一 compiler 顺序 promotion 后检查。
