# D2：同一 G2 中非紧 Cauchy 输入的紧性障碍

2026-11-26。**普通数学证明已给出；新增 Lean 文本全部 NOT COMPILED。** 不改 production/root/audit/scripts/HEAD，不跑 Lean/lake/scanner/validator。本稿不把条件拓扑 leaf 当作实际 Cauchy 几何定理已经验收。

## 1. 首先保留一个实际定义差异

现有 `C2Q3Spec.C2CauchySurface Sigma` 逐条量化的是实际 **maximal causal geodesics**：

```
∀ G D, IsMaximalSpacetimeGeodesic G D →
  (∀ t∈D, C2ConeAt (G t) (vel G t)) → ∃! t, t∈D ∧ G t∈Sigma.
```

它没有直接量化任意不可延拓类时曲线。`C2Q4CauchyProjectionData` 的 `meet` 又是已公开标明不能寻找为无条件实际 witness 的 double-meet 输入；该文件包含 2026-11-24 的语义更正。两者都不能充作本稿的流投影证明。

新增 notes-only 定义 `IsInextendiblePWCurveOn K γ D` 保留任意实际非空、开、连通参数域 D，要求每个闭子段 `[a,b]⊂D` 为实际有限 piecewise C¹ K 曲线，并在 ordered subtype D 的 `atBot`、`atTop` 两端均无 X 中端点。定义 `CauchyForInextendibleTimelike` 对**所有**这样的 future timelike 曲线要求参数唯一交点。另有 stronger all-causal exactly-once 版本及其到 timelike 版本的显式类包含证明。

这个 timelike 谓词是文献标准 Cauchy 假设所需的必要部分；不声称它已与旧 geodesic-only 谓词等价。原文若用全部不可延拓 causal 曲线的定义，先消费已写的 causal→timelike 包含即可。若要沿旧 Q3 接口走，缺的是一个实际 equivalence/implication theorem，不能借名字替代。

## 2. 一般光滑几何命题及其精确范围

**命题。** 连通、时间定向的光滑时空含一个非空、紧、嵌入、无边的类空超曲面 I。如果 Sigma 是满足上述全部不可延拓类时曲线 exactly-once 条件的 Cauchy 集，则 Sigma 紧。

常规证明取一个完整光滑 future timelike vector field，沿其流投影。任意类空 I 与流横截，故 `π|I` 局部同胚；连续投影 `π:M→Sigma` 为满射，从而 Sigma 连通；`π(I)` 非空、open、compact，Hausdorff 中又 closed，所以它等于连通的 Sigma，故 Sigma 紧。I **不需要预设全局 achronal 或 Cauchy**；投影也不预设单射。一般情形中的完整 timelike vector-field existence/flow-box 是需要实际证明的步骤。

项目中现有 flow API 是局部 geodesic **phase** flow（`C2FlowDefs.IsC1PhaseFlow`、`C2PhaseFlow.exists_localPhaseFlow`、`Analysis.exists_c1_flow`），不是这种全局 timelike vector-field 流。没有找到一般 complete timelike flow 或 timelike-flow Cauchy projection 的已证 API。因此不能声称一般版本已经 Lean 闭合。

对本轮同一个实际 G2，可避免补整个一般库。

## 3. 同一实际 G2 的显式最大类时轨道

取原已验收

\[
 X=\texttt{G2Strict.Carrier}\subset\mathbb R^4\setminus\{0\},\quad
 U=\texttt{Gate.carrierSet radius},\quad
 I=\{x\in X:R(x)=1\},
\]

其中 `R(x)=Σ xᵢ²`，实际 E4 原有 norm 是 sup norm；本论证不把它误认成 Euclidean norm。实际 time field 是 `T(x)=x`，且实际受控 metric 在整个 U 上已证明 `g(T,T)<0`。

对每个 x，使用 raw 解

\[
 F(t,x)=e^t x,\quad A_x=\{t:F(t,x)\in U\},\quad
 D_x=\text{A_x 内含 0 的连通分支}.
\]

`A_x`、`D_x` 开，`D_x` 是含 0 的非空实际 interval。只在 `D_x` 上声明 `γ_x(t)=F(t,x)`。其 raw 导数恰为自身，故实际 preferred-chart 速度为 `T(γ_x(t))`；由已证的 actual timeField timelike 性，整条轨道是 future timelike。它一般**不是受控 G2 metric 的仿射测地线**；没有使用背景 radial geodesic 定理偷换度规。

不要令 `D_x=ℝ`。raw radial 解可以在有限时间撞到 gate 删除的切片；实际参数域必须保留为上述连通分支。也不需要把轨道强行重参数化到整个 ℝ。

### 3.1 两端不可延拓性的统一证明

实际 cosmic time 在 X 上连续，且

\[
 \tau(F(t,x))=\tau(x)+t,
 \qquad \tau(z)=\tfrac12\log R(z).
\]

设 `γ_x|D_x` 在 subtype `atTop` 趋于 `p∈X`。则 t 趋于有限数 `b=τ(p)−τ(x)`。单调 inclusion `D_x↪ℝ` 的极限给 `IsLUB D_x b`；也给 `b∈closure D_x`。raw exp 的连续性及极限唯一性给 `F(b,x)=p`，故 `b∈A_x`。

`insert b D_x` 位于 `closure D_x`，因此仍连通；它含 0 且包含于 A_x，按 connected-component 最大性包含于 D_x。因此 b∈D_x。D_x 开，便有大于 b 的 D_x 点，与 IsLUB 矛盾。过去端完全对偶，用 IsGLB 和较小点。该证明同时覆盖有限域端和无穷域端；不需要另外断言 raw norm→∞。

这正是 RAW_ORBIT_DRAFT 中 `mem_dom_of_mem_closure_and_times`、`no_future_end`、`no_past_end` 的完整 proof 尝试。基础微分/C¹/finite-PW 也在同稿中明确证明。

## 4. 标准 Cauchy 条件推出 achronality

给定实际有限 future timelike PW 曲线 `c:[a,b]→X`，其两端是 x、y。将 x 的最大 raw 轨道的过去半边平移接到 a，将 y 的最大 raw 轨道的未来半边平移接到 b，中间保留 c。

实际参数域为

\[
 D=\{t<a:t-a\in D_x\}\cup[a,b]\cup\{t>b:t-b\in D_y\}.
\]

0 是两条 raw 域的内点，所以 D 在两个接缝处开；整个 D 开、连通、非空。延拓函数在接缝取 x、y，故每个闭子段可以在 a、b 处分成有限 PW 曲线并拼接。过去端与平移的 x-orbit 一致，未来端与平移的 y-orbit 一致；两端无端点由第 3.1 节继承。这里允许 PW 的接缝，**不声称拼接后导数连续**。

若 x,y∈Sigma，标准 Cauchy exactly-once 会同时选到 a、b 两个不同参数，矛盾。因此对所有 x,y∈Sigma 都有 `¬Chron(x,y)`，包括 x=y。这一步使用全部不可延拓 timelike 曲线，不能从“只查 raw orbit 的唯一交点”推出。

## 5. 实际投影的构造、轨道相容与连续性

标准 Cauchy 假设作用于第 3 节实际 `γ_x,D_x`，产生唯一

\[
 h(x)\in D_x,\qquad \gamma_x(h(x))\in\Sigma.
\]

**定义** `π(x)=γ_x(h(x))`。h 和 π 通过这个已证明适用的 unique-existence 作 Classical.choose，而不是任何 projection/provider 结构字段。

若 x∈Sigma，0 本来就是合法交点，唯一性给 `h(x)=0`、`π(x)=x`。故 π 的满射性由 retraction 恒等式实际推出，不作为输入。

### 5.1 同一实际最大轨道的平移

若 u∈D_x，令 y=F(u,x)。则

\[
 A_y=A_x-u,\quad D_y=D_x-u,\quad
 F(t,y)=F(t+u,x).
\]

证明 D 的恒等式必须保留 component：translation 把 `D_y` 映成 A_x 内含 u 的 component；u∈D_x，故这个 component 恰为 D_x。反向用 inverse translation。不能因为两个点在同一条**raw** radial 射线上，就越过被 gate 删除的时间点合并两个 component。

于是 unique-hit 给

\[
 h(y)=h(x)-u,\qquad\pi(y)=\pi(x).
\]

### 5.2 局部共同定义域

若紧连通时间段 K 含 0 且 `K⊂D_x`，joint raw map F 连续、U 开。对紧集 `K×{x}` 应用 tube lemma，得到 x 的开邻域 V，使对每个 y∈V，整段 K 都在 A_y 中。K 连通且含 0，故 `K⊂D_y`。这给实际 partial-flow domain 的开性；不假设 uniform global domain。

### 5.3 hit-time 连续

固定 x，令 h=h(x)、s=π(x)。取足够小 ε>0，使 h±ε∈D_x。轨道给

\[
 F(h-\varepsilon,x)\ll s\ll F(h+\varepsilon,x).
\]

原 actual chronology 的 openness（项目 `chron_open`、`isOpen_chronPast/Future`）及第 5.2 节给 x 的一个邻域，使所有近邻 y 在这两时间的轨道点仍满足

\[
 F(h-\varepsilon,y)\ll s\ll F(h+\varepsilon,y).
\]

若 h(y)≤h−ε，轨道上从 π(y) 到左括点的类时关系（相等端点允许用括点到 s 的那段）推出 `π(y)≪s`，违反 Sigma achronal。若 h(y)≥h+ε，同理推出 `s≪π(y)`。因此 `|h(y)−h(x)|<ε`，即 h 连续。joint raw map 连续给 π:X→Sigma 连续。

这里 ε 最初取足够小；任意指定容差可先取其更小值。没有用“Sigma 已光滑”或“projection 已连续”作输入。

## 6. 同一真实 I 上的局部同胚：显式 polar 代替 IFT

在 punctured raw carrier 中定义

\[
 P(z)=(\tau(z),n(z)),\qquad n(z)=e^{-\tau(z)}z,\quad R(n(z))=1.
\]

显式逆为 `(t,u)↦eᵗu`。该 homeomorphism 的完整 notes-only Lean 构造在 RADIAL_POLAR_DRAFT 中；同一实际 gate U 的像是 `ℝ×S³` 中的 open 域 Ω，且含整个 `{0}×S³`。raw flow 在这些坐标中就是固定 u 的时间平移，实际最大域是该竖直线内含起点的 Ω-component。

对 I 中任意相对开片 W，每个 w∈W 都有小 open tube `(-δ,δ)×W'⊂Ω`，其中 W'⊂W 是 w 的相对开邻域。该 tube 内的点与 W' 在**同一实际 component**，故 π 的像等于 π(W')。

π:X→Sigma 是 retraction，所以是 quotient map（因 π 连续且 inclusion 连续，或直接 `V=Sigma∩π⁻¹(V)`）。任意 ambient open O 的 orbit saturation

\[
 \pi^{-1}(\pi(O))
\]

是实际 partial-flow open homeomorphisms `F_t` 的像的并，故开。由 quotient 性，π(O) 在 Sigma 中开。所以 π(W')=π(tube) 开，得到 `π|I` 开。

它还实际上单射：若 z,w∈I 且 π(z)=π(w)，取 raw 等式 `e^{h(z)}z=e^{h(w)}w`，对 radiusSquare 取值给 `e^{2h(z)}=e^{2h(w)}`，所以 h(z)=h(w)，继而 z=w。故 `π|I` 是 open embedding，特别是实际 local homeomorphism。一般紧类空 I 的证明只需 local homeomorphism；本具体 I 的全局单射来自 explicit radius，**不是预设 I achronal/Cauchy**。

## 7. 最终紧性矛盾

π 是连续满射且 X 连通，故 Sigma 连通。I 非空紧，`π(I)` 非空 compact；Sigma 是 Hausdorff X 的子空间，所以该像 closed。第 6 节证明它 open。连通性推出 `π(I)=Sigma`，故 Sigma 紧。

因此同一个实际 G2 不能同时满足“标准 Cauchy Sigma”与“Sigma 非紧”。这个必要输入失败可用于指定文献的带非紧 Cauchy 前提分支；不把它加到 HP 主定理，不由此宣称所有紧 Cauchy 分支也失败，不声称已经判定不存在任何 Cauchy 面。

## 8. 已有 API、能 promotion 的新稿、仍缺的实际桥

已存在的生产事实：

- `G2Strict.carrier_connected`、`same_initial_carrier`、`same_initial_smooth_compact_hypersurface`；
- `Gate.carrierSet` 是显式 open connected component，含整 `unitSliceCoords`；
- actual timeField raw x timelike：`restrictedMetric_time_timelike` / `tCone_timeAt`；
- raw exp 的真实微分：`radialCurveCoords_hasDerivAt`（只复用该 calculus 身份，不复用背景 geodesic 结论）；
- `radiusSquare_smul`、`cosmicTime_contDiffOn`、`CosmicCoverage.exp_twice_cosmicTime`；
- `chron_open`、`isOpen_chronPast/Future`，PW 的 `mono`、`glue`、`restrict` 等；
- Mathlib `generalized_tube_lemma`、`IsPreconnected.subset_closure`、`connectedComponentIn_eq`、`isLUB_of_tendsto_atTop` / `isGLB_of_tendsto_atBot`、`IsClopen.eq_univ`、`Function.Surjective.connectedSpace`、`IsLocalHomeomorph.continuous/isOpenMap`。

新稿：`STANDARD_CAUCHY_DEFS`、`CAUCHY_RAW_ORBIT`、`CAUCHY_RADIAL_POLAR`、`CAUCHY_PARTIAL_PROJECTION`、`CAUCHY_COMPACT_TOPOLOGY`，均 20261126、notes-only、NOT COMPILED。`PARTIAL_PROJECTION` 另含完整 proof 尝试：compact-time-domain stability、partialSource 开、component shift、actual choose 定义的 hitTime/projection、retraction→surjectivity 与同轨道相容。

尚未完成实际编译生产证明的最小桥：

1. PW finite curve 的两端 raw-orbit 拼接，证明新实际开域及两端 no-end；进而标准 Cauchy→achronal。
2. 变化 x 的 compact-time-domain stability、component shift identity，及投影 choose 的同轨道相容：已有上述完整 draft，待 root 检查。
3. Chron-open bracket 的 hit-time 连续性；该步必须在同 Sigma 上使用上一步已证 achronality。
4. partial-flow domains 开已有 draft；仍须各 `F_t` 的实际 inverse、饱和集恒等式和 explicit-polar→`π|I` local homeomorphism。
5. 用上述**实际构造**消费 topology leaf，导出公共 `∀Sigma, CauchyTimelike Sigma→IsCompact Sigma` 和 `¬∃Sigma,CauchyTimelike Sigma∧¬IsCompact Sigma`；仅根类型/公理/依赖审计。

所以目前可以报告此必要输入的普通数学判定和明确形式化任务，不能把条件 leaf 或旧 Q3 provider 冒充已证明的 same-G2 标准 Cauchy 否定。新完成项最终仍须统一新 V。
