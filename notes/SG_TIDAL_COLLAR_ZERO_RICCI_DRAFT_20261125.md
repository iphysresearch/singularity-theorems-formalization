# 同一 unitSlice 上的 collar 二阶 jet 与严格负 Ricci：未编译草稿

2026-11-25 +08。**ANALYTIC / UNCOMPILED LEAN DRAFT ONLY**。新文件 `notes/SG_TIDAL_COLLAR_ZERO_RICCI_20261125.lean.txt` 共123行，仅研究草稿，未导入生产根。未运行 Lean/lake/validator、未改生产/root/audit/scripts/HEAD 或旧回执。父代理独占 Stage11 actual curvature 编译；本草稿不能借用其回执。G1 PARTIAL；G2/G3/最终V OPEN。

## 实际二阶 jet：必须使用真 germ

已证 `collarWarp_collar` 对每个 t²≤1/16 给出实际函数值 `collarWarp t=sqrt(1+4t²)`。取真实开邻域

`N={t:ℝ | t²<1/16}`，0∈N，故 N∈𝓝0。

令 `core(t)=sqrt(1+4t²)`，从 N 上的逐点定理得到

`h : collarWarp =ᶠ[𝓝 (0:ℝ)] core`。

**这一整邻域等式是导数转移的输入，不是仅有 collarWarp 0=1。** sqrt 的输入 1+4t² 处处严格正，用真实 `HasDerivAt.sqrt` 先得 core′(t)=4t/core(t)。再在0对实际商求导得到 `HasDerivAt (deriv core) 4 0`。有 core(0)=1、core′(0)=0。

准确 API 及方向（均已只读本地源码核对）：

- `HasDerivAt.sqrt hf hneq` 的条件是 **被开方值 f(x)≠0**，导数为 f′/(2sqrt(fx))；不是 t≠0（Sqrt.lean:84）。
- `HasDerivAt.congr_of_eventuallyEq hcore h` 将模型导数传给实际 collarWarp，h 的方向是实际函数=ᶠ模型（Deriv/Basic.lean:609）。
- `Filter.EventuallyEq.deriv_eq` 给0点一阶导值相等（:641）。
- `h.deriv` 给 **deriv collarWarp=ᶠ deriv core** 的整个邻域等式（:653）。因此用 `hcoreSecond.congr_of_eventuallyEq h.deriv` 得实际 `HasDerivAt (deriv collarWarp) 4 0`；等价值路径为 `h.deriv.deriv_eq`。

草稿提供真正实际 HasDerivAt 证明与 `.deriv` 推论：

`collarWarp 0=1`，`deriv collarWarp 0=0`，`deriv (deriv collarWarp) 0=4`。

这些是待实际编译的候选，不是已验收 Lean 公共定理。strict-neighborhood 也可直接用 `(continuousAt_id.pow 2).eventually_lt continuousAt_const (by norm_num)`，准确声明在 OrderClosed.lean:691。

## 在同一实际 unitSlice 代入 actual Ricci

`unitSlice_cosmicTime hx` 已给同一 x:Carrier、hx:x∈unitSlice 的 actual cosmicTime=0。故拟议 jet lemma 直接返回

`warpValue collarWarp x=1 ∧ warpPrime collarWarp x=0 ∧ warpSecond collarWarp x=4`。

这里没有另选 carrier、坐标或 spacetime witness。读取的 actual `ricci_eq` 类型以真实光滑正 a、z∈domain 为输入，输出原度规 `metric a ha hpos` 的 actual `LorentzMetric.ricci`；它不是预先提供一个 Ricci 字段。当前报告不独立认定该新增源已经通过 Lean；其接受状态应由父代理最终 Stage11 三run绑定。

代入拟议 actual Ricci 式，针对同一 x∈unitSlice、**任意 V,W:E4**，得到

`collarMetric.ricci x V W = 6 q_x(V,W) − 12 u_x(V)u_x(W)`。

同一 actual metric 的 `g_eq_radial_angular` 得

`g_x(V,W)=q_x(V,W)−u_x(V)u_x(W)`。

两者的尺度都是原 affine-coordinate V，没有额外重归一化。u=dot(X,V)/R=dt(V)，不是 dual null coframe。

## 全部非零 causal 向量，两个时间方向

候选定理的全部前提只有

`x:Carrier`，`hx:x∈unitSlice`，`V:E4`，`hV:V≠0`，`hc:g_x(V,V)≤0`。

不要求额外曲线、曲率场、genericity、N、完整性或 global core。未来与过去向量都被包含；不限制为某一屏幕/某条轴线。

由 hc 与 g=q−u² 得 q(V,V)≤u(V)²，故

**`Ric_x(V,V)≤−6 u_x(V)²`**。

还须证明上界严格负：若 u(V)=0，则实际 `g_radial_left` 给 g(T,V)=0；由已证 `g_pos_of_perp_radial`、同一 x∈U、a(0)>0、V≠0 得 g(V,V)>0，和 hc 矛盾。因此 u(V)≠0，平方严格正，得到

**`Ric_x(V,V)≤−6 u_x(V)²<0`**。

草稿分别提供 raw actual collarMetric 版本与实际 `collarSpacetime.met x`、`chartAt E4 x x` 的消费版本，后者通过实际包含图册/相同度规定义识别，无 same-spacetime 假设字段。未加入 future 条件意味着结论同时适配两个方向。

## 边界与接续

当前交付是 at0 / same unitSlice 的最小版本，未追求整个内 collar 的统一 −56/25 u²界。它尚未进入生产、未编译，不能标成已证 strict-Ric 输入。

即使该版本随后通过 Lean，它也只证明该实际 compact locus 上每点 causal cone 的 Ricci 严格负；**不构造最终 Good 开域、不证明同连通分量、不提供整个 compact embedded hypersurface 的局部图或实际切空间，也不证明全部最大因果线 genericity 或完整 TL/null 的全称 N。** 后续开性需对实际相邻点的归一化 causal cone作紧性/连续性论证，不能仅从某点 strict 值跳到无定义的全局 Good 字段。

本草稿不含 H/N/global-core/conjugacy/focal/endpoint 输入或结论字段。最终扰动、双门及同一模型 H∧N、G3 蕴含链与最终 V 均保持 OPEN。
