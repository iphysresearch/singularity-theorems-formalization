# D2 独立 Borde 原页读取：完整量词与实现合同

2026-11-25。只读数学读取，尚非新增 Lean 或 D2 最终验收。人类增补合同已全文读取，SHA `6a4da92ef857efbb1485f8b33c77d803c495e985e9b317555b33a9fc122cbbd1`。旧 PRIMARY_ACCESS_OPEN / BLOCKED 是历史状态；本地原文已提供，获取原文不再是前置条件。

唯一 Borde 原件为 `sources/Borde1987_Geodesic_focusing_energy_conditions_and_singularities.pdf`，771467 bytes / 15 pages / SHA `eaad26506a4f856b162eeb04806f3556f66e22d669051d5984ad393d42d35e27`。PDF1 是下载封面，PDF2–15 对应印刷343–356，故下列 PDF 页均为 **1-based，印刷页−341**。首次辅助终端输出曾把 printed page 算成 PDF+342；该输出标签不正确，本件按真实原页页眉纠正，不改历史输出。原页 PNG 和原始 layout text 独占写于 `logs/tidal_borde_d2_primary_pages_20261125/`。已目视核对正文 PDF2–15；数学公式依原页，不依 OCR 修字。

## 符号、正则性、取向

p344 / PDF3 的方程(1)是 `θ′=−θ²/n−r−2σ²`，`r(t)=Ric(γ′,γ′)`；Borde 的 n 是横向维数：null 为2、timelike 为3，非四维时空的维数记号。p345 / PDF4 明说此文沿所考察线的 r 有限且连续。r 的聚焦正号与项目 `J″+KJ=0, tr K=r, Q=∫(|V′|²−<KV,V>)` 一致。σ²≥0；本文不把 shear 项从新的必要条件中凭空删除。

p345 定义 I=[A,B]，A<B，长度 ℓ(I)=B−A；t′<I 表示 t′ 小于 I 中**每个**点，I₁<I₂ 亦是全点严格分离。闭区间不是开区间，长度阈值允许等号。

完整线用 γ:ℝ→S、原始仿射参数，非必须 unit-TL；半线用 γ:[0,∞)→S。将同一完整实际负积分线重新以任意 a 为起点、任意 α≠0 取向/尺度时，实际密度是 `r_{a,α}(τ)=α² r(a+ατ)`，不能只写 r(a−τ) 而漏速度平方。α>0、α<0 是不同定向的半线；本件逐一检验。局部聚焦或共轭结论与全局不完备结论严格分开。

## §2 Focusing theorem 1，p345–346 / PDF4–5

设 γ 在 t≥t₀ 完备，具有仿射参数和因果切向。其**曲率条件**是

`∀ε>0, ∃b>0, ∀q>t₀, ∃I=[A,B], q<A<B, B−A≥b ∧ ∀u∈I, ∫_{t₀}^u r(s)ds≥−ε.`

b 可依 ε、γ、t₀，但先于任意后继阈值 q；不是为每个 q 重新选一个趋零的长度。原文的结论对每个包含 γ 且 θ(t₀)≤0 的 congruence：要么 θ(t)=0 对所有 t≥t₀ 恒成立，要么某个有限 t>t₀ 出现 θ→−∞ 的焦点。此处**没有 generic 假设**，有恒零的等号退化选项；不能改成无条件出现共轭点对。

## §2 Focusing theorem 2，p347 / PDF6（证明p348–350 / PDF7–9）

设 γ:ℝ→S 是完整仿射因果线。原条件为

`∀ε>0, ∃b>0, ∀t₁<t₂, ∃I₁=[A₁,B₁], I₂=[A₂,B₂],`

`A₁<B₁<t₁<t₂<A₂<B₂, B₁−A₁≥b, B₂−A₂≥b,`

`∀u∈I₁, ∀v∈I₂, ∫_u^v r(s)ds≥−ε.`

这要求同一矩形 I₁×I₂ 的**所有**两端截断积分；不是一对 u,v，不是对称截断，也不是仅有一列好区间。b 位于 t₁,t₂ 量词之前，≥−ε 的等号不可删除。

另需该实际线上的 generic tensor `T_[a R_b]cd[e T_f] T^cT^d≠0` 在某点成立。p347 使用该缩写；“某点”的解释由 p345 标准定理(ii)和 p348 证明开头的同线 generic 使用核对。结论是该线含一个实际共轭点对；既不声称给定起点向后的焦点，也不单凭本单线定理给时空不完备。

**拟新增通用引理（root 实现；本件未编译）**：若 r∈L¹(ℝ)，I=∫ℝr<0，则存在 ε>0、a<b，使

`∀u<a, ∀v>b, ∫_u^v r<−ε.`

可取 ε=−I/2，独立端点 L¹ 收敛误差取 ε/2：截断积分<I+ε/2=−3ε/2<−ε。必须是真正 `atBot ×ˢ atTop`；既有 `Analysis.IndependentEndRicci.independentIntegral_tendsto` 可用。调整阈值保证 a<b 后，任意满足 I₁<a、I₂>b 的非空闭区间均与原条件矛盾，不依赖长度 b 的大小。因此否定的是原完整重复区间谓词，包含任意正区间长度及全部边界等号。

同一 G2Strict 线的既有输入为 `negativeNullLine_test`、`negativeNullLine_maximal`、`negativeNullLine_ricci_integrable`、`negativeNullLine_totalRicci_negative`，另有 `negativeNullLine_sixMatrix_negative`、`negativeNullLine_actual_conjugate_pair`。新增否定包装须仍绑定这同一 S/γ；不能换到 G1 或 Bounce。

## §3 Focusing theorem 3 两组条件，p351–352 / PDF10–11（证明续p353 / PDF12）

设因果仿射 γ 定义于 [0,∞)。下列任意一组足以令这条半线上 t≥0 部分有共轭点对；不另列 generic 假设。

**(a)** 存在 `t₀≥t₁>0`，满足

(a.i) `∀t∈[0,t₁], ∫_t^{t₀}r(s)ds≥0`；

(a.ii) `∀ε>0, ∃b>0, ∀q>t₀, ∃I=[A,B], q<A<B, B−A≥b ∧ ∀u∈I, ∫_{t₀}^u r(s)ds≥n/t₁−ε`。

**(b)** 存在 `t₀>t₁>0`，满足

(b.i) `∀t∈[0,t₁], ∫_t^{t₀}r(s)ds≥n/t₁`；

(b.ii) `∀ε>0, ∃b>0, ∀q>t₁, ∃I=[A,B], q<A<B, B−A≥b ∧ ∀u∈I, ∫_{t₀}^u r(s)ds≥−ε`。

关键差异：(a) 是 t₀≥t₁；(b) 是 t₀>t₁；(a.ii) 正门槛 n/t₁−ε；(b.i) 正门槛 n/t₁；(b.ii) 的后继阈值量词 q>**t₁**，不是 q>t₀。全部积分上下限保持原取向。

### G2 的逐起点、逐取向检验建议

既有实际声明 `G2Strict.LiteratureFailure.negativeNullLine_pointwise_Ricci_neg` 给同一 γ 的 r(s)<0，且 r 连续。故对每个 a、每个 α≠0，r_{a,α}<0。此处用的是**逐点事实**，绝不是从整线总积分负推断每个半线积分负。

对 F1 的任意起点 τ₀，令 F(u)=∫_{τ₀}^u r_{a,α}。F(τ₀+1)<0，且 F 单调不增；取 ε=−F(τ₀+1)/2。任何远于 τ₀+1 的 I 全部有 F(u)≤F(τ₀+1)<−ε，反证原区间条件。这一证明甚至不需要半线 L¹。

对 F3(a)，任何 t₀≥t₁>0 的 (a.i) 在 t=0 已因 ∫₀^{t₀}r_{a,α}<0 失败。对 F3(b)，(b.i) 在 t=0 亦失败，因为左边<0而 n/t₁>0。因此两组各自失败，不靠整线负积分偷换。新 Lean 接口须保留这些各自原量词，不能只输出 ¬TwoSidedHalfPlateauAverage。

G1 finite pulse 是另一 S：r≤0 且紧支撑，整线负但并非每处<0。F2 可用 L¹ 总负通用引理；F1 需逐半线看是否遇到实际负区段，起点已在支撑外且朝外时前缀积分恒0，原 F1 曲率条件可以成立，其恒零结论选项必须保留。故不能把 G2 的逐起点 F1 否定移给 G1。Bounce 亦另算。

## §4 独立 Singularity theorem，p353 / PDF12，证明p354 / PDF13

它与 Focusing theorem 2 是不同的原文命题。设 (M,g) **单连通**，且：

1. 全局 null convergence，即所有点的所有 null v 都有 Ric(v,v)≥0；
2. stable causality；
3. 没有紧的 slice，原文特指 achronal、无 edge 的三维曲面；
4. 存在一点 p，其**过去** null cone reconverges。

结论为 **过去 null 测地不完备**。不是不分方向的因果不完备，也不保证 timelike 不完备。p354 明说此后者不由所获 null 结论推出。

同一 G2 上 `LiteratureFailure.not_nullRicciConvergence` 已给必要前提(i)的真正失败，可在 negativeNullLine 的合法点和非零 null 速度上给实际 Ric<0。故该全局定理的前提合取不适用于这一实例，无需臆断单连通、stable causality、无紧 achronal slice、过去 cone 的真假。已有紧嵌入 S³ 本身未被宣称全局 achronal，因此不能据它直接否定(iii)。

## 可主张范围与当前状态

Borde 原页获取及量词还原已完成。通用 L¹→not repeated-intervals、同 G2 实例化、原半线谓词否定包装和新增 consumers 由 root 独占实现/验证；在实际类型及新消费者到齐前 D2 仍 OPEN。本件不声称已经形式化 Borde 的正向 Focusing theorem，也不把原始全局定理升级为项目 HP 全部入口。

同一 G2 的负矩阵成功且 Borde 指定充分条件失败，说明覆盖差异。若宣称“严格推广 Borde”，还需共同适用域上 Borde 条件→项目 N 的正向蕴含和匹配结论；本件没有这个证明，也不作该主张。旧 source V `2bc142b…` 的 31 PASS 按其 hash 复用，不能冒充新增 Borde 代码已通过。
