# D2 最终比较矩阵 FINAL_CANDIDATE：冻结的 23 项逐项判定

2026-11-26 +08。**新 FINAL_CANDIDATE；E51有界root/type/term/value/axiom/lexical回执PASS，待d3独立矩阵复核和root最终合并验收；不是最终V，不标总goal完成。**
本稿只新增 notes/logs；未改冻结表、生产、根入口、audit 或脚本，未运行
Lean/lake/scanner/validator。所引 kernel/type/value/axiom/lexical PASS 均是
root 已完成的有界回执，不能由本稿存在或阅读这些日志推出一次新的验证。

权威范围逐字沿用
`notes/SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md` 的 **23 个 ID、顺序、
比较对象和原文条件**。表中历史 OPEN 栏由新增已验收证据更新，未缩小原文量词。
Tipler/CE 的原页来源仍为既有一手访问记录；本稿不伪造缺失的原 PDF bytes 或新像素核对。

原作者稿的 **FG51-R.C0HE 数学小格已有新的生产证明链**：官方 HE 固定端点、whole-image
ambient-open envelope，以实际 intrinsic-within-C¹ approximants 的更大类给上界，以同一真实
smooth normal 给原类下界；不把 PW/AC/locLip 改名 C⁰。HE §2.1 p.11 的 open-neighborhood
extension convention 明确存在，下文按它说明原 approximant 的包含关系。本稿只读生产源码；
本轮已只读核对root的Stage51真实回执：59actual types/10term、12TYPE+VALUEtargets/17直接
VALUEedges和823文件词法0均PASS；库存SHA `4a7030dd7e9f553e7580ec436d8f1b0b4bb00303fd3e0015788b3b4e0e850ea9`。
本作者没有执行这些命令。独立最终矩阵复核、root最终合并和新增最终V仍未由本稿完成。
此新文件不覆盖旧244行sealed稿。

## 固定对象、曲率符号与判定用语

以下始终固定同一 `G2Strict.spacetime`，记作 **S**，和同一 whole embedded
compact S³ 初始载体，记作 **I³**。它是已构造的四维、连通、时间定向光滑 Gate；
不能以 G1 wave、BounceWindow 或一个独立 open witness 替换。

**γ₋** 是同 S 的 `G2Strict.negativeNullLine`：实际完整仿射、实际最大域 ℝ、非零类光，
实际 Ricci 在整线上可积、总量严格负、逐点严格负；同线有预定 six-M 负值和实际共轭点。
其平移/非零仿射缩放的真实密度为 `α² r(a+αs)`。α<0 反转时间方向，不能仍称原时间
定向下的未来线。只在这条本来已证完整的线使用 ℝ；一般最大域仍保留实际 D。

**G₊/D₊** 是同 I³ 的正 cap 径向未来 unit-TL normal 的一次实际最大延拓。合法已构造域
`J = (-1/64,∞) ⊆ D₊`，零参数在 I³ 上。实际 `g(Ġ₊,Ġ₊)=-1`，其 future proper time
为 s，实际初始 shape operator/II/expansion 为零，`RicSG(Ġ₊,Ġ₊)(0)=-12`，
并且对每个 s≥0 都有实际 Ricci<0。域外存储 clamp 不解释为真实过去延拓。
`same_actual_maximal_normal_all_comparisons` 只选一次 G₊/D₊，其所有比较都用这同一个对象。

采用冻结符号字典：`r = RicSG(γ̇,γ̇)`；FK 的曲率符号相反，`ρFK=-r`。
GS/FG 使用 r，FK 使用 ρFK。对 G₊，θ=K=0 是从实际度规及实际切 ON frame 证明的
trace，非任意指定的零标量。FK 涉及时类完整法向的每个有限段时，future completeness
提供任意 τ>0 的实际合法段；不另假设过去完备。

表中 **前提 FAIL** 指原充分条件的某个明确必要成员在此固定实例上被反证，
不是原定理错误，也不否定原结论。**对象不同/局部保留** 指原局部问题需要另一真实初始
载体或归一化，本稿既不以 I³ 代替它，也不猜其真假。**独立 QEI 不判假** 是明确的范围
判定，不能被读成 blanket UNKNOWN 或从正 ρ 推 QEI 不成立。本文不证明对任一指定
文献的严格推广；覆盖差异仍缺原条件正向蕴含及匹配结论的独立定理。

## 原 23 行矩阵（ID 与顺序不变）

表中 E0/E46/E48/E49/E50 是后文的生产/实际类型/回执证据索引；LN 是完整命名空间
`SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal`，LF 是
`SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureFailure`。每个缩写全名和实际 source
位置先按旧附属 `SG_TIDAL_D2_FINAL_COMPARISON_SOURCE_MAP_20261126.json` 绑定；新的
`SG_TIDAL_D2_FINAL_COMPARISON_FINAL_CANDIDATE_SOURCE_MAP_20261126.json`复用旧55项并追加
E51实际库存59项。增量说明及独立边界见 `SG_TIDAL_D2_FINAL_COMPARISON_FINAL_CANDIDATE_SOURCE_EXTENSION_20261126.md`。
HE表示完整命名空间 `SingularityLab.Geometry.RadialWarp.ControlledTube.Gate`。

| ID / 原页（原冻结序号） | 原曲线、端点、初始对象与触发量词 | 原全局/物理输入与匹配结论 | 同 S/I³ 的实际判定及公开 Lean 证据 | 保留的范围/未闭项 |
|---|---|---|---|---|
| **B-F1** p345–346 / PDF4–5 | 一条 t≥t₀ 完备仿射 causal，r 连续有限；`∀ε>0 ∃b>0 ∀q>t₀ ∃[A,B]`，q<A<B，B−A≥b，**所有**u∈[A,B] 均满足 `∫t₀ᵘr≥−ε`；b 在 q 之前。初始 congruence θ(t₀)≤0，含等号。 | 单 congruence 的 θ 恒零，或某有限未来参数 focal；无独立 generic；不是共轭对/全局不完备结论。 | **积分必要前提 FAIL**：γ₋ 任意 a、α≠0、任意积分起点 start，actual α²r(a+αs)<0；负的一个前缀及单调性击破所有远区间。`LF.negativeNullLine_all_affine_scales_Borde_half_failure`；实际重参数 geodesic 同模块。E46。 | 不从全线负总量代推；不把 α<0 称未来；未形式化原文正向 congruence 恒零/focal 定理，亦不删恒零选项。 |
| **B-F2** p347 / PDF6 | 实际完整 affine causal γ:ℝ；`∀ε>0 ∃b>0 ∀t₁<t₂ ∃I₁<I₂`，两侧闭区间严格位于 t₁ 左/t₂ 右，各长≥b；矩形 I₁×I₂ **每一对**u,v 都满足 `∫uᵛr≥−ε`。另需同线 generic。 | 此完整线有实际共轭点对，无指定方向/给定初点 focal 或时空全局结论。 | **积分前提 FAIL，结论在同线上仍真**：actual L¹ 总负给真正独立两端 `atBot ×ˢ atTop` 的统一严格负 gap；击破原所有闭区间。`LF.negativeNullLine_not_Borde1987RepeatedIntervals`、`LF.negativeNullLine_Borde_failure_and_actual_focusing` 绑定同 γ₋、实际 max、负 six-M、共轭点。E46。 | 保留 ≥−ε 及长度等号；不是对称截断或一个好序列。generic 未藏进积分谓词；实际全局 generic 另由 G2 核心给出。无“严格推广 Borde”主张。 |
| **B-F3a** p351–352 / PDF10–11 | causal affine γ:[0,∞)；`∃t₀≥t₁>0`，每个 t∈[0,t₁] 有 `∫tᵗ⁰r≥0`；尾部 `∀ε∃b∀q>t₀∃[A,B]`，长≥b、所有尾前缀≥n/t₁−ε。n 是屏幕维数，null 为2。 | 同半线 t≥0 存在共轭点对；无独立 generic。 | **初段必要前提 FAIL**：对每个 a、α≠0，取 t=0，actual `∫₀ᵗ⁰α²r(a+αs)<0`。`Borde1987FocusingThreeA` 与 `LF.negativeNullLine_all_affine_scales_Borde_half_failure`。E46。 | 保留 t₀=t₁ 允许值、初段 ≥0 和尾部全部位置量词，不用总负量假装每半线严格负。 |
| **B-F3b** 同页 | `∃t₀>t₁>0`；所有 t∈[0,t₁] 有 `∫tᵗ⁰r≥n/t₁`；尾部位置量词是 **q>t₁**，积分仍从 t₀ 起，尾下界−ε，闭区间长≥b。 | 同半线共轭对，无单独 global conclusion。 | **初段必要前提 FAIL**：n>0，t=0 左边<0，右边 n/t₁>0。`Borde1987FocusingThreeB` 及同 all-affine-scales 公共包装。E46。 | 与3(a)分别建谓词；不混 t₀>t₁ / t₀≥t₁、q>t₁ / q>t₀；所有原等号保留。 |
| **B-Sing** p353 / PDF12 | 原全局 NCC；一点的**过去** null cone 再会聚；不是 F2 的单线重复区间条件。 | 单连通、stable causal、无紧 achronal edgeless 三维 slice；结论为**过去 NL 不完备**，不推出 TL 不完备。 | **原前提合取 FAIL(NCC)**：同 S 的实际 γ₋、同点非零 null 速度有 RicSG<0，`LF.not_nullRicciConvergence`；root Borde 消费者直接调用。E0/E46。 | 其它单连通/stable/无 slice/过去 cone 条件不猜；I³ 仅嵌入紧类空，不在此冒充已证全局 achronal/edgeless slice。 |
| **T4** Tipler1978 Thm4 pp2526–2527 | **ALL null** NCC；**ALL complete affine TL** 全线 Ric 积分≥0，等号仅在线密度恒零；不添加原文没有的全称 L¹。 | chronology、generic、HP 三初始入口之一；因果不完备，原结论不指定未来/过去或 TL/NL。 | **FAIL(NCC)**：`LF.not_nullRicciConvergence` 是同点实际 null Ricci 反证，不是仅用 ¬Old 或 TL/全线负总量。E0。 | Tipler 原 PDF 本地 bytes 不存在，沿用旧一手读取 provenance。未判定其它前提，不把一般因果端点加强为未来 null 端点。 |
| **CE25** CE1980 Thm2.5 / Eq15 pp312–313 | **ALL inextendible affine causal** γ:(a,b)；两个截点**独立**趋向各自真实最大域端点，EReal `liminf∫Ric>0`，允许+∞；不能换成对称端点或全称 L¹。 | chronology、HP 入口之一；无另加 generic；因果不完备，方向/类别未指定。 | **全称必要子类 FAIL**：γ₋ 是合法 actual complete/maximal future-causal 反例，其 independent EReal liminf=负实际总量<0。`LF.negativeNullLine_not_CE1980PositiveIndependentEnds`、`LF.not_CE1980CompleteMaximalNecessary`。E0。 | Lean 定义只编码必要的 complete-maximal 子类及其真反例；不冒充原文所有 proper D 的完整 CE 定义/正向定理。但一个合法子类反例足以否定原 ALL 前提。 |
| **KR33** pp2843–2844 / PDF3–4 | actual affine causal 有限[a,b]；任意 parallel **unit spacelike** E⊥γ̇，仅要求原段上的实际 parallel；t₁,t₂ 内点；`0<δ≤(t₂−t₁)/2`，扩大区间包含于[a,b]；k_E 在**各自**闭邻域[tᵢ−δ,tᵢ+δ]不变号；`∫t₁ᵗ²k_E≥2/δ`。两处均含等号。 | 局部实际共轭对；无需 completeness、GH、初始曲面或全局奇性入口。 | **同 γ₋ 上每个合法原触发 FAIL**：`KRComparison.negativeNullLine_segment_no_KR33Trigger`；`actual_segment_hat_physical_positive` 是同一实际 covariant index 的严格正。原选端[A,D]在线性三段帽上给 Q=2/δ−∫k≤0，矛盾。E49。 | 包含任意 E 的真实 screen quotient、允许 null-tangent gauge；不是预选两平面，不需要 E 全线延拓。零 plateau/δ 等号已覆盖。未声称排除其它线的 KR 或所有其它 scalar tests。原§III的E是光滑平行传播场，按其局部open代表消费two-sided parallel germs；closed曲率数据不依赖域外storage，任意坏storage不构成原E反例。 |
| **GS-P2** p5 / PDF5 | 任意余维 m 的 spacelike ζ，一条 **future-complete normal** γ；按未来 unit reference 固定 affine scale；parallel tangent projection r_P；原**无权** improper `∫₀∞r_P>θ(n)`，θ 不必负。 | 单 normal focal，原结论不给位置；无非紧 Cauchy、GH 或 global conclusion。 | **同 I³ 的 codim1 触发 FAIL**：G₊ 是真实未来 unit normal；实际 full3 parallel screen trace=r；实际 II/θ=0、r<0。`LN.actual_GS_initial_reference_pairing`、`GS_fullScreen_exists_on_actual_maximal`、`actual_ricci_improper_limit`、`same_actual_maximal_normal_literature_failures`。E48/E50。 | 正确归一化 g(n,u)=−1；无权 integral 不偷换 damped/liminf。实际 improper limit 在 EReal 存在且≤0，允许−∞，故严格 >0 假。不是用 unrelated complete fastTL 冒充 normal。 |
| **GS-T2** p7 / PDF7 | closed spacelike ζ；**ALL future-inextendible normal null** γ:[0,a)，积分到真实端点 a：`∫₀ᵃr_P>θ(n)`。由原 Prop3/Thm1 的 curvature+trapping **共同替换**，不能保留旧 trapping 又误写成只换 Ricci。 | 局部分层是 **E⁺(ζ) compact 或 future NL incomplete**；再加非紧 Cauchy 得未来 NL 不完备。原 proof 的 acausal cover 处理保留。 | **same-S 全局分支必要输入 FAIL**：`LF.not_noncompact_standardTimelikeCauchy` / `...standardCausalCauchy` 排除任何非紧 standard Cauchy，独立于另选 ζ。E49。I³ 自身是 hypersurface，无 null normals，不是非空同载体 null test 问题。 | 不把 I³ 代成 codim2 ζ，不从 vacuous normals 宣称其局部 focal 反例。**不带非紧 Cauchy的 compact-E-or-incomplete 共同结论未被排除**；本稿不增加外供 global core 来形式化该篇完整 Prop3。 |
| **GS-T3** p8 / PDF8 | chronology、generic、SEC；closed f-trapped arbitrary-codim ζ；ALL null normals 满足原 Eq3.1 projected tidal≥0。m=1 原备注免除 null-normal/mean-curvature附加条件。 | 因果测地不完备，未指定方向/曲线类别。 | **FAIL(SEC 的几何必要条件)**：`LF.not_timelikeRicciConvergenceNecessary` 用同 S 实际 complete TL 的 actual Ricci<0；不是换入 Prop2 的积分条件。E0。 | SEC 的 matter/EFE 解释不作为模型提供的物理数据；任何具有原 SEC 的解都必须满足此几何必要条件，因此失败足够。不因 I³ 的零均曲率猜它是否 f-trapped。 |
| **FG51** p11 / PDF11 | ALL future-complete **unit-TL normals** γ:[0,∞) from S；**逐线**∃c≥0，EReal `liminf_T∫₀ᵀexp(−2ct/3)r>θ+c/2`；零参数在原 initial surface，不是任意平移起点量词。 | GH，smooth compact spacelike **Cauchy** initial S；未来 TL 不完备。 | **共同 initial I³ 上必要曲率前提 FAIL**：同 G₊ actual θ=0，所有 c≥0 每个 T≥0 的加权积分≤0，liminf≤0≤c/2。`LN.not_FG51MaximalNormalNecessary` 及 same-G/D 包装。E48/E50。 | 不是只检查 c=0；不增加有限实数 liminf/L¹，允许−∞；不声称 I³ 已是 Cauchy或本模型 GH。用必要的真实 maximal normal 子类反例，不把该子类改名原所有半线定义。 |
| **FG51-R** p13 / PDF13 remarks2/3 | 原remark2放宽GH为smooth compact **acausal** initial S，proof使用D⁺(S)/D(S)，**未把Eq5.1 ambient完整normal量词改成只在D(S)**；remark3只检ambient M 的S-rays，仍逐线∃c≥0。HE连续曲线按p184 local-order；length按pp213–215固定端点、whole-image ambient-open inf–sup，p11规定closed-domain C¹是open-neighborhood extension的restriction。 | 对应未来TL不完备；ambient curvature条件与proof内domain of dependence分开，不新造restricted theorem冒充原备注。 | **必要曲率前提FAIL；E51有界root/type/value/axiom回执PASS**：`HE.HEWithinC1TimelikePiece.rawAC`/`.ae_causalOrZero`/`.properTime_le_clock`给所有更大within-C¹ actual approximants的真实clock界；`HE.positiveNormalHalf_heWithinC1Continuous_S_distance`与`HE.positiveNormalHalf_same_extension_heWithinC1_SRay`给all-continuous长度superclass上界、原smooth normal取等号、wholeS³距离=s及sameactualmaxG/D。`LN.same_actual_maximal_normal_all_comparisons_he_withinC1`保留同G/D上的全部旧GS/FG/FK触发失败。E48/E50/E51。 | 原HE C¹ approximants因p11真实extension限制到closed段而落入within-C¹大类；无需任意域外storage吻合extension。原literal continuous causal traces只作为all-continuous长度superclass的子类；实际smoothnormal属于原C¹timelike类作下界，故夹逼得到其literal ambient S-ray资格。**不是**一般C⁰→Lip、任意trace旧/新envelope恒等、或PW/AC/locLip改名C⁰。s=0另用零距离，不把constant pause算原strict causal曲线。**I³的acausality仍不由compact spacelike自动推出；此处闭合实际normal的literalambientray/length资格并反证相应必要curvaturetrigger，不把备注所有版本完整适用条件一概判定。** E51真实有界回执见下；本FINAL_CANDIDATE独立复核、最终合并和新finalV仍待。 |
| **FG52** p13 / PDF13 | compact acausal codim2 Σ；两指定 future null fields ℓ± 固定初始尺度；ALL future-complete affine null normals with initial ℓ±；逐线∃c≥0，weighted liminf>`θ±+c/2`，四维 damping denominator d=2。 | 非紧 Cauchy；未来 NL 不完备。 | **same-S 全局必要输入 FAIL**：E49 两个 `not_noncompact_standard...Cauchy`。I³ 不是 Σ²，不给它编造两 null normals；shared θ/affine/weighted focal algebra另有 E48/E50 的 codim1 结果。 | 不用 γ₋ 的全线负积分替代从某 Σ 出发的半线 θ± 判据。另选真实 Σ 的局部条件仍独立，不在此声称假。 |
| **FK31** p12 / PDF14 | future **unit-TL normal** γ:[0,∞)；ρFK=−rSG；逐线∃c≥0，`c/2+EReal liminf_τ∫₀ᵗ(1−s/τ)²exp(−2cs/3)ρFK<−K`，strict <。 | 单 normal focal；若 ALL complete normals、compact Cauchy，未来 TL 不完备。 | **同 I³ 的局部触发 FAIL**：actual K=0，G₊ ρFK>0；对每个 c≥0 每个 τ≥0 ramp/damped 积分≥0，liminf≥0，故不能<0。`LiteratureNormalScalar.every_c_FK31_fails`、`LN.same_actual_maximal_normal_literature_failures`。E48/E50。 | 原 ramp²/damping/起点/单位 affine scale 均保留；直接使用非负 ρ，不错误交换 liminf(−F) 与 −liminf(F)。这也使该 I³ 的 ALL-normal global trigger 失败，无须先判 compact Cauchy输入。 |
| **FK32** p12 / PDF14 | future-converging achronal **codim2 P**；未来 null normal，初态 `Ĥ·γ′(0)=1` 以论文符号固定尺度；ramp²/damping denominator2；逐线∃c≥0，strict 阈值−2H。 | 局部 focal；再加 compact P、非紧 Cauchy及 ALL complete normals，未来 NL 不完备。 | **same-S 全局必要输入 FAIL**：E49 非紧 standard Cauchy 不存在。I³ 无此 codim2 初始 Ĥ/两 null-normal 数据，不能消费该局部条件。 | **局部保留/对象不同**，不是 local FAIL。项目的 actual index/normal-scale/II 数学与其同属变分原则，不主张首次发现；不借普通 affine 重标替代 Ĥ-normalization。 |
| **FK42** p15 / PDF17 | ALL future unitTL normal length-τ segments；同 m≥1，逐线 qₘ>0、q₀≥0，均受统一 Qₘ,Q₀ 上界；ALL smooth compact interior tests Eq38；初段 `ρ≤ρ₀≤0`、`0<τ₀<τ`；`−K≥min{3/τ₀,ν*}`，含 ≥ 等号。 | smooth GH、compact spacelike Cauchy initial S；所有 future TL from S 长度≤τ，未来 TL 不完备。 | **初段必要前提 FAIL**：G₊ 提供任意 τ>0 的 same-I³ actual normal segment；ρFK(0)=12，而任何ρ₀≤0。`LN.actualRicci_zero`、same-normal package 的 `¬∃ρ₀≤0∃τ₀>0∀t∈[0,τ₀],ρ≤ρ₀`。E48/E50。 | 不将 QEI 本身标 FAIL，不删 threshold等号；初段在0已破坏，故不需猜 ν* 或临界 τ 的值。 |
| **FK44** p18 / PDF20 | ALL normal length-τ segments 有真实 affine past extension `[−τ₀,τ]`；同 m≥1，逐线 qₘ>0,q₀≥0≤统一Q；ALL smooth compact interior tests Eq38；**统一有限**ρmin 是真实 past 的下界；`−K≥L₁(τ)+L₂(τ₀)`，原非严格 threshold含等号。 | GH、compact spacelike Cauchy initial S；future TL from S 长度≤τ，并 future TL 不完备。 | **同 I³ 的 analytic 合取 FAIL**：`LN.not_FK44ActualPastTrigger`、`LN.original_past_extension_FK44_trigger_impossible`。由实际 II/K=0、actual future ρ≥0，所有合法 boundary tests `J≥3/τ>0`。原 ALL-smooth QEI 经实际构造/收敛→Eq36 norm-defined repaired trial，得 `3/τ≤L₁+L₂`，与原 threshold≤0矛盾。E50。 | 真实 `[-τ₀,τ]⊆同D₊`，或 actual ψ/J 与同G₊同点同速度并由 maximal uniqueness嵌入同D₊；无 clamp past/rhoExt字段。qₘ>0≤Qₘ 推统一 Qₘ>0。**只否定 QEI+actualpastlower+threshold 合取，不否定 QEI单独成立**；Eq36/反射修补见下。 |
| **FK46** p20 / PDF22 | **null** QEI73 的(−1/2)-density；codim2 P 与 Ĥ-normalized length ℓ；ALL future null normals、统一常数。原初段准确为 `ρFK≤ρ₀ g(γ̇,Ĥ)²`、ρ₀≤0，ℓ₀∈(0,ℓ)；`−2H≥min{2/ℓ₀,ν*}`，含≥。 | GH+非紧 Cauchy；compact achronal future-converging P²；某实际 future inextendible null 的 Ĥ-length<ℓ，故未来 NL 不完备。 | **global必要输入 FAIL**：E49 noncompact-Cauchy 反证。另 `LN.FK46_initial_square_bound_impossible`：同 S 任一实际非零 future null v 有 actualρFK>0，而任何ρ₀≤0乘平方≤0，故原准确初段 bound不成立。E50。 | 点态定理明确量化实际 null input，**没有构造 P²/非空其 normal族**。I³ 不替换 P²；不能由该条件式定理宣称已给完整same-I³ FK46反例；全局必要输入失败独立有效。不偷换 Ĥ-length/密度。 |
| **FK48** p22 / PDF24 | 同 FK46 类型的 ALL future null normal length-ℓ 段有真实过去 Ĥ-lengthℓ₀延拓；统一 Eq73 density QEI；**有限统一** pastρmin乘 `g(Ĥ,γ̇)²`；`−2H≥L₁(ℓ)+L₂(ℓ₀)`，含等号。 | 同 GH+非紧 Cauchy、compact achronal future-converging codim2 P；实际 future inextendible null Ĥ-length<ℓ。 | **same-S 全局必要输入 FAIL**：E49 两个 noncompact-standard-Cauchy 反证与 P 的选择无关。 | 未构造该 P 的真实 null past / density QEI / threshold 包，不以缺 Ĥ/物理数据判它们假；不将 TL FK44 proof 改名成 null FK48。局部 joint analytic problem保留为另一个对象问题。 |
| **FK21v1** Thm5.1 p13 / PDF13；Defs3.1/3.2 p9 | actual `(M,g,ω)` 为 φmax-SEE triple、Hadamard/Wick²界；ALL unitTL normals [0,τ] 均 `T_t=T₀(1−t/τ)`-regular，含真实 past/全部 Hadamard 态局部QEI；`ρ≤ρ₀≤0` 初段，`0<τ₀<τT₀/(T₀+2τ)`；`−K≥min{3/τ₀,ν*}`。 | smooth spacelike **Cauchy** initial S，不要求紧；任何 future TL from S 长度≤τ及 future TL 不完备。 | **同 I³ 共同几何必要前提 FAIL**：same actual G₊ 对任何τ>0给合法unitnormal，ρFK(0)=12 排除任意正初段的非正ρ₀上界。E48/E50。这一失败与是否存在量子态ω无关。 | 裸 metric不是 SEE triple；不从未提供ω证明 ¬∃ω，不判定全部 T-regular/Hadamard/量子 QEI。不能 blanket UNKNOWN 而跳过已可检验的初段；也不以初段失败说量子条件单独假。 |
| **QEI-TL** FK20 Eq38 p14 / PDF16 | ALL smooth real compact tests supported in interior finite legal interval；`∫ρf²≤qₘ||f^(m)||²+q₀||f||²`，m≥1、qₘ>0、q₀≥0；要用于global theorem还需全部指定normal统一上界。 | **只是能量上界**，单独不自动给 focal/奇性；需实际 initial geometry/threshold/past 条件。 | **独立 QEI 不判假**。actualρFK>0不妨碍这样的上界；固定有限段连续ρ可由足够大q₀控制。E50实际建立的是 smooth-QEI→repairedtrial 的桥和 FK42/FK44/FK21 的具体 necessary-trigger 失败。 | 不声称全normal统一常数已存在或不存在；不借 ¬New/负total/正ρ 推翻 QEI。若用本实例宣称某篇trigger不适用，必须引上面具体初段或联合threshold反证，而非缺QEI证书。 |
| **QEI-NL** FK20 Eq73 pp19–20 / PDF21–22 | 几何(−1/2)-test density、actual Ĥ-normalized affine length；所有指定有限 null normal段的统一常数，含相应真实 past 区间时须同曲线合法。 | 结合 codim2 initial geometry、收缩 threshold与global inputs才给未来 null结论；本身只是曲率积分上界。 | **独立 QEI 不判假；shared method明确**：scalar trace/isotropic test 与 SG actual finite six-dimensional vector index 都来自真实 index/second variation；E49/E50给具体原hat或TL test比较，不把这些当null QEI反例。 | I³ 不提供原P²/ Ĥ对象；不以G1 fixedQ或G2 ¬New否定null QEI。vector-valued variation/index方法不是项目首次发现；严格推广或文献优先性未证明。 |

## 三个关键分层的证明内容

### FK44：原式、实际范数、平滑桥和真实最大域

E50 使用原 Eq.(35) 的 normalized polynomial primitive
`p_m(x)=∫₀ˣy^(m−1)(1−y)^(m−1)dy / mass_m`，并保留原 Eq.(36) 的实际积分
定义 Aₘ、Bₘ、Cₘ。端点 pₘ(0)=0、pₘ(1)=1 及 1≤j<m 的两端 jets 均已实际证明。
**未使用 Eq.(37) factorial closed forms，故不假装已验收那些闭式恒等式。**
原阈值通过实际 A/B/C 定义计算，其与原 Eq36 的含义一致；不能将未证明的数值闭式填入
实际类型或把该可选化简包装成外供字段。

原 print p18 Eq63 的 literal past cap 为 `I(m,m;−t/τ₀′)`。按原 Eq35/Appendix
端点，这在左端和0的拼接失配。修补 trial 明写为 `p_m(1+t/v)`，即反射的 past cap；
反射保持所有 derivative-square norms，原 hypotheses、Eq58–60 threshold及结论不变。
这区分“literal公式失配”与“显式repair后的同一threshold充分性”，不称反驳原Thm4.4。
本消费者不依赖另有疑点的 Eq67 closed form，而只用 Eq60 定义的真实 infima。

`boundary_J_ge_three_div_length` 从实际 AC FTC 和 derivative energy integrability
得 `J≥3/τ`；不会把“连续 f”误当 `f′²` 可积。平滑桥内部构造真正 C∞compact tests，
证明 support 有正 margin、全部所需 jets 的界/积分收敛和实际 ρ-weighted integral limit，
然后从原 all-smooth QEI 推出 repaired piecewise trial 的 QEI。闭上端参数通过 norm cost
连续性传递；不强求 infimum attainment，也不令 C∞compact test碰原 open interval边界。
输入中没有期望的 Lemma4.3 结论、三个积分极限或 focal字段。

`original_past_extension_FK44_trigger_impossible` 对真实 ψ/J 的同初态 affine延拓先用
`IsMaximalSpacetimeGeodesic.extend` 得 J⊆D₊和ψ=G₊，再用 open J 的 actualvelocity germs
传递 Ricci/QEI/pastlower。actual Ricci 在D₊上的连续性从实际 parallel full3 timelikeframe
的 continuous tidal entries及trace导出，无凭空的“C² geodFlow是C²”。
`normalDomain_has_legal_past_segment` 还给同一D₊内一个真正非空 past/future闭段；
任意更长原过去段只有在实际合法延拓给出后才进入定理。没有设D₊=ℝ。

### 非紧 Cauchy：失败的是全球必要输入

E49 的 `CauchyForInextendibleTimelike` 量化所有 genuine inextendible finite-PW
timelike curves，参数域实际 open/connected/nonempty，且无两侧 carrier端点。
它不是旧 geodesic-only `C2CauchySurface`；定义里没有投影、compactness或achronality结论。
真正的所有连续因果曲线版本至少必须满足这个必要曲线子类。

actual raw radial timelike orbits 使用各自 actual partial domain 的零分支，不跨删门；
由 all-curves Cauchy 输入推achronality及hit-time continuity，构造实际open projection。
同一wholeI³的image在连通Sigma中非空、compact、open、closed，因此Sigma紧。
`not_noncompact_standardTimelikeCauchy` 的实际公开类型无GH、无I³预设achronal/Cauchy
输入；于是它足够排除 GS-T2、FG52、FK32/46/48 的global必要非紧Cauchy。
不据此宣布本模型GH真假、compactCauchy是否存在，或所有这些篇章的局部方法无效。

### KR33：固定方向与实际向量负矩阵可以并存

E49 按原proof选择 shifted endpoints A∈[t₁−δ,t₁]、D∈[t₂,t₂+δ]，包括负号端邻域。
不能直接固定最外端点。三段实际FTC/flux telescope给原hat值；零middle cell仍有正长ramp。
同 γ₋ 的真实 tidal potential 是 rotating pulse 减 actual R(s)Id，其中R(s)>0，故真实
hat covariant index严格正。任意actual parallel E仅在原[a,b]上的数据经screenquotient
转成固定系数；允许tangentgauge并由实际Riemann恒等式消去。这个真实Q>0与原触发Q≤0
矛盾，即使阈值取等号。

SG 同线 finite six-M 的试探**方向随参数变化**，可得负向量index并有实际共轭对；
与上述每个固定parallel方向的原hat严格正并不冲突。本文不说tidal matrix正定，
也不把“固定方向正性”宣传为所有变分都正。

原KR §III p2843先固定E为沿given causal geodesic平行传播的unit spacelike field。
生产`IsParallelAlong`在Icc使用真实two-sidedAlongDiffAt；翻译原smoothparallel字段时选择
其合法局部open代表，不强求任意totalstorage在域外都光滑。原closedsegment上的k_E由
actualE值及actualRiem决定，因此换成同closeddata的goodrepresentative不改原触发积分或
矩阵/hat结论。任意只在域外制造badstorage的函数不是原parallelfield的反例，也不使本行
原全称比较留下端点小格。另造任意one-sidedfunction接口须另述定义，不能与原文量词混同。

## FG51-R.C0HE：源定义、实际声明与连续曲线 superclass 夹逼

**原页定义明确存在。** HE §2.1 printed p.11 规定：定义在欧氏空间子集上的 Cʳ map
是某个open neighborhood上Cʳ map的restriction。§6.7 pp.213–215没有重复该约定，
不意味着原书未定义端点正则性，也不能把原书改称“仅intrinsic端点C¹”。HE p.184
continuous local-order causal定义的parameter neighborhoods在端点取relative neighborhood；
这与p11的C¹approximant约定是两件事。原pp.213–215的length固定两个端点，对目标
**整个image**的ambient open neighborhoods取infimum，各U内取actualC¹future-timelike
approximant长度的supremum；outside-closure零分支以零baseline编码；原文该类为无共轭点的unbrokennull，不把所有unbrokennull一概判空。没有moving-endpoint
neighborhood量词，也没有把ordinaryopenU冒充convexnormalneighborhood。

新 `HEWithinC1TimelikePiece ε σ a b` 是项目为鲁棒上界定义的**更大类**：a<b，
实际raw inclusion reading在Icc a b上`ContDiffOn ℝ 1`，actual future TCone只要求Ioo内部。
σ的codomain就是sameactualGate，wholeimage包含于指定U在lengthset内明确写出；
长度始终是actualGate properTime。closed端点的任意totalstorage不需与p11给出的某个open
extension在域外一致。原extension在closed段上的restriction给within-C¹，内部真实germs
给actualvel/TCone；同closeddata下`HEWithinC1TimelikePiece.congr`及
`heWithinC1_properTime_storage_invariant`保证成员资格/实际长度不依赖域外storage。

实际证明链及公共声明（均列入E51实际59项库存/有界审计；本稿只读引用）：

| 内容 | 生产公开声明（HE命名空间） | 实际类型的关键量词/输入 |
|---|---|---|
| raw within-C¹→真正AC | `HEWithinC1TimelikePiece.rawAC` | 任意ε、σ:ℝ→GateCarrierε、a<b；只有rawC1On Icc，无端点外C¹输入；得`AbsolutelyContinuousOnInterval raw a b` |
| 去掉两个endpoint | `HEWithinC1TimelikePiece.ae_causalOrZero` | 真正volume-a.e.，t∈Icc⇒vel=0或actualCCone；由`volume.ae_ne a/b`和interiorTCone推出 |
| actualmetric clock界 | `HEWithinC1TimelikePiece.properTime_le_clock` | 任意该actualapproximant，actualproperTime≤CT(σb)−CT(σa)；调用既验`gate_AC_causalOrZero_length_bound`，无外供bound字段 |
| 旧类包含关系 | `heTimelikePiece_to_withinC1`、`heActualTimelikeLengthSet_subset_withinC1` | 原项目IsPiece双侧C¹是新大类子类；原HE类由p11restriction字典也被新大类覆盖，不声称反向 |
| envelope上界 | `heWithinC1EnvelopeLength_le_clock` | 对**任意函数trace**c及a,b成立，无continuous/causal/derivative premise；只对actualapproximants求导 |
| actualnormal下界与取等 | `positiveNormalHalf_heWithinC1EnvelopeLength` | 每个s≥0，新envelope=ENNReal.ofReal s；s>0由真实smoothnormal self-approximant取等，s=0单独零约定 |
| 只在normal比较两种length | `positiveNormalHalf_old_and_withinC1_envelopes` | actualnormal每段的旧IsPiece-envelope与新within-envelope都=s；**未断言任意trace两者相等** |
| wholeS³ distance | `positiveNormalHalf_heWithinC1Continuous_S_distance` | 每个ε>0、s≥0，所有samewholeI³起点/ambientcontinuous目标迹的新envelopelength上确界=s；不是固定一个起点 |
| sameactualmaxG/D | `positiveNormalHalf_same_extension_heWithinC1_SRay` | 输入actualhmax、half-domain⊆D及同域EqOn；返回**原hmax/G/D**、nofuturecarrierendpoint、每个s≥0∈D、actualproperTime=s、envelope=s、全部continuouscompetitor界、wholeS³distance=s；无D=ℝ |

**为何足够处理literal连续因果曲线。** 记每个相同U、相同fixedendpoints下原HE
approximation lengths为A_source，新的within-C¹集合为A_within。p11字典给
A_source⊆A_within，所以其原length envelope≤within envelope≤fixedendpoint clock差。
这不需要任意originalcontinuouscausaltrace有AC原参数，也不需要构造C⁰→Lip重参数化。
`HEWithinC1ContinuousConnectionLengths`只是包含**所有continuousmaps的length比较大类**，
不是“所有continuousmaps都是causal”的声明；literal causal traces因连续性进入该大类。

actualsmoothnormal本身属于原C¹timelike类，在每个含它wholeimage的U内都是合法的
same-endpointapproximant，actualproperTime=s，故原length≥s；上述更大类界又给≤s。
它也是真实futuretimelikecausalcurve，因而其literalambientS-distance=s。若原参数固定
[0,1]，s>0时用真实smoothpositive-affinereparameterization u↦normal(su)，actual
`properTime_comp_affine`保留长度s及wholeimage；不调用奇异重参数的积分恒等式。
s=0是显式reflexivezero，未将非平凡constantpause加入HEstrictlocal-order类。

**同G/D联合消费者。** 实际生产 `Geometry/HEActualNormalComparison.lean` 的
`LN.same_actual_maximal_normal_all_comparisons_he_withinC1` 输出一次选定的G/D，保留：
actualmaximality，half-domain⊆D，EqOnhalfNormalG，actualfutureunitnormal，旧PWray，
无futurecarrierendpoint，properTime=s，AC/locLip的actualsup=s，**旧envelope和新within
各自对所有continuouscompetitors的上界及wholeS³distance=s**，真实非空legalpast段，
actualtangentONframe/mean0，Ric0=−12/futureRic<0，以及GS/FG/FK31/initial/FK44所有旧失败。
具体新增的continuous量词就是

```
∀ s ≥ 0, s ∈ D ∧ E(G|[0,s]) = ENNReal.ofReal s ∧
  (∀ c a b, ContinuousOn c (Icc a b) →
    c a ∈ sameWholeS3 → c b = G s → E(c|[a,b]) ≤ ENNReal.ofReal s) ∧
  wholeS3EnvelopeSDistance (G s) = ENNReal.ofReal s
```

这里E分别是生产两个不同envelope定义，不把它们在任意c上合并。
联合声明无global-core/provider/bound/S-ray参数，无新GH/Cauchy/D(S)限制；actualpast
仍在同D上，不由域外clamp伪造。与已保留的`¬FG51LineCriterion(r_G,0)`合取，说明同actual
future-completenormal具有所需literalambientray长度资格，同时每个c≥0的原FG strict
curvaturetrigger失败。没有宣称原书定理被反驳或本项目对FG构成严格推广。

**实际回执。** `tidal_he_root_r2`、`tidal_he_consumer_r1`、`tidal_he_dependencies_r1`、
`tidal_he_scan_r1`均已读到真实`command exit=0 expected=0 OK`、`scoped_command_fail=0`及
externalintegrity`pass=true, failures=[]`；库存59actualtypes/std3、10actualterms、12targets/
17actualVALUEedges、823lex0。详见E51和新的source map。d3对两within模块的普通数学独立
review支持此superclass/literalsandwich；作者另对d3的base3模块作独立核对，见
`SG_TIDAL_D2_HE_BASE_INDEPENDENT_REVIEW_20261126.md`。它们均不是外部人类同行评审，
也不替代本FINAL_CANDIDATE的d3最终矩阵复核或新cold/freshV。

## 生产与实际回执索引

**E0 — 历史 G123/literature failure 已验源码。**
`RadialWarpLiteratureFailures.lean` 给同S的 `LF.not_nullRicciConvergence`、
`LF.not_timelikeRicciConvergenceNecessary`、独立两端EReal负liminf和
`LF.not_CE1980CompleteMaximalNecessary`。`audit/TidalFinalGoalCheck.lean` 6000行之后
实际查询这些类型/axioms，并给root-only反例消费者。历史 source2bc 最终V见
`logs/tidal_final_r1_receipt_20261125.json` 和 `notes/SG_TIDAL_FINAL_V_REPORT_20261125.md`；
这不覆盖本稿新增Stage46–50代码，亦不冒充新最终V。所有历史存在/失败状态按原hash保留。

**E46 — Borde。**
生产 `Geometry/RadialWarpBordeFailures.lean`；根导入，22actual declarations/std3，
root-only `audit/Borde1987Check.lean` 9实际消费者。
`logs/tidal_borde_stage46_actual_inventory_20261126.json`
SHA `674a81ebbc5c3b858546725aa586afd28f4ad73d03680dfb3f7f5390ecc6fbd7`。
`tidal_borde_allscales_r1` root build和`tidal_borde_consumer_r4`实rc0/externalPASS；
其余命令见`notes/SG_TIDAL_BORDE_STAGE46_20261126.md`。逐起点/全部α≠0和原四个
积分谓词都在生产，不是notes-only路线。

**E48 — sameI³实际normal/II与广义长度。**
10生产源2215行，137actual declarations/std3，`audit/NormalRayCheck.lean` 7实际
root-only消费者；6TYPE+VALUE closures、9actualVALUEedges。
inventory `logs/tidal_normal_stage48_actual_inventory_20261126.json`
SHA `9890e282d7af7fed2f29ca3fe1df56504ca6dac3813d9420172f7af92254ff31`。
root/consumer/dependencies/scan run分别为`tidal_normal_root_r1`、
`tidal_normal_consumer_r2`、`tidal_normal_dependencies_r1`、`tidal_normal_scan_r1`，
实rc0/externalPASS，806files/0findings。control estimates由actualmetric证明，
未增加外供same-spacetime/witness/control字段。报告`SG_TIDAL_NORMAL_STAGE48_20261126.md`。

**E49 — KR33与standardCauchy。**
12生产源2135行，174actual declarations/std3，`audit/KRCauchyCheck.lean` 10实际
root-only消费者；8TYPE+VALUE closures、16actualVALUEedges。
inventory `logs/tidal_kr_cauchy_stage49_actual_inventory_20261126.json`
SHA `c02077f7cb4184179514998d12923368b575aeb1c9f9d61c33640172a76aaaba`。
run `tidal_kr_cauchy_root_r1`、`tidal_kr_cauchy_consumer_r5`、
`tidal_kr_cauchy_dependencies_r1`、`tidal_kr_cauchy_scan_r1`实rc0/externalPASS，
814files/0findings。actualsource/type/边界详见`SG_TIDAL_KR_CAUCHY_STAGE49_20261126.md`。

**E50 — literal normal比较与smooth-QEI证明DAG。**
11生产源2956行，212actual declarations/std3，`audit/NormalLiteratureCheck.lean`
8实际root-only消费者；`audit/NormalLiteratureDependencies.lean` 13TYPE+VALUEtargets
（6actualGate+7genericanalytic）及22直接proofVALUEedges。
inventory `logs/tidal_normal_literature_stage50_actual_inventory_20261126.json`
SHA `cf1422606ccb527e1b9565e2873fbb87321a9b7910a1e79779847654b3ce0b47`。
`tidal_normal_literature_root_r1`、`tidal_normal_literature_consumer_r1`、
`tidal_normal_literature_dependencies_r1`、`tidal_normal_literature_scan_r1`
均已读到真实`scoped_command_fail=0`，externalintegrity pass=true；817files/0findings。
这是已验收后的生产source，不能用早期sealed NOT_COMPILED字节代替它。
old r1–r18 的development失败保持FAIL，即使其中有些leaf当时单独Built。

E50的`SingularityLabAudit.NormalLiterature.actualSameNormalConsumer`实际类型同时保留
same maximal G₊/D₊、J⊆D₊、无未来carrierendpoint、真实合法past段、properTime=s、
AC/locLip距离=s、actualMean0、Ric0=−12/futureRic<0，以及GS/FG/FK31/FK44失败。
依赖审计检查这些实际proofvalues到actualGate、actualmetric、实际smoothtrial构造/limits的
调用，排除旧false/provider/geodesic-only-Cauchycore或wave spacetime替换。

**E51 — HE literal envelope、within-C¹大类及同G/D联合层：有界PASS，不是finalV。**
5生产源846行，59actualdeclarations/std3；`audit/HEEnvelopeCheck.lean`仅import根，
10actualtermconsumers。`audit/HEEnvelopeDependencies.lean`检查12actualGateTYPE+VALUE
closures及17直接proofVALUEedges，含private/off-prefix声明及sameGate/provider排除。
库存 `logs/tidal_he_envelope_stage51_actual_inventory_20261126.json` SHA
`4a7030dd7e9f553e7580ec436d8f1b0b4bb00303fd3e0015788b3b4e0e850ea9`。
四run为`tidal_he_root_r2`、`tidal_he_consumer_r1`、`tidal_he_dependencies_r1`、
`tidal_he_scan_r1`，全部真实rc0/externalPASS；scan823files/0findings。本作者只读这些回执，
不从audit源码推通过；各库存source/audit SHA与本稿读取字节的对齐见新增source map。
base层的actualclock-bound、within层的actualACmetricbound和joint的sameG/D回送均在
实际proofVALUE审计中核对。`same_actual_maximal_normal_all_comparisons_he_withinC1`
直接调用旧HE joint和same_extension_within，保留所有旧GS/FG/FK失败数据。
历史`tidal_he_within_r1`等失败保持原样；修复只加显式`mem_insert_of_mem 0`及范围内
API/notation，不以新稿抹去旧NOT_COMPILED或FAIL。未新增hyp/heartbeat。

这里的“std3”仅指每项axioms⊆`{propext, Classical.choice, Quot.sound}`。
这些counts包含定义与分析辅助引理，不是同数量的singularitytheorems。
各阶段incremental/scopedPASS都不等于同一最终源码提交上的isolatedcold/fullrootfresh。

## 原页与来源可信范围

本地原件为`sources/`中的Borde1987、KannarRacz1992、GallowaySenovilla2010、
FewsterGalloway2011、FewsterKontou2020及FewsterKontou2022_arxiv2021 PDFs；页码沿冻结表。
Borde原件771467bytes/15pages，SHA
`eaad26506a4f856b162eeb04806f3556f66e22d669051d5984ad393d42d35e27`；PDF1是封面，
正文印刷343–356=PDF2–15，不能把Focusing2的p347误标另一PDF页。
GS/FG/KR/FK原页/layout在`logs/tidal_borde_d2_primary_pages_20261125/`，
FK Beta/Appendix额外页在`logs/tidal_d2_fk44_pages_20261126/`。
原页与误排的具体审阅由独立原文记录保存，本稿不把作者draft称为独立同行评审。
HE官方CambridgeChapter6和原书p11extension约定的primary链接/读取provenance见
`SG_TIDAL_D2_FG_LITERAL_CURVE_CONVENTION_20261126.md`及
`SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md`；后者明确纠正“全书未定义
closed-domainextension”的说法。原章版权文件不复制入本稿或工程。

Tipler1978与CE1980的本地PDF bytes仍无，旧一手读取记录是
`logs/tidal_literature_source_provenance_20261124.json`、
`notes/SG_TIDAL_LITERATURE_UPDATE_STAGE44_20261125.md`及原冻结表。
不能为统一表格外观补造SHA、声称本轮像素核对或从二手文献填新量词。
source map分别绑定当前生产/库存/回执和这些原文记录，避免只转述旧report。

## Bounce、G1、G2 的证据隔离

| 模型 | 已证的本模型内容 | 文献比较能支持什么 | 明确不能移用 |
|---|---|---|---|
| **BounceWindow** | `BounceWindow.actual_goalWitness`、`spacetime_goalPackage`：同一actualconnected4DsmoothWindow，H∧New∧¬Old、两完整测试族非空、同一completeTL负Ricci有冻结补偿、null全部起点双方向；`spacetime_incomplete_endpoint`调用旧总消费者给同actualmaxG/D有限未取到upper OR lower端点。旧ABV验收真实。 | 对经典逐点Old→New的正向严格弱化证书；它与Tipler1978 Thm4适用范围交叠，已有每completeunitTL的L¹strictpositive总Ricci及NCC。 | 不能作为G2的negative-total null、ALLN或本D2 all-affine Borde/KR反例；不据它宣称超越Tipler、物理不可延拓或文献首次。 |
| **G1 finite-pulse wave** | 实际完整axisnull同线上L¹negativeRicci、ALL固定parallelunit方向×ALLsmoothcompactscalar test的Q≥0、指定six-space负M及actualconjugacy；parallelnull vLine违反generic。Stage34actualtypes/root证据保留。 | 显示固定方向标量与随参数变方向的有限向量index的覆盖差异；可用L¹negative total做F2类通用分析，但不能偷G2的逐点strictR余量。 | 不满足G2全局H；G1pulse外朝外半线可能前缀恒0，不能移用G2 F1每起点/取向否定；periodic背景r=−2/5非L¹，不能当finitepulse。 |
| **G2 Gate** | `G2Strict.actual_global_strict_instance`：同S/I³原H、frozenN覆盖ALLcompleteunitTL/nonzeroNL、两族实际非空；同γ₋ L¹negativeRicci/负sixM/actualconj/¬New；`finite_actual_affine_endpoint`保留actualmaxG/D及有限未取到upper OR lower。本D2追加E46–50实际normal、hat、Cauchy、literal触发判定。 | 本23项所有same-S/globalFAIL与新增same-I³法向比较只用它自己的actualmetric/normal/curvature。可主张这些明确充分前提不覆盖本例而SG指定N与一般endpoint成立。 | 未证明任一文献的原条件⇒项目N并给匹配结论，故不称对该文献strictgeneralization；不能将一般causal上OR下端点加强为futureTL或futureNL定向结论。 |

## 本稿结论及总目标边界

冻结的23项均有逐行原文域、初始对象、全局/物理输入、结论和同G2具体判定；
其中原全局null分支通过真实noncompact-standard-Cauchy必要输入失败分层，
GS/FG/FK时类normal分支通过同一次G₊/D₊的实际II/曲率与原strict/非strictthreshold判定，
Borde/KR/CE通过γ₋的原量词反证。独立QEI、另选codim2载体局部问题和量子态存在问题
未被伪写为false。

**仍待验收：本FINAL_CANDIDATE的d3独立复核、root对最终合并声明与源码绑定的接受，
以及新增合同要求同一最终源码提交上的隔离cleanbuild/fulltransitivefresh与全套最终审计。**
FG51-R.C0HE的原数学槽已由生产superclass上界+originalsmoothnormal下界覆盖，
E51有界root/type/value/axiom/lexical真实PASS；这些不等于最终combinedV。 本稿不以Stage50或历史31PASS替代新最终V，亦不改SGgoal状态。

这些都是形式Lorentz几何及测地线端点结论。尚未建立特定matter/EFE解、MGHD、
不可延拓性、曲率爆破或因果边界/无穷远的SCC/WCCC框架；因此不推出SCC/WCCC，
也不能因局部focal或finite-index结果就宣称完整物理Penrose定理。
