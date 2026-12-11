# Canonical/Good nullLine：ALL fixed unit directions、ALL smooth compact scalar tests

2026-11-25 +08。**NOT COMPILED / NOTES ONLY**。两份完整候选：

| 草稿 | 行 | SHA256 | 拟生产 |
|---|---:|---|---|
| SG_TIDAL_SHIFTED_PULSE_FIXED_INDEX_20261125.lean.txt | 55 | d71242fd4d69cc17b422a8a6daf03db776666ef4285b6de6c102ba2443c39432 | MatrixODE/ShiftedPulseFixedIndex.lean |
| SG_TIDAL_CANONICAL_FIXED_INDEX_20261125.lean.txt | 110 | d54626432d5d08243013af3a36951e45db89f9fcb01ae151c60ed9dfc14c2bbb | Geometry/RadialWarpCanonicalFixedIndex.lean |

文件均在notes/，本代理未编译、未运行lake/validator、未写production/root/audit/scripts/HEAD/旧回执，未开代理。root唯一编译；实际CanonicalGlobalTidal的新增量PASS不自动覆盖本两稿，也不追认历史txt已编译。

## 输出的精确量词

在固定actual prototype `spacetime/nullLine`及fixedactual Good `negativeRegionSpacetime/negativeRegionNullLine`各自的**实际canonical fullparallel screen**上，对每个e:Fin2→ℝ满足e·e=1，以及每个f:ℝ→ℝ满足真实ContDiff∞/HasCompactSupport，给出

`Integrable(actual indexDensity γ (c2ScreenLift canonicalScreen (fun s=>f(s)•e)))`

与全线该实际density积分≥0。e是任意unit vector，不只两条坐标轴；由实际frame配对/parallel性质，它表示真实平行单位screen方向。证明未量化未提供实际可微lift的abstract quotient section，也未假称本稿已公开更强的“任意E4 fullparallel normal V”总wrapper；后者可结合已有frame/gauge/quotient接口另整理。当前量词完整覆盖ALL固定unit screen coefficients × ALL C∞紧支撑实f。

## 纯平移脉冲块：两边确实可积，且是真整函数平移

`rotatingPulse_shift_fixed_fullLine L δ he hf hcf`允许任意实L/δ，profile为真实rotatingPulseK L(s−δ)。令真实整函数g(u)=f(u+δ)，先用hf∞ composition和compact-support homeomorphism证明g∞/compact；真实HasDerivAt链式给g′(u)=f′(u+δ)。

定义F(s)=index(P(s−δ),f(s)e,f′(s)e)，G(u)=index(P(u),g(u)e,g′(u)e)。证明whole identity F(u+δ)=G(u)，因此F(s)=G(s−δ)。先由既有真实`rotatingPulse_fixed_integrable L e hg hcg`证明G可积，再由真实Lebesgue `Integrable.comp_add_right (−δ)`及whole identity证明F可积。不是借非可积Bochner总积分默认0。

实际integral_add_right_eq_self给∫F(u+δ)=∫F，whole integrand identity给∫F=∫G。旧rotatingPulse_fixed_fullLine_nonneg的真实g测试给∫G≥0，故∫F≥0。ω、Jacobi、焦点和几何provider均不参与平移块。

## 实际geometry块：独立证明actual density可积，再积分单调

`nullLine_tidalA_continuous`由actual C² geodesic/actualfullparallelframe→每个tidalA entry ContinuousOn univ→整actualK Continuous，不假设reff可微或L1。

`tidalFixedIndex_integrable`对actualK Continuous、真实f∞ compact直接给actual矩阵index integrable。其旧证明用f及f′的真实零germ/compact support，并非仅点值0推导f′0。与此同时纯shift lemma已经给Pshift index Integrable。两边I均已建立，才调用实际MeasureTheory.integral_mono。

新纯代数`indexIntegrand_sub_scalarId`给

`index(K−rI,v,p)=index(K,v,p)+r*(v·v)`。

同actual canonical K=Pshift−reff I、真实reff>0和dot_self_nonneg给逐点indexActual≥indexPshift，再用两边Integrable及旧shift非负积分，得actual矩阵index全线非负。没有假设实际Q≥0字段，也没有推断全局reff∈L1；fcompact已足够。

`nullLine_fixed_density`从真实f导数和已验c2ScreenLift_indexDensity识别actual covDA/Riemann物理density；`nullLine_fixed_fullLine`将可积/非负接到原actualS/nullLine。Good版本重新使用**Good新S实际frame**计算其actualdensity，再消费已证negativeRegionNullLine_tidalA_global与prototype actualK等式，因此仍为同Good/newcurve的实际物理结论，不跨carrier偷用物理定义。

## 已读准确 API

| API | 实际来源/边界 |
|---|---|
| rotatingPulse_fixed_integrable/fullLine_nonneg | MatrixODE/RotatingPulseIndex，有限pulse的ALLunit e/ALL∞compact f，不把periodic trace当L1。 |
| tidalFixedIndex_integrable | 同文件，任意finite-d continuous actualK，紧支撑测试真实I，不要求单位e。 |
| MeasureTheory.integral_add_right_eq_self | Mathlib/MeasureTheory/Group/Integral.lean:102的to_additive生成接口；原multiplicative theorem为integral_mul_right_eq_self，对右不变measure。real volume满足，输出∫F(u+δ)=∫F。 |
| Integrable.comp_add_right | 同文件:139 to_additive，真实right-translation preserves integrability；本稿实际用于G(s−δ)。 |
| HasCompactSupport.comp_homeomorph | Mathlib/Topology/Algebra/Support.lean:564 to_additive，由closed embedding/compact support导出；本稿Homeomorph.addRight δ得到g=f∘translate。 |
| MeasureTheory.integral_mono | Bochner/Basic.lean:635，明确需要两边Integrable再pointwise≤；这里两项都从实际定理证明。 |
| c2ScreenLift_indexDensity | Geometry/C2TidalScreenLift.lean:72，actualhF/合法point/真实HasVDerivAt后给actualphysicaldensity=index actualK。 |
| actualK全线与reffpos | 实际RadialWarpCanonicalGlobalTidal.nullLine_tidalA_global/canonicalEffectiveR_pos及Good newS同tensor字典，无外K/reff positivity/provider。 |

拟7public：pure shift1，scalarId index algebra1，actualK continuous1、actual matrix fixed certificate1、actualdensity1、prototype physical certificate1、Good physical certificate1。代码未经Lean，若import/alias/TC/simp匹配有真实失败，由root新生产run修复，不回写历史txt。

## 严格范围

此为指定canonical完整null单线、固定screen方向的分离。未声称reff L1、一般Sobolev/piecewise-C1测试类、任意abstract quotient representative的同名总定理或任何文献前提已经判FAIL。没有证明全部complete TL/null的N、Good连通/gates/component或完整TL族；不据此关闭G2/G3或新finalV，不把同线actualconj称全球不完备。NewFixed仍没有NCC字段。

读时HEAD、参考实际源码SHA与两稿/API/snapshot真实字节封于独占snapshot/readback。原ABV验收和既有G1 mathREADY状态保持，本稿不修改任何goal完成标记。
