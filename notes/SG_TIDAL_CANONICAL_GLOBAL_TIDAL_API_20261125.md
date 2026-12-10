# Canonical actual global tidal decomposition / positive effective remainder

2026-11-25 +08。**NOT COMPILED / NOTES ONLY**。草稿 `notes/SG_TIDAL_CANONICAL_GLOBAL_TIDAL_20261125.lean.txt`（120行），SHA `0fa90ea2b4f32cb71deab38a4e730cb5cdcaf3aa6141ac2d4ad6af29ff585ca1`，拟生产 `Geometry/RadialWarpCanonicalGlobalTidal.lean`。仅当前固定ControlledTube实际canonical null曲线及实际canonical parallel屏幕；本代理没有Lean/lake/validator、production/root/audit/scripts/HEAD/旧回执写入或新代理。root独占生产编译；本txt始终NOT COMPILED，不借旧stage或原ABV回执。

## 真实定义与目标

τ(s)=nullTime collarWarp ... s=affineClock.symm(s)，ζ(s)=blend(τ(s))，C(s)=nullPointTidalScalar collarWarp(τ(s))。C使用已经证明的实际affineγ及实际屏幕缩放，未将unit-u潮汐或非affine t时间误当实际K。

实际profile P(s)=rotatingPulseK pulseLength(s−10)，pulseLength=200π，r0(s)>0来自已验显式函数。新定义仅为真实标量

`reff(s)=ζ(s)r0(s)−(1−ζ(s))C(s)`。

目标是**实际**`ControlledTube.spacetime.toC2.tidalA nullLine canonicalScreen s=P(s)−reff(s)•Id`，以及∀s，reff(s)>0。没有将K/reff正性/Ric字段作为输入，也未定义实际K为目标式。

## 最小实际证明链与精确 API

1. `RotatingFinitePulse.lean:83 rotatingPulseA_zero_outside`只有A点值0。必须在严格t<−3上用真实Iio邻域构造A=ᶠ[𝓝t]0，随后`EventuallyEq.deriv_eq`得到A′(t)=0。B′已有`:35 rotatingPulseB_deriv`，其实际值=A(t)*angle′(t)，故为0。再展开真实`:17 rotatingPulseK`及tidalPartitionProfile得Kpulse(t)=0。本稿generic `rotatingPulseK_zero_left`如此证明，不从A(t)=0伪推A′=0。
2. `RadialWarpControlTraces.lean:108 blend_one`给τ²≥9/256⇒ζ=1；因此ζ≠1⇒τ²<9/256⇒τ<1/2（past τ也覆盖，不假设τ≥0）。`ControlledNullWindow.affineClock_strictMono`与实际`affineClock.apply_symm_apply`给s<clock(1/2)，再`:affineClock_le_twice`在1/2处得clock(1/2)≤1，所以s<1，进而s−10<−3。真实P=0。
3. Pulse真实支持左端是−3；仅有s<9不够：例如s=8时s−10=−2处已有pulse plateau。旧不充分门槛不用于本稿。证明中实际得到更强s−10<−9，余量充足。
4. `controlledMetric_tidal`为真实构造Tube metric的实际axis tidal公式；与`Tube.c2_completeNull_tidalA`、actual τ/angle及clock inverse组合，得到所有s的真实混合式`Kactual=((1−ζ)C)•I+ζ•targetK(s)`。未只在s≥9的外窗口复用旧target equality，必须处理inner collar。
5. ζ=1时ζP=P；ζ≠1时由真实P=0仍有ζP=P。因此对原实际混合矩阵逐entry代数化简得Kactual=P−reff I。`targetK`仍用现有真实pulse−r0 I定义。
6. reff>0分两类：ζ=1时reff=r0>0；ζ≠1时P=0，用同实际curve/frame的`spacetime.toC2.tidalA_trace_null nullLine_nullFrame ...`和同S `toC2_ricA`，结合已验`nullLine_ricA_neg s`得traceKactual=−2reff<0，从而reff>0。**不能**仅凭全局traceK<0和traceP≤0就推出reff>0，故两个分支都实际需要。
7. `restrictedNullLine_c2_tidalA`已证新Good载体/同指定新nullLine的真实tidal字典，给相同global decomposition的Good特例。它只转移实际同曲线tensor，未扩大到所有曲线或整个carrier的结构性质。

拟9个public：generic pulse-zero-left、3标量定义、guarded actualPzero、actualfullblend、actualglobalK、reffpos、Good newS实际K消费者。scope中无Jacobi输入、无全局profileprovider。若production的standalone factory TC需要parent Nonempty，应像已验RestrictedNullFrame一样从实际nullLine(0)构造private local proof；不能加入外部非空控制。proof中的alias/change/trace simplification均未经Lean，须root真实run判定。

## 未证明与用途边界

本块只给实际globalK及reff正性，尚未证明reff连续/L1、实际fixed-direction物理index积分恒等式或对全部可适用平行screen/gauge代表的fixedQ非负；这些仍须实际API/积分审计。真实有限pulse的原fixedQ结论不能未经转接就声称是此S的结论。未把周期trace当L1，也没有以局部target窗口覆盖全线。

同Good新S的这条完整null已由旧实际定理有负Ric积分/负sixM/actualconj；新的scalar decomposition并不证明全部complete TL/null的N，不给connected/gates/component、sameS完整TL族、全H/N、原三支focal/全局核心或有限未取到端点。G1/G2/G3/新最终V保持其原OPEN/PARTIAL状态，NewFixed仍没有NCC字段。

所有读时真实参考源码SHA和HEAD、草稿/API/snapshot字节均封于独占snapshot/readback；未修改旧fixed-direction路线或历史错误记录。
