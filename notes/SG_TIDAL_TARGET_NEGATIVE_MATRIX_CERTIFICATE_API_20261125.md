# Fixed shifted target matrix — full certificate draft continuation

2026-11-25 +08. **NOT COMPILED.** This continuation proposes the complete finite-index/matrix proof, after the previously sealed partial-bounds note. No Lean/lake/validator/source scan or agent was run. Only new notes/logs written; production/root/audit/scripts/HEAD/old files unchanged. HEAD read `2c5b8f6a5f63b59376e50ade650d0743349c1267`. Not covered by Stage25 receipts and not a physical conjugacy theorem.

Draft `notes/SG_TIDAL_TARGET_NEGATIVE_MATRIX_CERTIFICATE_20261125.lean.txt`: 131 lines, SHA `ba330dd720fd016b9bf79f1865696af4a6f65a07ac457af3fd25ef70333620fd`. It imports the agreed actual production `RadialWarpTargetMatrixBounds` API, separately copied and validated by root; this author's new certificate itself is not compiled. Actual read reference bytes are SHA-bound in the paired snapshot. Older bounds-only txt/PLAN remains its true PENDING historical artifact; it is not overwritten or retrospectively marked compiled.

The profile is the fixed actual `targetK(s)=rotatingPulseK L(s−10)−r0(s)Id₂`, with L=200π. The actual prescribed field is `W(s)=rotatingCutoffTrial L(s−10)` and its actual translated old prime. No Jacobi, focal, solution or negative-direction provider is an input.

On s∈[9,L+11], u=s−10∈[-1,L+1] lies inside the actual wider pulse plateau [-2,L+2]. The old actual pulse theorem identifies Kpulse(u)=rotatingK(u). The actual index perturbation has the **positive** sign

`density(targetK,W,Wprime) = oldDensity(s−10) + r0(s)*(W(s) dot W(s))`.

The existing real dot-norm bound≤2 and r0(s)≤1/672400 for s≥9 give point cost≤2/672400. True continuity of the old rotating profile, trial/prime and real r0 gives interval integrability of every summand. The draft uses actual `intervalIntegral.integral_add` and actual unconditional `integral_comp_sub_right` to shift the old density back to [-1,L+1]. The latter is invoked with **named** `(f:=q) (a:=9) (b:=L+11)` parameters and shift10, avoiding the positional-argument API issue recorded in the old partial txt.

The actual constant integral has value `(L+2)*(2/672400)`. Real.pi<4 gives L+2<802, hence actual increment≤1604/672400<1/4. The already-checked old `rotatingCutoffTrial_index_margin` is strictly <−3/4, so the same shifted prescribed field has actual index **<−1/2**, in particular <0. No trace average or Loewner comparison substitutes for this sign-sensitive bound.

The whole-function parameter identity is

`tidalUnitParameter 9 (L+11) s = tidalUnitParameter (-1) (L+1) (s−10)`.

Both actual interval lengths are L+2. With χ=`tidalUnitRampCutoff L`, ω=2(L+2), the **same explicit rotatingSixCoefficients** and this identity make both the six-field and six-prime field exactly the shifted old trial/prime on all real s. Existing actual `rotatingSixTrial_eq` and `rotatingSixTrialPrime_eq` supply the old identities; no coefficients are chosen after seeing a Jacobi solution, and there is no derivative-renormalization factor under this slope-one shift. The old phase offset2 is retained automatically by the translated interval.

Actual targetK continuity and actual cutoff C∞ then discharge the real `tidalSixMatrix_quadratic` hypotheses. The actual finite integral matrix quadratic evaluation equals the negative index above; the final proposed public statement is cMc<0 at [9,L+11], with a conjunction adding the already-proved c≠0. This is matrix-layer data only. Actual endpoint zeros follow from the already-proved χ(0)=χ(1)=0; whole-space/frame/gauge/domain/invariance obligations are not silently claimed by this certificate.

Root still must validate elaboration of finite-function equalities, the generic continuous dot/mulVec wrappers, real interval addition and matrix quadratic rewrites. The exact mathematical route is supplied with no axiom/sorry or external hneg hypothesis, but no new kernel type/axiom receipt exists yet for this txt. The next actual-spacetime consumer must prove the **same actual null curve's tidal matrix agrees with targetK on this actual finite interval** and then call the proved C² six-test theorem. Until that is actually done, no actual conjugacy or G1/global H/N/G2/new final V is asserted.
