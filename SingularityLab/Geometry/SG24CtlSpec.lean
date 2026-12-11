import SingularityLab.Geometry.SG24Spec
import SingularityLab.Geometry.SG23CtlSpec

/-!
# SG-24 C1 (control part): necessary positive and negative controls as transparent Props

Written and type-checked **before** any SG-24 main proof.  Input constructions are plain
definitions; every target is a `Prop`.  The objects are the frozen SG-23 ones (`SG23Spec.Spw`,
`PlaneWave.gamT`, `TwoChart.S`, `TwoChart.gamma`, `SG23Spec.vTC`, `HalfSpace.SH`,
`HalfSpace.gammaH`).

* §6.1 `ControlPWConjugate`: `J = sin t e_x` is an actual `C²` Jacobi field of the same plane wave
  along `gamT` (actual `D_tJ = cos t e_x`), `J 0 = J π = 0`, `D_tJ(0) = e_x ≠ 0`, hence the new
  conjugacy `(0, π)`; and the three-piece output block of the general root on
  `[a, b] = [0, 2π]`, `t₀ = 0` (degenerate first piece), `t₁ = π`.
* §6.2 `ControlTwoChartSplice`: strict-`C²` two-chart space-time (`g` not `C³` at `0`, neither
  chart contains the segment), `V = (4 − t²) e₁` split at `0` with `V 0 ≠ 0`: strictly equal
  junction and fixed outer endpoints for all `s`, the splice block on `[-2,0] ∪ [0,2]`, total index
  `5824/9`, `Λ₁(0) = 0`, `Λ₁'(0) = −5824/9`.
* §7.1 `NegativeEndConjugate`: endpoint conjugacy on `[0, π]` in the same plane wave: actual
  conjugacy, `I_[0,π](J) = 0`, the actual radial family is `(t, t/2, s sin t, 0)` with
  `e = −1 + s² cos 2t`, the general root gives `L₁(0) = 0`, `L₁'(0) = 0`, and for `|s| < 1` the
  slices are fixed-endpoint `C¹` future timelike with `L(s) ≤ π`.
* §7.2 `NegativeFlatNoConjugate`: flat half-space, `γH = t e₀`: every actual Jacobi field with
  `J 0 = J 1 = 0` vanishes identically (so `D_tJ(0) = 0`), and `(0,1)` is not conjugate.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG24Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

section PlaneWaveCtl

open Minkowski (E4 ev)

/-- (Input) `J(t) = sin t e_x` along `gamT`. -/
noncomputable def jPW (t : ℝ) : E4 := Real.sin t • ev 2

/-- (Input) the explicit family `(t, t/2, s sin t, 0) = gamT t + (s sin t) e_x`. -/
noncomputable def famPW (s t : ℝ) : E4 := PlaneWave.gamT t + (s * Real.sin t) • ev 2

/-- **§6.1** nonempty interior conjugacy in the actual plane wave, through the general root. -/
def ControlPWConjugate : Prop :=
  SG23Spec.Spw.IsJacobiAlong PlaneWave.gamT jPW univ ∧
  (∀ t : ℝ, SG23Spec.Spw.covDA PlaneWave.gamT jPW t = Real.cos t • ev 2) ∧
  jPW 0 = 0 ∧ jPW Real.pi = 0 ∧ SG23Spec.Spw.covDA PlaneWave.gamT jPW 0 = ev 2 ∧
  (ev 2 : E4) ≠ 0 ∧
  SG23Spec.Spw.IsConjugateAlong PlaneWave.gamT univ 0 Real.pi ∧
  (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamT (vel PlaneWave.gamT) (vel PlaneWave.gamT) t = -1) ∧
  (∀ t : ℝ, SG23Spec.Spw.IsFutureVecC2 (PlaneWave.gamT t) (vel PlaneWave.gamT t)) ∧
  PiecewiseLongerProps SG23Spec.Spw PlaneWave.gamT univ 0 0 Real.pi (2 * Real.pi)

/-- **§7.1** endpoint conjugacy on `[0, π]`: zero index, explicit actual radial family, no strict
gain of this family. -/
def NegativeEndConjugate : Prop :=
  SG23Spec.Spw.IsConjugateAlong PlaneWave.gamT univ 0 Real.pi ∧
  jPW 0 = 0 ∧ jPW Real.pi = 0 ∧ SG23Spec.Spw.covDA PlaneWave.gamT jPW 0 ≠ 0 ∧
  SG23Spec.Spw.indexForm PlaneWave.gamT jPW 0 Real.pi = 0 ∧
  (∀ s t : ℝ, s ∈ SG23Spec.Spw.radialDom PlaneWave.gamT jPW t ∧
    SG23Spec.Spw.radialVar PlaneWave.gamT jPW s t = famPW s t) ∧
  (∀ s t : ℝ, SG23Spec.Spw.energyDensity PlaneWave.gamT jPW s t = -1 + s ^ 2 * Real.cos (2 * t)) ∧
  (∃ δ > (0 : ℝ), ∃ L₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-δ) δ, HasDerivAt
      (fun σ => SG23Spec.Spw.properTimeC2 (SG23Spec.Spw.radialSlice PlaneWave.gamT jPW σ) 0 Real.pi)
      (L₁ s) s) ∧ L₁ 0 = 0 ∧ HasDerivAt L₁ 0 0) ∧
  ∀ s : ℝ, |s| < 1 →
    SG23Spec.Spw.IsFutureTimelikeC1On (SG23Spec.Spw.radialSlice PlaneWave.gamT jPW s) 0 Real.pi ∧
    SG23Spec.Spw.radialVar PlaneWave.gamT jPW s 0 = PlaneWave.gamT 0 ∧
    SG23Spec.Spw.radialVar PlaneWave.gamT jPW s Real.pi = PlaneWave.gamT Real.pi ∧
    SG23Spec.Spw.properTimeC2 (SG23Spec.Spw.radialSlice PlaneWave.gamT jPW s) 0 Real.pi ≤ Real.pi

end PlaneWaveCtl

section TwoChartCtl

open TwoChart

/-- **§6.2** strict-`C²` two-chart splice with nonzero junction value, through the new splice
root. -/
def ControlTwoChartSplice : Prop :=
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  gamma 2 ∉ eMinus.source ∧ gamma (-2) ∉ ePlus.source ∧
  SG23Spec.vTC 0 ≠ 0 ∧
  (∀ s : ℝ, S.radialVar gamma SG23Spec.vTC s (-2) = gamma (-2) ∧
    S.radialVar gamma SG23Spec.vTC s 2 = gamma 2) ∧
  S.indexForm gamma SG23Spec.vTC (-2) 0 + S.indexForm gamma SG23Spec.vTC 0 2 = 5824 / 9 ∧
  ∃ δ : ℝ, SpliceProps S gamma SG23Spec.vTC SG23Spec.vTC (-2) 0 2 δ ∧
    ∃ Λ₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt
        (fun σ => S.properTimeC2 (S.radialSlice gamma SG23Spec.vTC σ) (-2) 0 +
          S.properTimeC2 (S.radialSlice gamma SG23Spec.vTC σ) 0 2) (Λ₁ s) s) ∧
      Λ₁ 0 = 0 ∧ HasDerivAt Λ₁ (-(5824 / 9)) 0

end TwoChartCtl

section HalfCtl

open HalfSpace

/-- **§7.2** flat half-space: no actual conjugate pair `(0, 1)` along `γH`. -/
def NegativeFlatNoConjugate : Prop :=
  (∀ J : ℝ → E4, SH.IsJacobiAlong gammaH J univ → J 0 = 0 → J 1 = 0 →
    (∀ t : ℝ, J t = 0) ∧ SH.covDA gammaH J 0 = 0) ∧
  ¬ SH.IsConjugateAlong gammaH univ 0 1

end HalfCtl

end SG24Spec

end SingularityLab.Geometry
