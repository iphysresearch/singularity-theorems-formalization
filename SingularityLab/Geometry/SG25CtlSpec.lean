import SingularityLab.Geometry.SG25Spec
import SingularityLab.Geometry.SG24CtlSpec
import SingularityLab.Geometry.C2TwoChartFieldDefs
import SingularityLab.Geometry.C2HalfDefs

/-!
# SG-25 C1 (control part): necessary positive and negative controls as transparent Props

Written and type-checked **before** any SG-25 main proof.  Input constructions are plain
definitions; every target is a `Prop`.  The objects are the frozen ones: the actual plane wave
`SG23Spec.Spw` (`q ≡ 2`, through `toC2`) with its null axis `PlaneWave.gamN`, `SG24Spec.jPW`,
`SG23Spec.vPW`; the strict-`C²` two-chart space-time `TwoChart.S` with its null curve
`TwoChart.gammaN` and parallel `TwoChart.nAux`; the flat half-space `HalfSpace.SH`.

* §6.1 `ControlPWNullConjugate`: `J = sin t e_x` is an actual `C²` Jacobi field along the null
  axis, actual conjugacy `(0, π)`, and the output of the general null main root on
  `(a,t₀,t₁,b) = (0,0,π,2π)` (degenerate first piece) and `(−1,0,π,2π)` (non-degenerate).
* §6.2 `ControlPWCorrection`: `V = sin(t/2) e_x`, `I = −3π/4`, `c = −3/8`, the given parallel
  `L = e_v` (`g(K,L) = −1`), `h₀ = −5 sin t / 8`, `Z = (5 sin t / 8) e_v`, the actual corrected
  family `(t, 5s² sin t/16, s sin(t/2), 0)` with energy `−3s²/8`, `C¹` future-timelike
  fixed-endpoint slices for `0 < |s| < 1`, and the output of the correction bridge.
* §6.3 `ControlTwoChartPeano`: strict `C²` (not `C³`) two-chart metric, the null curve leaves each
  chart, `V = f e₁`, `Z = ψ nAux` (`f = 4 − t²`, `ψ = f a'`), `Z` not `C²` in a fixed chart,
  `Q = (af' + a'f)² + a a'' f² − ψ'`, fixed outer endpoints for every `s`, the common-family blocks
  and the uniform second-order estimate (no sign of `Q`, no conjugacy claimed).
* §7.1 `NegativeUncorrectedPW`: negative index, yet the uncorrected actual radial family has
  energy `s²(−3 + 5 cos t)/8`, positive at `t = 0`, so no slice is future timelike; the corrected
  energy of the same data is `−3s²/8`.
* §7.2 `NegativeFlatNullNoConnection`: flat half-space null `γF(t) = t(e₀ + e₂)`: no actual
  conjugacy `(0,1)` and no three-piece actual `C¹` future-timelike connection `γF 0 → γF 1`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG25Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

section PlaneWaveCtl

open Minkowski (E4 ev)

/-- (Input) the explicit correction `Z(t) = (5 sin t / 8) e_v` along `γN`. -/
noncomputable def zPW (t : ℝ) : E4 := (5 * Real.sin t / 8) • ev 1

/-- (Input) the closed-form corrected family `(t, 5s² sin t / 16, s sin(t/2), 0)`. -/
noncomputable def famCorrPW (s t : ℝ) : E4 :=
  ![t, 5 * s ^ 2 * Real.sin t / 16, s * Real.sin (t / 2), 0]

/-- (Input) the closed-form uncorrected family `(t, 0, s sin(t/2), 0)`. -/
noncomputable def famUncPW (s t : ℝ) : E4 := ![t, 0, s * Real.sin (t / 2), 0]

/-- **§6.1** nonempty interior null conjugacy in the actual plane wave, through the general
null main root (degenerate and non-degenerate first piece). -/
def ControlPWNullConjugate : Prop :=
  SG23Spec.Spw.IsSpacetimeGeodesic PlaneWave.gamN univ ∧
  SG23Spec.Spw.IsJacobiAlong PlaneWave.gamN SG24Spec.jPW univ ∧
  (∀ t : ℝ, SG23Spec.Spw.covDA PlaneWave.gamN SG24Spec.jPW t = Real.cos t • ev 2) ∧
  SG24Spec.jPW 0 = 0 ∧ SG24Spec.jPW Real.pi = 0 ∧
  SG23Spec.Spw.covDA PlaneWave.gamN SG24Spec.jPW 0 = ev 2 ∧ (ev 2 : E4) ≠ 0 ∧
  SG23Spec.Spw.IsConjugateAlong PlaneWave.gamN univ 0 Real.pi ∧
  (∀ t : ℝ, vel (E := E4) PlaneWave.gamN t = ev 0) ∧ (ev 0 : E4) ≠ 0 ∧
  (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (vel PlaneWave.gamN) t = 0) ∧
  (∀ t : ℝ, SG23Spec.Spw.IsFutureVecC2 (PlaneWave.gamN t) (vel PlaneWave.gamN t)) ∧
  NullConnectionProps SG23Spec.Spw PlaneWave.gamN univ 0 0 Real.pi (2 * Real.pi) ∧
  NullConnectionProps SG23Spec.Spw PlaneWave.gamN univ (-1) 0 Real.pi (2 * Real.pi)

/-- **§6.2** explicit negative-index correction in the same plane wave, through the correction
bridge with the given parallel `L = e_v`. -/
def ControlPWCorrection : Prop :=
  SG23Spec.Spw.IsParallelAlong PlaneWave.gamN (fun _ => ev 1) univ ∧
  (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (fun _ => ev 1) t = -1) ∧
  C1Along PlaneWave.gamN SG23Spec.vPW univ ∧
  (∀ t : ℝ, SG23Spec.Spw.gA PlaneWave.gamN SG23Spec.vPW (vel PlaneWave.gamN) t = 0) ∧
  (∀ t : ℝ, SG23Spec.Spw.indexDensity PlaneWave.gamN SG23Spec.vPW t =
    (-3 + 5 * Real.cos t) / 8) ∧
  SG23Spec.Spw.indexForm PlaneWave.gamN SG23Spec.vPW 0 (2 * Real.pi) = -(3 * Real.pi / 4) ∧
  SG23Spec.Spw.corrSlope PlaneWave.gamN SG23Spec.vPW (fun _ => (0 : E4)) (fun _ => (0 : E4))
    0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) = -(3 / 8) ∧
  (∀ t : ℝ, SG23Spec.Spw.corrH0 PlaneWave.gamN SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) t = -(5 * Real.sin t / 8)) ∧
  (∀ t : ℝ, SG23Spec.Spw.corrZ0 PlaneWave.gamN SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) (fun _ => ev 1) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi) t = zPW t) ∧
  (∀ s t : ℝ, SG23Spec.Spw.corrVar PlaneWave.gamN SG23Spec.vPW zPW s t = famCorrPW s t) ∧
  (∀ s t : ℝ, SG23Spec.Spw.corrEnergy PlaneWave.gamN SG23Spec.vPW zPW s t = -(3 * s ^ 2 / 8)) ∧
  (∀ s : ℝ, s ≠ 0 → |s| < 1 →
    SG23Spec.Spw.IsFutureTimelikeC1On (SG23Spec.Spw.corrSlice PlaneWave.gamN SG23Spec.vPW zPW s)
      0 (2 * Real.pi) ∧
    SG23Spec.Spw.corrVar PlaneWave.gamN SG23Spec.vPW zPW s 0 = PlaneWave.gamN 0 ∧
    SG23Spec.Spw.corrVar PlaneWave.gamN SG23Spec.vPW zPW s (2 * Real.pi) =
      PlaneWave.gamN (2 * Real.pi)) ∧
  NullCorrectionProps SG23Spec.Spw PlaneWave.gamN univ SG23Spec.vPW (fun _ => (0 : E4))
    (fun _ => (0 : E4)) (fun _ => ev 1) 0 (2 * Real.pi) (2 * Real.pi) (2 * Real.pi)

/-- **§7.1** a negative integrated index does not make the uncorrected null variation timelike;
the corrected energy of the same data is `−3s²/8`. -/
def NegativeUncorrectedPW : Prop :=
  SG23Spec.Spw.indexForm PlaneWave.gamN SG23Spec.vPW 0 (2 * Real.pi) = -(3 * Real.pi / 4) ∧
  (∀ s t : ℝ, SG23Spec.Spw.radialVar PlaneWave.gamN SG23Spec.vPW s t = famUncPW s t) ∧
  (∀ s t : ℝ, SG23Spec.Spw.energyDensity PlaneWave.gamN SG23Spec.vPW s t =
    s ^ 2 * (-3 + 5 * Real.cos t) / 8) ∧
  (∀ s : ℝ, s ≠ 0 →
    SG23Spec.Spw.energyDensity PlaneWave.gamN SG23Spec.vPW s 0 = s ^ 2 / 4 ∧
    0 < SG23Spec.Spw.energyDensity PlaneWave.gamN SG23Spec.vPW s 0 ∧
    ¬ SG23Spec.Spw.IsFutureTimelikeC1On (SG23Spec.Spw.radialSlice PlaneWave.gamN SG23Spec.vPW s)
      0 (2 * Real.pi)) ∧
  (∀ s t : ℝ, SG23Spec.Spw.corrEnergy PlaneWave.gamN SG23Spec.vPW zPW s t = -(3 * s ^ 2 / 8))

end PlaneWaveCtl

section TwoChartCtl

open TwoChart

/-- (Input) `V = (4 − t²) e₁` (physical) along the null curve `gammaN`. -/
noncomputable def vTN : ℝ → StrictC2.E4 :=
  physField gammaN (fun t => (4 - t ^ 2) • StrictC2.ev 1)

/-- (Input) `ψ(t) = (4 − t²) a'(t)`. -/
noncomputable def psiTN (t : ℝ) : ℝ := (4 - t ^ 2) * StrictC2.da t

/-- (Input) `Z = ψ nAux` along `gammaN`. -/
noncomputable def zTN (t : ℝ) : StrictC2.E4 := psiTN t • nAux t

/-- (Input) the expected coefficient `Q = (a f' + a' f)² + a a'' f² − ψ'`. -/
noncomputable def qTN (t : ℝ) : ℝ :=
  (StrictC2.a t * (-2 * t) + StrictC2.da t * (4 - t ^ 2)) ^ 2 +
    StrictC2.a t * StrictC2.dda t * (4 - t ^ 2) ^ 2 -
    (-2 * t * StrictC2.da t + (4 - t ^ 2) * StrictC2.dda t)

/-- **§6.3** strict-`C²` two-chart null control with only-`C¹` correction field: actual call of
the common-family and uniform-estimate bridges. -/
def ControlTwoChartPeano : Prop :=
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  gammaN 2 ∉ eMinus.source ∧ gammaN (-2) ∉ ePlus.source ∧
  S.IsSpacetimeGeodesic gammaN univ ∧
  (∀ t : ℝ, S.gA gammaN (vel gammaN) (vel gammaN) t = 0) ∧
  S.IsParallelAlong gammaN nAux univ ∧ (∀ t : ℝ, S.gA gammaN (vel gammaN) nAux t = -1) ∧
  C1Along gammaN vTN univ ∧ C1Along gammaN zTN univ ∧
  ¬ ContDiffAt ℝ 2 (rep (chartAt StrictC2.E4 (gammaN 0)) gammaN zTN) 0 ∧
  vTN (-2) = 0 ∧ vTN 2 = 0 ∧ zTN (-2) = 0 ∧ zTN 2 = 0 ∧
  (∀ t : ℝ, S.gA gammaN (S.covDA gammaN vTN) (vel gammaN) t = 0) ∧
  (∀ t ∈ Icc (-2 : ℝ) 2, S.corrDensity gammaN vTN zTN t = qTN t) ∧
  (∀ s : ℝ, S.corrVar gammaN vTN zTN s (-2) = gammaN (-2) ∧
    S.corrVar gammaN vTN zTN s 2 = gammaN 2) ∧
  (∃ η L R : ℝ, 0 < η ∧ L < -2 ∧ 2 < R ∧
    AuxFamilyProps S gammaN vTN zTN η L R ∧ AuxEnergyProps S gammaN vTN zTN η L R ∧
    CorrFamilyProps S gammaN vTN zTN η L R) ∧
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc (-2 : ℝ) 2,
    |S.corrEnergy gammaN vTN zTN s t - s ^ 2 * qTN t| ≤ ε * s ^ 2

end TwoChartCtl

section HalfCtl

open HalfSpace

/-- (Input) the flat null curve `γF(t) = t (e₀ + e₂)` in `HX`. -/
noncomputable def gammaF (t : ℝ) : HX :=
  mk (t • (StrictC2.ev 0 + StrictC2.ev 2)) (by rw [mem_U]; simp [StrictC2.ev])

/-- **§7.2** flat half-space null segment: no actual conjugacy and no three-piece actual `C¹`
future-timelike connection between its endpoints. -/
def NegativeFlatNullNoConnection : Prop :=
  SH.IsSpacetimeGeodesic gammaF univ ∧
  (∀ t : ℝ, SH.gA gammaF (vel gammaF) (vel gammaF) t = 0) ∧
  (∀ t : ℝ, vel (E := E4) gammaF t ≠ 0) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, SH.IsFutureVecC2 (gammaF t) (vel gammaF t)) ∧
  ¬ SH.IsConjugateAlong gammaF univ 0 1 ∧
  ¬ ∃ (m₁ m₂ : ℝ) (σ₀ σ₁ σ₂ : ℝ → HX), 0 ≤ m₁ ∧ m₁ ≤ m₂ ∧ m₂ ≤ 1 ∧
      SH.IsFutureTimelikeC1On σ₀ 0 m₁ ∧ SH.IsFutureTimelikeC1On σ₁ m₁ m₂ ∧
      SH.IsFutureTimelikeC1On σ₂ m₂ 1 ∧
      σ₀ 0 = gammaF 0 ∧ σ₀ m₁ = σ₁ m₁ ∧ σ₁ m₂ = σ₂ m₂ ∧ σ₂ 1 = gammaF 1

end HalfCtl

end SG25Spec

end SingularityLab.Geometry
