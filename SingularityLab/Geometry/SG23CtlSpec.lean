import SingularityLab.Geometry.SG23Spec
import SingularityLab.Geometry.C2TwoChartFlowDefs
import SingularityLab.Geometry.C2HalfDefs
import SingularityLab.Geometry.PlaneWaveControls
import SingularityLab.Geometry.C2SpacetimeBridgeDefs

/-!
# SG-23 C1 (control part): necessary positive and negative controls as transparent Props

Written and type-checked **before** any SG-23 main proof.  Input constructions (fields and the
plane-wave `C²` space-time) are plain definitions; every target is a `Prop`.

* §6.1 `ControlTwoChart`: the frozen strict-`C²` two-chart `TwoChart.S`, `γT = gamma`,
  `[-2,2]`, `V = physical (4 − t²) e₁` (`vTC`): orthogonal, endpoints `0`, unit future timelike
  `γT`; actual `q_V = (a f′ + a′ f)² + a a″ f²`, `I(V) = 5824/9`, the general radial/energy/
  proper-time blocks of the same family, `E''(0) = 5824/9`, `L''(0) = −5824/9`, strict finite-`s`
  endpoints.  `ControlTwoChartSharp`: `Vsharp = physical (4 − t²)·a′(t) e₁` (`a′ = 3t|t|`) is
  `C¹` along `γT`, its fixed-chart representative is not `C²` at `0`, endpoints `0`, and the
  general radial/energy blocks hold.
* §6.2 `ControlPlaneWave`: `S_pw = (PlaneWave.spacetime (fun _ => 2) contDiff_const).toC2`,
  `γ = gamT`, `[0, 2π]`, `V = sin(t/2) e_x`: actual `D_tV`, `R(V,T)T = V`,
  `q_V = (−3 + 5 cos t)/8`, `I(V) = −3π/4`, general blocks, `L''(0) = 3π/4`, and actually longer
  (`> 2π`) `C¹` future-timelike fixed-endpoint slices.
* §7.1 `NegativeEndpointDrift`: `G(s,t) = famT(s², t)`: actual geodesic slices, zero variation
  field, zero first `s`-derivatives of the endpoint phase readings, yet `G(s,±2) ≠ γT(±2)` for
  `s ≠ 0`.
* §7.2 `NegativeTangential`: flat half-space `SH`, `γH = t e₀`, `[0,1]`, `V = t(1−t) e₀`
  (not orthogonal): radial family `(t + s f(t)) e₀`, `I(V) = −1/3`, and for `|s| < 1` the slices
  are `C¹` future timelike with fixed endpoints and proper time identically `1` (`L'' = 0`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG23Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

section TwoChartCtl

open TwoChart

/-- (Input) `V = physical (4 − t²) e₁` along `γT`. -/
noncomputable def vTC : ℝ → E4 := physField gamma (fun t => (4 - t ^ 2) • StrictC2.ev 1)

/-- (Input) `Vsharp = physical (4 − t²)·a′(t) e₁` along `γT` (`a′ = StrictC2.da = 3t|t|`). -/
noncomputable def vSharp : ℝ → E4 :=
  physField gamma (fun t => ((4 - t ^ 2) * StrictC2.da t) • StrictC2.ev 1)

/-- (Input) the drifting family `G(s,t) = famT(s², t)`. -/
noncomputable def driftFam (s t : ℝ) : Carrier := famT (s ^ 2) t

/-- §6.1 strict-`C²` two-chart positive control with `I(V) = 5824/9`. -/
def ControlTwoChart : Prop :=
  S.IsSpacetimeGeodesic gamma univ ∧ C1Along gamma vTC univ ∧ vTC (-2) = 0 ∧ vTC 2 = 0 ∧
  gamma 2 ∉ eMinus.source ∧ gamma (-2) ∉ ePlus.source ∧
  (∀ e : OpenPartialHomeomorph Carrier E4, e ∈ atlas E4 Carrier → ∀ t : ℝ,
    gamma t ∈ e.source → rep e gamma vTC t = (4 - t ^ 2) • StrictC2.ev 1) ∧
  (∀ t : ℝ, S.gA gamma (vel gamma) (vel gamma) t = -1) ∧
  (∀ t : ℝ, S.IsFutureVecC2 (gamma t) (vel gamma t)) ∧
  (∀ t : ℝ, S.gA gamma vTC (vel gamma) t = 0) ∧
  (∀ t : ℝ, S.indexDensity gamma vTC t =
    (StrictC2.a t * (-2 * t) + StrictC2.da t * (4 - t ^ 2)) ^ 2 +
      StrictC2.a t * StrictC2.dda t * (4 - t ^ 2) ^ 2) ∧
  S.indexForm gamma vTC (-2) 2 = 5824 / 9 ∧
  ∃ η L R : ℝ, 0 < η ∧ L < -2 ∧ 2 < R ∧
    RadialFamilyProps S gamma vTC η L R ∧ RadialJacobiProps S gamma vTC η L R ∧
    EnergyProps S gamma vTC (-2) 2 η L R ∧ ProperTimeProps S gamma vTC (-2) 2 η ∧
    (∀ s : ℝ, S.radialVar gamma vTC s (-2) = gamma (-2) ∧ S.radialVar gamma vTC s 2 = gamma 2) ∧
    HasDerivAt (fun σ => ∫ t in (-2 : ℝ)..2, gPU S gamma vTC σ t) (5824 / 9) 0 ∧
    ∃ δ > (0 : ℝ), ∃ L₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice gamma vTC σ) (-2) 2)
        (L₁ s) s) ∧ L₁ 0 = 0 ∧ HasDerivAt L₁ (-(5824 / 9)) 0

/-- §6.1 `C¹`-only field control: `Vsharp` is `C¹` along `γT`, not `C²` in the fixed chart at
`0`, has zero endpoints, and instantiates the general radial/energy root. -/
def ControlTwoChartSharp : Prop :=
  C1Along gamma vSharp univ ∧
  ¬ ContDiffAt ℝ 2 (rep (chartAt E4 (gamma 0)) gamma vSharp) 0 ∧
  vSharp (-2) = 0 ∧ vSharp 2 = 0 ∧
  ∃ η L R : ℝ, 0 < η ∧ L < -2 ∧ 2 < R ∧
    RadialFamilyProps S gamma vSharp η L R ∧ RadialJacobiProps S gamma vSharp η L R ∧
    EnergyProps S gamma vSharp (-2) 2 η L R ∧
    (∀ s : ℝ, S.radialVar gamma vSharp s (-2) = gamma (-2) ∧
      S.radialVar gamma vSharp s 2 = gamma 2)

/-- §7.1 first-order endpoint kernel without finite-`s` endpoint fixing. -/
def NegativeEndpointDrift : Prop :=
  (∀ s : ℝ, S.IsSpacetimeGeodesic (driftFam s) univ) ∧
  (∀ t : ℝ, driftFam 0 t = gamma t) ∧
  (∀ t : ℝ, varField (E := E4) driftFam t = 0) ∧

  HasDerivAt (fun s => phaseRead eMinus driftFam s (-2)) 0 0 ∧
  HasDerivAt (fun s => phaseRead ePlus driftFam s 2) 0 0 ∧
  ∀ s : ℝ, s ≠ 0 → driftFam s (-2) ≠ gamma (-2) ∧ driftFam s 2 ≠ gamma 2

end TwoChartCtl

section PlaneWaveCtl

open Minkowski (E4 ev)

/-- (Input) the actual `C²` plane wave with `q ≡ 2` (same atlas/metric/time field). -/
noncomputable def Spw : LorentzSpacetimeC2 E4 E4 :=
  (PlaneWave.spacetime (fun _ => (2 : ℝ)) contDiff_const).toC2

/-- (Input) `V(t) = sin(t/2) e_x` along `gamT`. -/
noncomputable def vPW (t : ℝ) : E4 := Real.sin (t / 2) • ev 2

/-- §6.2 nonempty negative-index branch in an actual plane wave. -/
def ControlPlaneWave : Prop :=
  Spw.IsSpacetimeGeodesic PlaneWave.gamT univ ∧ C1Along PlaneWave.gamT vPW univ ∧
  vPW 0 = 0 ∧ vPW (2 * Real.pi) = 0 ∧
  (∀ t : ℝ, Spw.gA PlaneWave.gamT (vel PlaneWave.gamT) (vel PlaneWave.gamT) t = -1) ∧
  (∀ t : ℝ, Spw.IsFutureVecC2 (PlaneWave.gamT t) (vel PlaneWave.gamT t)) ∧
  (∀ t : ℝ, Spw.gA PlaneWave.gamT vPW (vel PlaneWave.gamT) t = 0) ∧
  (∀ t : ℝ, Spw.covDA PlaneWave.gamT vPW t = ((1 / 2) * Real.cos (t / 2)) • ev 2) ∧
  (∀ t : ℝ, Spw.riemA PlaneWave.gamT vPW (vel PlaneWave.gamT) (vel PlaneWave.gamT) t = vPW t) ∧
  (∀ t : ℝ, Spw.indexDensity PlaneWave.gamT vPW t = (-3 + 5 * Real.cos t) / 8) ∧
  Spw.indexForm PlaneWave.gamT vPW 0 (2 * Real.pi) = -(3 * Real.pi / 4) ∧
  ∃ η L R : ℝ, 0 < η ∧ L < 0 ∧ 2 * Real.pi < R ∧
    RadialFamilyProps Spw PlaneWave.gamT vPW η L R ∧
    RadialJacobiProps Spw PlaneWave.gamT vPW η L R ∧
    EnergyProps Spw PlaneWave.gamT vPW 0 (2 * Real.pi) η L R ∧
    ProperTimeProps Spw PlaneWave.gamT vPW 0 (2 * Real.pi) η ∧
    (∃ δ > (0 : ℝ), ∃ L₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt
        (fun σ => Spw.properTimeC2 (Spw.radialSlice PlaneWave.gamT vPW σ) 0 (2 * Real.pi))
        (L₁ s) s) ∧ L₁ 0 = 0 ∧ HasDerivAt L₁ (3 * Real.pi / 4) 0) ∧
    ∃ ε > (0 : ℝ), ∀ s : ℝ, s ≠ 0 → |s| < ε →
      Spw.IsFutureTimelikeC1On (Spw.radialSlice PlaneWave.gamT vPW s) 0 (2 * Real.pi) ∧
      Spw.radialVar PlaneWave.gamT vPW s 0 = PlaneWave.gamT 0 ∧
      Spw.radialVar PlaneWave.gamT vPW s (2 * Real.pi) = PlaneWave.gamT (2 * Real.pi) ∧
      2 * Real.pi < Spw.properTimeC2 (Spw.radialSlice PlaneWave.gamT vPW s) 0 (2 * Real.pi)

end PlaneWaveCtl

section HalfCtl

open HalfSpace

/-- (Input) the non-orthogonal tangential field `V = t(1−t) e₀` along `γH`. -/
noncomputable def vH (t : ℝ) : E4 := (t * (1 - t)) • StrictC2.ev 0

/-- §7.2 the orthogonality hypothesis cannot be dropped: `I(V) = −1/3` yet `L ≡ 1`. -/
def NegativeTangential : Prop :=
  SH.IsSpacetimeGeodesic gammaH univ ∧ C1Along gammaH vH univ ∧ vH 0 = 0 ∧ vH 1 = 0 ∧
  (∀ t : ℝ, SH.gA gammaH (vel gammaH) (vel gammaH) t = -1) ∧
  (∀ t : ℝ, SH.IsFutureVecC2 (gammaH t) (vel gammaH t)) ∧
  ¬ (∀ t ∈ Icc (0 : ℝ) 1, SH.gA gammaH vH (vel gammaH) t = 0) ∧
  SH.indexForm gammaH vH 0 1 = -(1 / 3) ∧
  (∀ s t : ℝ, s ∈ SH.radialDom gammaH vH t ∧
    chart (SH.radialVar gammaH vH s t) = (t + s * (t * (1 - t))) • StrictC2.ev 0) ∧
  (∀ s : ℝ, |s| < 1 →
    SH.IsFutureTimelikeC1On (SH.radialSlice gammaH vH s) 0 1 ∧
    SH.radialVar gammaH vH s 0 = gammaH 0 ∧ SH.radialVar gammaH vH s 1 = gammaH 1 ∧
    SH.properTimeC2 (SH.radialSlice gammaH vH s) 0 1 = 1) ∧
  ∃ L₁ : ℝ → ℝ,
    (∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun σ => SH.properTimeC2 (SH.radialSlice gammaH vH σ) 0 1)
      (L₁ s) s) ∧ L₁ 0 = 0 ∧ HasDerivAt L₁ 0 0

end HalfCtl

end SG23Spec

end SingularityLab.Geometry
