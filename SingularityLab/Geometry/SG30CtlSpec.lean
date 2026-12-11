import SingularityLab.Geometry.SG30Spec
import SingularityLab.Geometry.SG24CtlSpec
import SingularityLab.Geometry.SG25CtlSpec
import SingularityLab.Geometry.SG29CtlSpec

/-!
# SG-30 C1 (control part): the frozen models, consumed by the SG-30 roots

Written and type-checked **before** any SG-30 proof, together with `SG30Spec`.  Only the existing
models are used: the actual plane wave `SG23Spec.Spw` (`q ≡ 2`) with its unit timelike axis
`PlaneWave.gamT`, null axis `PlaneWave.gamN` and the doubled-speed axis `gamT2 t = gamT (2t)`; the flat
half-space `HalfSpace.SH`; the strict-`C²` two-chart space-time `TwoChart.S`.  No control assumes its
own conjugacy, longer curve, maximality or common geodesic; each is built inside the proof from the
frozen data and the SG-30 roots.

* `ControlPWTimelike30` / `ControlPWNull30`: the actual conjugate pair `(0, π)` on `[a, 2π]`,
  `a = 0` (zero first piece) and `a = −1` (actual first piece), inside the actual open
  `Cpw = {x | −2 < x 0 < 2π + 1}`: an actual finite piecewise future timelike competitor with the
  same endpoints in `Cpw` of strictly larger actual length, hence no `LengthMaxIn`.
* `ControlPWNonUnit30`: `gamT2` with actual norm `−4`, conjugacy `(0, π/2)` obtained through the new
  positive-multiple bridge, length `2π` on `[0, π]`, an actual longer competitor through the
  full-speed root, hence no `LengthMaxIn`.
* `ControlPWEndpoint30`: the endpoint conjugacy `(0, π)` on `[0, π]` (index `0`, the actual radial
  family has length `≤ π`) — a family boundary only, not a length-maximality statement over all
  competitors; the main roots require `t₁ < b` and are not applied to it.
* `ControlSHTLNoConj30` / `ControlSHNullNoConj30`: the actual length-maximal SH splices; the same-`Γ`
  root gives `k = 2`, `T = 3`, `Γ`'s `CCPiece`/`LengthMaxIn` and no strict interior conjugacy on
  `[0,3]`; the null common geodesic keeps length `0` and is not a `TLPiece`.
* `ControlTwoChartNoConj30`: the strict-`C²` two-chart splice, in `Rm` and in `Rp` separately.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec
open scoped Manifold

section PlaneWaveCtl30

open Minkowski (E4 ev)

/-- (Control input) the actual open set `Cpw = {x | −2 < x 0 < 2π + 1}`. -/
def Cpw : Set E4 := {x | -2 < x 0 ∧ x 0 < 2 * Real.pi + 1}

/-- (Control input) the doubled-speed time axis `t ↦ gamT (2t)`. -/
noncomputable def gamT2 (t : ℝ) : E4 := PlaneWave.gamT (2 * t)

/-- (Control block) on `[a, 2π]`: the curve stays in `Cpw`, an actual finite piecewise future
timelike competitor with the same endpoints, entirely in `Cpw`, is strictly longer, and the curve is
not length-maximal in `Cpw`. -/
def PWLongerBlock (γ : ℝ → E4) (a : ℝ) : Prop :=
  (∀ t ∈ Icc a (2 * Real.pi), γ t ∈ Cpw) ∧
  (∃ d : ℝ → E4, SG23Spec.Spw.IsPWFutureTimelikeC2 d a (2 * Real.pi) ∧
    d a = γ a ∧ d (2 * Real.pi) = γ (2 * Real.pi) ∧ (∀ t ∈ Icc a (2 * Real.pi), d t ∈ Cpw) ∧
    SG23Spec.Spw.properTimeC2 γ a (2 * Real.pi) < SG23Spec.Spw.properTimeC2 d a (2 * Real.pi)) ∧
  ¬ LengthMaxIn SG23Spec.Spw Cpw γ a (2 * Real.pi)

/-- §8.1 **plane-wave unit timelike axis**: actual conjugacy `(0, π)`, `a = 0` and `a = −1`. -/
def ControlPWTimelike30 : Prop :=
  IsOpen Cpw ∧ SG23Spec.Spw.IsConjugateAlong PlaneWave.gamT univ 0 Real.pi ∧
  SG23Spec.Spw.properTimeC2 PlaneWave.gamT 0 (2 * Real.pi) = 2 * Real.pi ∧
  SG23Spec.Spw.properTimeC2 PlaneWave.gamT (-1) (2 * Real.pi) = 2 * Real.pi + 1 ∧
  PWLongerBlock PlaneWave.gamT 0 ∧ PWLongerBlock PlaneWave.gamT (-1)

/-- §8.1 **plane-wave null axis**: actual conjugacy `(0, π)`, original length `0`, `a = 0` and
`a = −1`. -/
def ControlPWNull30 : Prop :=
  SG23Spec.Spw.IsConjugateAlong PlaneWave.gamN univ 0 Real.pi ∧
  SG23Spec.Spw.properTimeC2 PlaneWave.gamN 0 (2 * Real.pi) = 0 ∧
  SG23Spec.Spw.properTimeC2 PlaneWave.gamN (-1) (2 * Real.pi) = 0 ∧
  PWLongerBlock PlaneWave.gamN 0 ∧ PWLongerBlock PlaneWave.gamN (-1)

/-- §8.2 **non-unit timelike speed**: `gamT2` (norm `−4`), conjugacy `(0, π/2)` through the new
positive-multiple bridge, actual longer competitor on `[0, π]` through the full-speed root. -/
def ControlPWNonUnit30 : Prop :=
  SG23Spec.Spw.IsConjugateAlong gamT2 univ 0 (Real.pi / 2) ∧
  (∀ t : ℝ, SG23Spec.Spw.gA gamT2 (vel gamT2) (vel gamT2) t = -4) ∧
  SG23Spec.Spw.properTimeC2 gamT2 0 Real.pi = 2 * Real.pi ∧
  (∀ t ∈ Icc 0 Real.pi, gamT2 t ∈ Cpw) ∧
  (∃ d : ℝ → E4, SG23Spec.Spw.IsPWFutureTimelikeC2 d 0 Real.pi ∧
    d 0 = gamT2 0 ∧ d Real.pi = gamT2 Real.pi ∧ (∀ t ∈ Icc 0 Real.pi, d t ∈ Cpw) ∧
    2 * Real.pi < SG23Spec.Spw.properTimeC2 d 0 Real.pi) ∧
  ¬ LengthMaxIn SG23Spec.Spw Cpw gamT2 0 Real.pi

/-- §8.5 **endpoint boundary**: the frozen SG-24 endpoint conjugacy `(0, π)` on `[0, π]` (index `0`,
the actual radial family has length `≤ π`) and the actual length `π`; only a family statement. -/
def ControlPWEndpoint30 : Prop :=
  SG24Spec.NegativeEndConjugate ∧
  SG23Spec.Spw.properTimeC2 PlaneWave.gamT 0 Real.pi = Real.pi

end PlaneWaveCtl30

section HalfCtl30

open HalfSpace

/-- §8.3 **SH timelike splice**: length-maximal in `R`; the same-`Γ` root gives `k = 2`, `[0,3] ⊆ J`,
`Γ`'s `CCPiece`/`LengthMaxIn` on `[0,3]`, length `3λ` and no strict interior conjugacy. -/
def ControlSHTLNoConj30 : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      LengthMaxIn SH R (tlChain lam) 0 2 ∧
      ∃ (k : ℝ) (Γ : ℝ → HX) (J : Set ℝ),
        k = 2 ∧ SH.IsMaximalSpacetimeGeodesic Γ J ∧ Icc 0 3 ⊆ J ∧ SH.CCPiece Γ 0 3 ∧
        LengthMaxIn SH R Γ 0 3 ∧ SH.properTimeC2 Γ 0 3 = 3 * lam ∧
        ∀ r s : ℝ, 0 ≤ r → r < s → s < 3 → ¬ SH.IsConjugateAlong Γ J r s

/-- §8.3 **SH null splice**: the same with length `0`; the common geodesic is null at the join and
not a `TLPiece` (maximality does not upgrade a null segment to timelike). -/
def ControlSHNullNoConj30 : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      LengthMaxIn SH R (nlChain Φ lam) 0 2 ∧ SH.properTimeC2 (nlChain Φ lam) 0 2 = 0 ∧
      ∃ (k : ℝ) (Γ : ℝ → HX) (J : Set ℝ),
        k = 2 ∧ SH.IsMaximalSpacetimeGeodesic Γ J ∧ Icc 0 3 ⊆ J ∧ SH.CCPiece Γ 0 3 ∧
        LengthMaxIn SH R Γ 0 3 ∧ SH.properTimeC2 Γ 0 3 = 0 ∧
        SH.gA Γ (vel Γ) (vel Γ) 1 = 0 ∧ ¬ SH.TLPiece Γ 0 3 ∧
        ∀ r s : ℝ, 0 ≤ r → r < s → s < 3 → ¬ SH.IsConjugateAlong Γ J r s

end HalfCtl30

section TwoChartCtl30

/-- §8.4 **strict-`C²` two-chart splice in `Rm` and in `Rp`**: each chart's actual maximality,
the same-`Γ` root called once per chart, `k = 2`, `[0,3] ⊆ J`, `CCPiece`/`LengthMaxIn` in that
chart's ball, length `3λ`, no strict interior conjugacy; the metric is not `C³` at `0`. -/
def ControlTwoChartNoConj30 : Prop :=
  ¬ ContDiffAt ℝ 3 (TwoChart.S.metric TwoChart.eMinus TwoChart.eMinus_mem).g 0 ∧
  ∃ (ρm κm rom rim : ℝ) (Φm : StrictC2.E4 → StrictC2.E4 → StrictC2.E4)
    (ρp κp rop rip : ℝ) (Φp : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt TwoChart.S TwoChart.eMinus TwoChart.eMinus_mem
      (TwoChart.H.symm 0) ρm κm rom rim Φm ∧
    LocalComparisonAt TwoChart.S TwoChart.ePlus TwoChart.ePlus_mem
      (TwoChart.H.symm 0) ρp κp rop rip Φp ∧
    0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let Rm : Set TwoChart.Carrier :=
        chartBallSet TwoChart.eMinus (TwoChart.eMinus (TwoChart.H.symm 0)) rom
      let Rp : Set TwoChart.Carrier :=
        chartBallSet TwoChart.ePlus (TwoChart.ePlus (TwoChart.H.symm 0)) rop
      LengthMaxIn TwoChart.S Rm (tcChain lam) 0 2 ∧ LengthMaxIn TwoChart.S Rp (tcChain lam) 0 2 ∧
      (∃ (k : ℝ) (Γ : ℝ → TwoChart.Carrier) (J : Set ℝ),
        k = 2 ∧ TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧ Icc 0 3 ⊆ J ∧
        TwoChart.S.CCPiece Γ 0 3 ∧ LengthMaxIn TwoChart.S Rm Γ 0 3 ∧
        TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam ∧
        ∀ r s : ℝ, 0 ≤ r → r < s → s < 3 → ¬ TwoChart.S.IsConjugateAlong Γ J r s) ∧
      (∃ (k : ℝ) (Γ : ℝ → TwoChart.Carrier) (J : Set ℝ),
        k = 2 ∧ TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧ Icc 0 3 ⊆ J ∧
        TwoChart.S.CCPiece Γ 0 3 ∧ LengthMaxIn TwoChart.S Rp Γ 0 3 ∧
        TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam ∧
        ∀ r s : ℝ, 0 ≤ r → r < s → s < 3 → ¬ TwoChart.S.IsConjugateAlong Γ J r s)

end TwoChartCtl30

end SG30Spec

end SingularityLab.Geometry
