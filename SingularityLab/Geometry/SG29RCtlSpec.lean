import SingularityLab.Geometry.SG29RSpec
import SingularityLab.Geometry.SG29CtlSpec

/-!
# SG-29R C1b: the strong control targets (registered before their proofs)

Each control reuses the frozen SG-29 model data (`LocalComparisonAt`, the actual curves) and routes it
through the **new** strong roots: the nonlinear SH split through `MaxForcesProportionalProps` reading
the returned `k` back as `1`, the SH timelike/null controls through `RigidityStrongProps` reading the
same witness's `k` back as `2` with `T = 3` and the common geodesic's actual length `3λ`/`0`, and the
strict-`C²` two-chart control in **each** chart with its own root call.

No control assumes its own maximality, its own common geodesic or an unrelated proportionality
certificate; every `k` is the one the named root returns.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29RSpec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec
open scoped Manifold

section HalfCtlR

open _root_.SingularityLab.Geometry.HalfSpace
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2

/-- §2.1 **nonlinear SH: the actual split consumed by §5, `k = 1` read back**.  The same `npt`,
`δ`, `Φ` and `R` as the frozen control; the closed pieces `[0, δ/2]`, `[δ/2, δ]`, the actual splice
(which is `npt` pointwise), the frozen `LengthMaxIn`, and the **returned** `k` with the same join
velocities, read back as `k = 1`. -/
def ControlSHNonlinStrong : Prop :=
  ∃ (δ : ℝ) (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4),
    0 < δ ∧ δ < 1 / 4 ∧ nlParam δ < ri ∧
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧
    let m : ℝ := δ / 2
    let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
    SH.CCPiece npt 0 m ∧ SH.CCPiece npt m δ ∧ npt m = npt m ∧
    LengthMaxIn SH R npt 0 δ ∧
    LengthMaxIn SH R (splice npt npt m) 0 δ ∧
    (∃ k : ℝ, 0 < k ∧
      vel (E := StrictC2.E4) (fun t => npt (m + t)) 0
        = k • vel (E := StrictC2.E4) (fun t => npt (t + m)) 0 ∧ k = 1) ∧
    ¬ ∃ (Γ : ℝ → HX) (J : Set ℝ), SH.IsSpacetimeGeodesic Γ J ∧ Icc 0 δ ⊆ J ∧
      EqOn npt Γ (Icc 0 δ)

/-- §2.2 **SH timelike: the strong root's `k` read back as `2`, `T = 3`, common length `3λ`**. -/
def ControlSHTLStrong : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      SH.CCPiece (tlA lam) 0 1 ∧ SH.CCPiece (tlB lam) 1 2 ∧ tlA lam 1 = tlB lam 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tlA lam t ∈ R) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tlB lam t ∈ R) ∧
      vel (E := StrictC2.E4) (tlA lam) 1 = lam • StrictC2.ev 0 ∧
      vel (E := StrictC2.E4) (tlB lam) 1 = (2 * lam) • StrictC2.ev 0 ∧
      LengthMaxIn SH R (tlChain lam) 0 2 ∧
      SH.properTimeC2 (tlChain lam) 0 2 = 3 * lam ∧
      ∃ (k : ℝ) (Γ : ℝ → HX) (J : Set ℝ),
        0 < k ∧ k = 2 ∧ SH.IsMaximalSpacetimeGeodesic Γ J ∧ 1 ∈ J ∧ Γ 1 = tlA lam 1 ∧
        vel (E := StrictC2.E4) (tlB lam) 1
          = k • vel (E := StrictC2.E4) (tlA lam) 1 ∧
        SH.CCPiece Γ 0 (1 + k * (2 - 1)) ∧
        LengthMaxIn SH R Γ 0 (1 + k * (2 - 1)) ∧
        SH.properTimeC2 Γ 0 3 = 3 * lam

/-- §2.2 **SH null: the same root, `k = 2`, `T = 3`, actual length `0`, still not a `TLPiece`**. -/
def ControlSHNullStrong : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      SH.CCPiece (nlA Φ lam) 0 1 ∧ SH.CCPiece (nlB Φ lam) 1 2 ∧ nlA Φ lam 1 = nlB Φ lam 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, nlA Φ lam t ∈ R) ∧ (∀ t ∈ Icc (1 : ℝ) 2, nlB Φ lam t ∈ R) ∧
      vel (E := StrictC2.E4) (nlA Φ lam) 1
        = lam • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      vel (E := StrictC2.E4) (nlB Φ lam) 1
        = (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      LengthMaxIn SH R (nlChain Φ lam) 0 2 ∧
      SH.properTimeC2 (nlChain Φ lam) 0 2 = 0 ∧
      ∃ (k : ℝ) (Γ : ℝ → HX) (J : Set ℝ),
        0 < k ∧ k = 2 ∧ SH.IsMaximalSpacetimeGeodesic Γ J ∧
        vel (E := StrictC2.E4) (nlB Φ lam) 1
          = k • vel (E := StrictC2.E4) (nlA Φ lam) 1 ∧
        SH.CCPiece Γ 0 (1 + k * (2 - 1)) ∧
        LengthMaxIn SH R Γ 0 (1 + k * (2 - 1)) ∧
        SH.properTimeC2 Γ 0 3 = 0 ∧
        SH.gA Γ (vel Γ) (vel Γ) 1 = 0 ∧ ¬ SH.TLPiece Γ 0 3

end HalfCtlR

section TwoCtlR

open _root_.SingularityLab.Geometry.StrictC2

/-- §2.3 **strict-`C²` two-chart: `Rm` and `Rp` each consume the strong root**, each reading `k = 2`,
`T = 3` and the common geodesic's actual length `3λ`, with the frozen preferred velocities. -/
def ControlTwoChartStrong : Prop :=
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
      TwoChart.S.CCPiece (tcA lam) 0 1 ∧ TwoChart.S.CCPiece (tcB lam) 1 2 ∧
      tcA lam 1 = tcB lam 1 ∧
      vel (E := StrictC2.E4) (tcA lam) 1
        = lam • StrictC2.ev 0 + (2 * lam ^ 2) • StrictC2.ev 1 ∧
      vel (E := StrictC2.E4) (tcB lam) 1
        = (2 * lam) • StrictC2.ev 0 + (4 * lam ^ 2) • StrictC2.ev 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tcA lam t ∈ Rm) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tcB lam t ∈ Rm) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tcA lam t ∈ Rp) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tcB lam t ∈ Rp) ∧
      LengthMaxIn TwoChart.S Rm (tcChain lam) 0 2 ∧
      LengthMaxIn TwoChart.S Rp (tcChain lam) 0 2 ∧
      (∃ (k : ℝ) (Γ : ℝ → TwoChart.Carrier) (J : Set ℝ),
        0 < k ∧ k = 2 ∧ TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧
        vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1 ∧
        TwoChart.S.CCPiece Γ 0 (1 + k * (2 - 1)) ∧
        LengthMaxIn TwoChart.S Rm Γ 0 (1 + k * (2 - 1)) ∧
        TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam) ∧
      (∃ (k : ℝ) (Γ : ℝ → TwoChart.Carrier) (J : Set ℝ),
        0 < k ∧ k = 2 ∧ TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧
        vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1 ∧
        TwoChart.S.CCPiece Γ 0 (1 + k * (2 - 1)) ∧
        LengthMaxIn TwoChart.S Rp Γ 0 (1 + k * (2 - 1)) ∧
        TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam)

end TwoCtlR

end SG29RSpec

end SingularityLab.Geometry
