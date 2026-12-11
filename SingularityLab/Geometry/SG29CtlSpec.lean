import SingularityLab.Geometry.SG29MainRoot
import SingularityLab.Geometry.SG28CtlSpec

/-!
# SG-29 §7 (C1-control): the frozen controls as transparent named propositions

Written **before** any SG-29 control proof.  The models are the frozen ones: the actual flat
half-space `HalfSpace.SH` (single chart `chart`, `p = chart.symm 0`, time axis `gammaH`,
`gammaH t = chart.symm (t • e₀)`) and the actual strict-`C²` two-chart space-time
`TwoChart.S` (`eMinus`, `ePlus`).  Every control takes the data `ρ, κ, ro, ri, Φ` of the same
frozen block `LocalComparisonAt` and invokes the §4–§6 roots of this round; no control replaces the
general roots, and no control assumes its own maximality or its own non-differentiability.

* `ControlSHTLSplice` (§7.1): same time axis, `γ₀(t) = γ(λ t)`, `γ₁(t) = γ(λ + 2λ(t−1))`, on
  `[0,1]`/`[1,2]` (`a = 0`, `m = 1`, `b = 2`), join velocities `λe₀` and `2λe₀`.  `LengthMaxIn`
  on `C = R` is proved internally from the frozen radial upper bound, §5 then gives `k = 2` and §6
  one common actual maximal geodesic; the *original* splice is **not** `C¹` at the join in the
  preferred chart (the two one-sided derivatives are `λe₀` and `2λe₀`).
* `ControlSHNullSplice` (§7.1 null): the same with `e₀ ↦ e₀ + e₂`: the spliced length is `0 = ρ`,
  maximal in `C = R`, `k = 2`, the common geodesic has actual norm `0` and is not a `TLPiece`.
* `ControlSHNullCornerSurgery` (§7.1 true null corner): `x → λ(e₀+e₂) → 2λe₀` is fed to the §4
  surgery, which returns a competitor on the **same** `[0,2]`, with the same two outer endpoints,
  all in the same `C = R`, and strictly larger actual length: `LengthMaxIn` for the chain is
  refuted.
* `ControlSHNonlinearParam` (§7.2): the time axis with the nonlinear parameter `τ(t) = t + t²` on
  `[0,δ]`, `m = δ/2`, is length-maximal in `R` (proved internally), the two `C¹` pieces at `m`
  have proportional velocities with `k = 1` (consumed from §5), and on an interior nondegenerate
  point the actual second time derivative `2` refutes any actual affine geodesic open domain
  containing `[0,δ]`.  It is not fed to §6 (its pieces are not affine geodesics).
* `ControlTwoChartStrict` (§7.3): the same physical `Carrier` two-piece curve in `eMinus` and
  `ePlus`; the actual preferred join velocities are read through the actual transition derivative
  (`λe₀ + 2λ²e₁` and `2λe₀ + 4λ²e₁`, not the raw `λe₀`/`2λe₀`), `k = 2` and the common geodesic
  with actual length `3λ` are consumed from the new root.

None of these claims geodesic convexity, global maximality or any statement outside the SG-29
roots.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec SG29Spec
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

section HalfCtl29

open HalfSpace

/-- (Control input) §7.1 the two affine time-axis pieces `t ↦ γ(λ t)` and `t ↦ γ(λ + 2λ(t−1))`. -/
noncomputable def tlA (lam : ℝ) : ℝ → HX := fun t => gammaH (lam * t)

/-- (Control input) §7.1 the shifted second piece on `[1,2]`. -/
noncomputable def tlB (lam : ℝ) : ℝ → HX := fun t => gammaH (lam + 2 * lam * (t - 1))

/-- (Control input) §7.1 the spliced same-direction time axis on `[0,2]`. -/
noncomputable def tlChain (lam : ℝ) : ℝ → HX := splice (tlA lam) (tlB lam) 1

/-- (Control input) §7.1 the same-direction **null** axis `t ↦ γ(t (e₀+e₂))`. -/
noncomputable def nlAxis (t : ℝ) : HX := chart.symm (t • (StrictC2.ev 0 + StrictC2.ev 2))

/-- (Control input) §7.1 the two null pieces, as the actual frozen radials of the same block:
`x → z` on `[0,1]` and the shift of `z → y` on `[1,2]`, `z = λ(e₀+e₂)`, `y = 3λ(e₀+e₂)`. -/
noncomputable def nlA (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  SH.radialC chart Φ (chart.symm 0) (nlAxis lam)

/-- (Control input) §7.1 the shifted second null piece `z → y` on `[1,2]`. -/
noncomputable def nlB (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  shift (SH.radialC chart Φ (nlAxis lam) (nlAxis (3 * lam)))

/-- (Control input) §7.1 the spliced null chain on `[0,2]`. -/
noncomputable def nlChain (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  splice (nlA Φ lam) (nlB Φ lam) 1

/-- (Control input) §7.2 the nonlinear time-axis parameter `τ(t) = t + t²`. -/
noncomputable def nlParam (t : ℝ) : ℝ := t + t ^ 2

/-- (Control input) §7.2 the nonlinearly parametrised time axis. -/
noncomputable def npt (t : ℝ) : HX := chart.symm (nlParam t • StrictC2.ev 0)

/-- §7.1 **same-direction time-axis control**: `a = 0`, `m = 1`, `b = 2`, join velocities `λe₀`
and `2λe₀`; the splice is length-maximal in `C = R` (from the frozen radial upper bound), §5 gives
`k = 2`, §6 one common actual maximal geodesic, and the original splice is not `C¹` at the join in
the preferred chart. -/
def ControlSHTLSplice : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      SH.CCPiece (tlA lam) 0 1 ∧ SH.CCPiece (tlB lam) 1 2 ∧ tlA lam 1 = tlB lam 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tlA lam t ∈ R) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tlB lam t ∈ R) ∧
      vel (E := StrictC2.E4) (tlA lam) 1 = lam • StrictC2.ev 0 ∧
      vel (E := StrictC2.E4) (tlB lam) 1 = (2 * lam) • StrictC2.ev 0 ∧
      SH.properTimeC2 (tlChain lam) 0 2 = 3 * lam ∧
      LengthMaxIn SH R (tlChain lam) 0 2 ∧
      (∃ k : ℝ, 0 < k ∧ vel (E := StrictC2.E4) (tlB lam) 1 = k • vel (E := StrictC2.E4) (tlA lam) 1) ∧
      ∃ (Γ : ℝ → HX) (J : Set ℝ), SH.IsMaximalSpacetimeGeodesic Γ J ∧ 1 ∈ J ∧
        Γ 0 = tlA lam 0 ∧
        HasDerivWithinAt (fun t => chart (tlChain lam t)) (lam • StrictC2.ev 0) (Iic 1) 1 ∧
        HasDerivWithinAt (fun t => chart (tlChain lam t)) ((2 * lam) • StrictC2.ev 0) (Ici 1) 1 ∧
        ¬ DifferentiableAt ℝ (fun t => chart (tlChain lam t)) 1

/-- §7.1 **null same-direction control**: the same with `e₀ ↦ e₀+e₂`; the spliced length is `0`,
maximal in `C = R`, `k = 2`, and the common geodesic has actual norm `0` and is not a `TLPiece`. -/
def ControlSHNullSplice : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      SH.properTimeC2 (nlChain Φ lam) 0 2 = 0 ∧
      LengthMaxIn SH R (nlChain Φ lam) 0 2 ∧
      (∃ k : ℝ, 0 < k ∧
        vel (E := StrictC2.E4) (nlB Φ lam) 1 = k • vel (E := StrictC2.E4) (nlA Φ lam) 1) ∧
      ∃ (Γ : ℝ → HX) (J : Set ℝ), SH.IsMaximalSpacetimeGeodesic Γ J ∧
        SH.gA Γ (vel Γ) (vel Γ) 1 = 0 ∧ ¬ SH.TLPiece Γ 0 2

/-- §7.1 **true null corner (`x → λ(e₀+e₂) → 2λe₀`) refutes maximality through the §4 surgery**:
the surgery returns a competitor on the same `[0,2]`, the same two outer endpoints, all in the same
`C = R`, with strictly larger actual length, so `LengthMaxIn` for the null chain fails. -/
def ControlSHNullCornerSurgery : Prop :=
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
      SH.CCPiece (SG28Spec.nullA Φ lam) 0 1 ∧ SH.CCPiece (SG28Spec.nullB Φ lam) 1 2 ∧
      nullA Φ lam 1 = nullB Φ lam 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, nullA Φ lam t ∈ R) ∧ (∀ t ∈ Icc (1 : ℝ) 2, nullB Φ lam t ∈ R) ∧
      ¬ LengthMaxIn SH R (SG28Spec.nullChain Φ lam) 0 2

/-- §7.2 **nonlinear time-axis parameter**: `τ(t) = t + t²` on `[0,δ]`, `m = δ/2`; the curve is
length-maximal in `R` (from the frozen radial upper bound), the two `C¹` pieces at `m` have
proportional velocities with `k = 1` (consumed from §5), and on an interior point the actual second
time derivative `2` refutes any actual affine geodesic open domain containing `[0,δ]`. -/
def ControlSHNonlinearParam : Prop :=
  ∃ (δ : ℝ) (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4),
    0 < δ ∧ δ < 1 / 4 ∧ nlParam δ < ri ∧ LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧
    let R : Set HX := chartBallSet chart (chart (chart.symm 0)) ro
    (∀ t ∈ Icc (0 : ℝ) δ, npt t ∈ R) ∧
    LengthMaxIn SH R npt 0 δ ∧
    (∃ k : ℝ, 0 < k ∧ vel (E := StrictC2.E4) (fun t => npt (t + δ / 2)) 0
      = k • vel (E := StrictC2.E4) (fun t => npt (δ / 2 + t)) 0 ∧ k = 1) ∧
    ¬ ∃ (Γ : ℝ → HX) (J : Set ℝ), SH.IsSpacetimeGeodesic Γ J ∧ Icc 0 δ ⊆ J ∧
      EqOn npt Γ (Icc 0 δ)

/-- (Control input) §7.3 the two actual affine pieces of the old actual carrier geodesic:
`t ↦ γ(λ t)` on `[0,1]` and `t ↦ γ(λ + 2λ(t−1))` on `[1,2]`, and their splice. -/
noncomputable def tcA (lam : ℝ) : ℝ → TwoChart.Carrier := fun t => TwoChart.gamma (lam * t)

noncomputable def tcB (lam : ℝ) : ℝ → TwoChart.Carrier :=
  fun t => TwoChart.gamma (lam + 2 * lam * (t - 1))

noncomputable def tcChain (lam : ℝ) : ℝ → TwoChart.Carrier := splice (tcA lam) (tcB lam) 1

/-- §7.3 **strict-`C²` two-chart control**: on the actual `Carrier` space-time `TwoChart.S` the two
actual affine pieces of the old actual geodesic `γ(s) = H⁻¹(s e₀)` are fed to the same frozen SG-27
data, once in `eMinus`, once in `ePlus`.  The join is at positive `H`-time `λ`, so the **preferred**
chart at the join is `ePlus`, and the **actual** preferred join velocities are `λe₀ + 2λ²e₁` and
`2λe₀ + 4λ²e₁` — not the naive `λe₀`, `2λe₀`.  Both `ρ`'s read back `3λ`, the actual spliced length
is `3λ`, the frozen radial upper bound gives `LengthMaxIn` in `C = R` in **each** chart, §5 gives
`k = 2` and §6 one common actual maximal geodesic of actual length `3λ`.  The model metric is kept
non-`C³` at `0`; no smoothness is substituted for it. -/
def ControlTwoChartStrict29 : Prop :=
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
      TwoChart.S.logRho TwoChart.eMinus TwoChart.eMinus_mem Φm
        (TwoChart.H.symm 0) (TwoChart.gamma (3 * lam)) = 3 * lam ∧
      TwoChart.S.logRho TwoChart.ePlus TwoChart.ePlus_mem Φp
        (TwoChart.H.symm 0) (TwoChart.gamma (3 * lam)) = 3 * lam ∧
      TwoChart.S.properTimeC2 (tcChain lam) 0 2 = 3 * lam ∧
      chartAt E4 (tcA lam 1) = TwoChart.ePlus ∧
      vel (E := StrictC2.E4) (tcA lam) 1
        = lam • StrictC2.ev 0 + (2 * lam ^ 2) • StrictC2.ev 1 ∧
      vel (E := StrictC2.E4) (tcB lam) 1
        = (2 * lam) • StrictC2.ev 0 + (4 * lam ^ 2) • StrictC2.ev 1 ∧
      vel (E := StrictC2.E4) (tcA lam) 1 ≠ lam • StrictC2.ev 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tcA lam t ∈ Rm) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tcB lam t ∈ Rm) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, tcA lam t ∈ Rp) ∧ (∀ t ∈ Icc (1 : ℝ) 2, tcB lam t ∈ Rp) ∧
      LengthMaxIn TwoChart.S Rm (tcChain lam) 0 2 ∧
      LengthMaxIn TwoChart.S Rp (tcChain lam) 0 2 ∧
      (∃ k : ℝ, 0 < k ∧
        vel (E := StrictC2.E4) (tcB lam) 1 = k • vel (E := StrictC2.E4) (tcA lam) 1) ∧
      ∃ (Γ : ℝ → TwoChart.Carrier) (J : Set ℝ),
        TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧ 1 ∈ J ∧ Γ 0 = tcA lam 0 ∧
        TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam

end HalfCtl29

end SG29Spec

end SingularityLab.Geometry
