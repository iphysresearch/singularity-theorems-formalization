import SingularityLab.Geometry.SG28Root
import SingularityLab.Geometry.SG27CtlSpec

/-!
# SG-28 C2 (control part): the §7 necessary positive and negative controls as transparent props

Written and type-checked **before** any SG-28 control proof.  The models are the frozen ones: the
actual flat half-space `HalfSpace.SH` (single chart `chart`, `p = chart.symm 0`) and the actual
strict-`C²` two-chart space-time `TwoChart.S` (`eMinus`, `ePlus`, `p = H.symm 0`).  Every control
takes the data `ρ, κ, ro, ri, Φ` returned by the same frozen main block `LocalComparisonAt` and
invokes the SG-28 roots of `SG28Root` on that data; no control replaces the general root.

* `ControlSHNullCorner` (§7.1 positive, null): `x = chart⁻¹0`, `z = chart⁻¹(λ(e₀+e₂))`,
  `y = chart⁻¹(2λ e₀)`.  The two actual radials `x → z`, `z → y` are nonzero future null, their
  actual join velocities are `λ(e₀+e₂)` and `λ(e₀−e₂)` (not positive multiples), the spliced
  chain has actual length `0 + 0 = 0 < 2λ = rho_x(y)`, `RelT(x,y)` holds, and the actual radial
  `x → y` is a future timelike piece of length `2λ`.  The same two null pieces are also fed to the
  §6a root `CornerShrinkProps` on the window `0 < 1/2 < 1 < 3/2 < 2`, so the shortening root is
  actually consumed, not only defined.
* `ControlSHTimelikeCorner` (§7.1 positive, timelike): the frozen SG-27 pieces
  `σ₀(t) = t(e₀+e₂/2)`, `σ₁(t) = te₀ + ((λ−t)/2)e₂` are fed to the §4 root `CornerStrictProps`;
  the actual splice length `√3·λ/2` and the actual radial length `λ` are read off the root, with
  the old numerical values as a check only.
* `ControlSHProportionalEquality` (§7.2 negative): `x = 0`, `z = λe₀`, `y = 3λe₀` gives join
  velocities `λe₀`, `2λe₀` that are *positively proportional*, and the spliced length
  `λ + 2λ = 3λ = rho_x(y)`: equality is attained, so "unequal velocities" would be a wrong strict
  condition.  The same-direction null version `e₀ ↦ e₀+e₂` gives spliced length `0 = rho_x(y)`
  with `Rel0` and without `RelT`.
* `ControlTwoChartStrict` (§7.3): the same physical `Carrier` two-piece curve of SG-27 is fed to
  the §4 root in both charts `eMinus` and `ePlus`, with the join velocities compared through the
  actual chart transition.

None of these controls claims geodesic convexity, global maximality or any statement outside the
SG-28 roots.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG28Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec

section HalfCtl

open HalfSpace

/-- (Control input) the first null piece `x → z` and the shifted second null piece `z → y`. -/
noncomputable def nullA (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  SH.radialC chart Φ (chart.symm 0) (qNH lam)

/-- (Control input) the shifted second null piece `z → y` on `[1,2]`. -/
noncomputable def nullB (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  shift (SH.radialC chart Φ (qNH lam) (qTH (2 * lam)))

/-- (Control input) the spliced null chain on `[0,2]`. -/
noncomputable def nullChain (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (lam : ℝ) : ℝ → HX :=
  splice (nullA Φ lam) (nullB Φ lam) 1

/-- §7.1 **SH null corner positive control**: two nonzero future null radials with the same join
point and non-proportional same-point velocities give a spliced chain of actual length `0` strictly
shorter than the actual radial `rho_x(y) = 2λ`, `RelT(x,y)` holds, the radial `x → y` is an actual
future timelike piece of length `2λ`, and the §6a shortening root is actually invoked on the two
null pieces. -/
def ControlSHNullCorner : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let x : HX := chart.symm 0
      let z : HX := qNH lam
      let y : HX := qTH (2 * lam)
      x ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      z ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      y ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      x ≠ z ∧ z ≠ y ∧
      logVec chart Φ x z = lam • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      logVec chart Φ z y = lam • (StrictC2.ev 0 - StrictC2.ev 2) ∧
      logVec chart Φ x z ≠ 0 ∧ logVec chart Φ z y ≠ 0 ∧
      SH.logRel0 chart chart_mem Φ x z ∧ SH.logRel0 chart chart_mem Φ z y ∧
      SH.logQ chart chart_mem Φ x z = 0 ∧ SH.logQ chart chart_mem Φ z y = 0 ∧
      SH.logQ chart chart_mem Φ x y = -(2 * lam) ^ 2 ∧
      SH.logRho chart chart_mem Φ x z = 0 ∧ SH.logRho chart chart_mem Φ z y = 0 ∧
      SH.logRho chart chart_mem Φ x y = 2 * lam ∧
      SH.CCPiece (SH.radialC chart Φ x z) 0 1 ∧ SH.CCPiece (SH.radialC chart Φ z y) 0 1 ∧
      vel (E := StrictC2.E4) (nullB Φ lam) 1 = lam • (StrictC2.ev 0 - StrictC2.ev 2) ∧
      vel (E := StrictC2.E4) (nullA Φ lam) 1 = lam • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      (∀ c : ℝ, 0 < c →
        vel (E := StrictC2.E4) (nullB Φ lam) 1 ≠ c • vel (E := StrictC2.E4) (nullA Φ lam) 1) ∧
      nullA Φ lam 0 = x ∧ nullA Φ lam 1 = z ∧ nullB Φ lam 1 = z ∧ nullB Φ lam 2 = y ∧
      SH.IsPWFutureCausalC2 (nullChain Φ lam) 0 2 ∧
      SH.properTimeC2 (nullChain Φ lam) 0 2 = 0 ∧
      SH.properTimeC2 (nullChain Φ lam) 0 2 < SH.logRho chart chart_mem Φ x y ∧
      SH.logRelT chart chart_mem Φ x y ∧
      SH.TLPiece (SH.radialC chart Φ x y) 0 1 ∧
      SH.properTimeC2 (SH.radialC chart Φ x y) 0 1 = 2 * lam ∧
      (∃ (e : OpenPartialHomeomorph HX StrictC2.E4) (he : e ∈ atlas StrictC2.E4 HX) (p : HX)
        (ρ' κ' ro' ri' : ℝ) (Φ' : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (a' b' : ℝ),
        p ∈ e.source ∧ LocalComparisonAt SH e he p ρ' κ' ro' ri' Φ' ∧
        (1 : ℝ) / 2 < a' ∧ a' < 1 ∧ 1 < b' ∧ b' < 3 / 2 ∧
        SH.CCPiece (nullA Φ lam) a' 1 ∧ SH.CCPiece (nullB Φ lam) 1 b' ∧
        SH.properTimeC2 (nullChain Φ lam) a' b'
          = SH.properTimeC2 (nullA Φ lam) a' 1 + SH.properTimeC2 (nullB Φ lam) 1 b' ∧
        SH.properTimeC2 (nullChain Φ lam) a' b'
          < SH.logRho e he Φ' (nullA Φ lam a') (nullB Φ lam b') ∧
        SH.logRelT e he Φ' (nullA Φ lam a') (nullB Φ lam b'))

/-- §7.1 **SH timelike corner positive control**: the frozen SG-27 pieces
`σ₀(t) = t(e₀+e₂/2)` and `σ₁(t) = te₀ + ((λ−t)/2)e₂` are fed to the §4 root; the actual spliced
length is `√3·λ/2 < λ = rho_x(y)`, with the actual radial as the strictly longer competitor. -/
def ControlSHTimelikeCorner : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let x : HX := chart.symm 0
      let y : HX := qTH lam
      x ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      y ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      SH.CCPiece sigH0 0 (lam / 2) ∧ SH.CCPiece (sigH1 lam) (lam / 2) lam ∧
      sigH0 (lam / 2) = sigH1 lam (lam / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) (lam / 2), sigH0 t ∈ chartBallSet chart (chart (chart.symm 0)) ro) ∧
      (∀ t ∈ Icc (lam / 2) lam, sigH1 lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro) ∧
      sigH0 0 ≠ sigH0 (lam / 2) ∧ sigH1 lam (lam / 2) ≠ sigH1 lam lam ∧
      (∀ c : ℝ, 0 < c →
        vel (E := StrictC2.E4) (sigH1 lam) (lam / 2) ≠
          c • vel (E := StrictC2.E4) sigH0 (lam / 2)) ∧
      SH.IsPWFutureCausalC2 (cornerH lam) 0 lam ∧
      SH.properTimeC2 (cornerH lam) 0 lam
        = SH.properTimeC2 sigH0 0 (lam / 2) + SH.properTimeC2 (sigH1 lam) (lam / 2) lam ∧
      SH.properTimeC2 (cornerH lam) 0 lam = Real.sqrt 3 / 2 * lam ∧
      SH.properTimeC2 (cornerH lam) 0 lam < SH.logRho chart chart_mem Φ x y ∧
      SH.logRelT chart chart_mem Φ x y ∧
      SH.TLPiece (SH.radialC chart Φ x y) 0 1 ∧
      SH.properTimeC2 (SH.radialC chart Φ x y) 0 1 = lam

/-- §7.2 **SH proportional-equality negative control**: the join velocities `λe₀` and `2λe₀` are
different but positively proportional, and the spliced length `3λ` equals the actual `rho_x(y)`; the
same-direction null version gives spliced length `0 = rho_x(y)` with `Rel0` and without `RelT`. -/
def ControlSHProportionalEquality : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let x : HX := chart.symm 0
      let zT : HX := qTH lam
      let yT : HX := qTH (3 * lam)
      let zN : HX := qNH lam
      let yN : HX := qNH (3 * lam)
      -- timelike (positive-ray) version: equality is attained
      logVec chart Φ x zT = lam • StrictC2.ev 0 ∧
      logVec chart Φ zT yT = (2 * lam) • StrictC2.ev 0 ∧
      vel (E := StrictC2.E4) (shift (SH.radialC chart Φ zT yT)) 1 =
        (2 * lam) • StrictC2.ev 0 ∧
      vel (E := StrictC2.E4) (SH.radialC chart Φ x zT) 1 = lam • StrictC2.ev 0 ∧
      vel (E := StrictC2.E4) (shift (SH.radialC chart Φ zT yT)) 1 =
        (2 : ℝ) • vel (E := StrictC2.E4) (SH.radialC chart Φ x zT) 1 ∧
      SH.logRho chart chart_mem Φ x zT = lam ∧
      SH.logRho chart chart_mem Φ zT yT = 2 * lam ∧
      SH.logRho chart chart_mem Φ x yT = 3 * lam ∧
      SH.properTimeC2 (splice (SH.radialC chart Φ x zT) (shift (SH.radialC chart Φ zT yT)) 1)
          0 2 = SH.logRho chart chart_mem Φ x yT ∧
      -- same-direction null version: length 0 = rho, Rel0 but not RelT
      logVec chart Φ x zN = lam • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      logVec chart Φ zN yN = (2 * lam) • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      vel (E := StrictC2.E4) (shift (SH.radialC chart Φ zN yN)) 1 =
        (2 : ℝ) • vel (E := StrictC2.E4) (SH.radialC chart Φ x zN) 1 ∧
      SH.logQ chart chart_mem Φ x yN = 0 ∧
      SH.logRho chart chart_mem Φ x yN = 0 ∧
      SH.properTimeC2 (splice (SH.radialC chart Φ x zN) (shift (SH.radialC chart Φ zN yN)) 1)
          0 2 = 0 ∧
      SH.logRel0 chart chart_mem Φ x yN ∧
      ¬ SH.logRelT chart chart_mem Φ x yN

end HalfCtl

section TwoChartCtl

open TwoChart

/-- §7.3 **strict `C²` two-chart control**: the same physical `Carrier` two-piece curve is fed to
the §4 root in both charts; the two join velocities are compared through the actual chart
transition and are not positive multiples, and the actual splice length is strictly smaller than
`rho = λ` in both charts.

C2 revision 1 (this text was written before any control proof; the check of the join point found
that the two literal velocities originally listed are the `eMinus` readings, not the preferred-chart
actual velocities): at the join the `H`-time is `λ/2 > 0`, so `chartAt` there is `ePlus` and the
actual velocities are `e₀ + (1/4 + λ)e₁` and `e₀ + (λ − 1/4)e₁`.  The revision keeps the `eMinus`
readings as separate conjuncts and adds the chain identity of the actual transition differential
`fderiv ℝ (transition eMinus ePlus)`, i.e. it strengthens the control, and it states the positive
non-proportionality for the actual preferred-chart velocities. -/

def ControlTwoChartStrict : Prop :=
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  ∃ (ρm κm rom rim : ℝ) (Φm : E4 → E4 → E4) (ρp κp rop rip : ℝ) (Φp : E4 → E4 → E4) (ε : ℝ),
    LocalComparisonAt S eMinus eMinus_mem (H.symm 0) ρm κm rom rim Φm ∧
    LocalComparisonAt S ePlus ePlus_mem (H.symm 0) ρp κp rop rip Φp ∧
    0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let x : Carrier := H.symm 0
      let y : Carrier := gamma lam
      x ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim ∧
      y ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim ∧
      x ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip ∧
      y ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip ∧
      S.CCPiece sigT0 0 (lam / 2) ∧ S.CCPiece (sigT1 lam) (lam / 2) lam ∧
      sigT0 (lam / 2) = sigT1 lam (lam / 2) ∧
      S.logRho eMinus eMinus_mem Φm x y = lam ∧
      S.logRho ePlus ePlus_mem Φp x y = lam ∧
      chartAt E4 (sigT0 (lam / 2)) = ePlus ∧
      deriv (fun s => eMinus (sigT0 s)) (lam / 2)
        = StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1 ∧
      deriv (fun s => eMinus (sigT1 lam s)) (lam / 2)
        = StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1 ∧
      fderiv ℝ (transition eMinus ePlus) (eMinus (sigT0 (lam / 2)))
        (StrictC2.ev 0 + (1 / 4 : ℝ) • StrictC2.ev 1)
        = vel (E := E4) sigT0 (lam / 2) ∧
      fderiv ℝ (transition eMinus ePlus) (eMinus (sigT1 lam (lam / 2)))
        (StrictC2.ev 0 - (1 / 4 : ℝ) • StrictC2.ev 1)
        = vel (E := E4) (sigT1 lam) (lam / 2) ∧
      vel (E := E4) sigT0 (lam / 2) = StrictC2.ev 0 + (1 / 4 + lam) • StrictC2.ev 1 ∧
      vel (E := E4) (sigT1 lam) (lam / 2) = StrictC2.ev 0 + (lam - 1 / 4) • StrictC2.ev 1 ∧
      (∀ c : ℝ, 0 < c →
        vel (E := E4) (sigT1 lam) (lam / 2) ≠ c • vel (E := E4) sigT0 (lam / 2)) ∧

      S.IsPWFutureCausalC2 (cornerT lam) 0 lam ∧
      S.properTimeC2 (cornerT lam) 0 lam
        = S.properTimeC2 sigT0 0 (lam / 2) + S.properTimeC2 (sigT1 lam) (lam / 2) lam ∧
      S.properTimeC2 (cornerT lam) 0 lam < S.logRho eMinus eMinus_mem Φm x y ∧
      S.properTimeC2 (cornerT lam) 0 lam < S.logRho ePlus ePlus_mem Φp x y ∧
      S.logRelT eMinus eMinus_mem Φm x y ∧ S.logRelT ePlus ePlus_mem Φp x y ∧
      S.TLPiece (S.radialC eMinus Φm x y) 0 1 ∧ S.TLPiece (S.radialC ePlus Φp x y) 0 1 ∧
      S.properTimeC2 (S.radialC eMinus Φm x y) 0 1 = lam ∧
      S.properTimeC2 (S.radialC ePlus Φp x y) 0 1 = lam

end TwoChartCtl

end SG28Spec

end SingularityLab.Geometry
