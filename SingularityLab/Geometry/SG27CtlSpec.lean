import SingularityLab.Geometry.SG27Spec
import SingularityLab.Geometry.C2HalfDefs
import SingularityLab.Geometry.C2TwoChartDefs

/-!
# SG-27 C1 (control part): necessary positive and negative controls as transparent Props

Written and type-checked **before** any SG-27 main proof.  The models are the frozen ones: the
actual flat half-space `HalfSpace.SH` (single chart `chart`, `p = chart.symm 0`) and the actual
strict-`C²` two-chart space-time `TwoChart.S` (`eMinus`, `ePlus`, `p = H.symm 0`, time axis
`gamma`, metric not `C³` at `0`).  Every control takes the data `ρ, κ, ro, ri, Φ` returned by the
same general main block `LocalComparisonAt` (contract §7: the general comparison is actually
invoked on the same object); the models only test the general comparison and its boundaries and
do not replace the general root.  The only new inputs are the explicit competitor curves and test
points below (plain definitions).

* `ControlHalfCorner` (§7.1): two-piece future timelike corner competitor `σ0, σ1` from `p` to
  `qT = chart.symm(λ e₀)`, total proper time `(√3/2) λ < λ = rho_p(qT)` (actual radial length).
* `ControlHalfBoundary` (§7.2): the null point `qN` (nonzero null log, radial null, length `0`,
  `CausIn` but no `ChronIn`), the spacelike point `qS` (`rho = 0` but no causal connection), the
  past point `qP` (`rho = λ > 0` but no causal connection) and the non-differentiability of
  `s ↦ rho_p(chart.symm((λ+s)e₀ + λ e₂))` at the null boundary `s = 0`.
* `ControlTwoChartCompare` (§7.3): the general root in both charts at `H.symm 0`, endpoint
  readings `λ e₀` / `λ e₀ + λ² e₁` coordinated by the actual transition, both logs `λ e₀`, radial
  length `λ`, and the two-piece `Carrier` competitor with piece energies `-1 + a(t)²/16`,
  `1 ≤ a ≤ 2` on `[0,λ]`, total proper time `≤ (√15/4) λ < λ`, bounded in both charts.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG27Spec

open ContinuousLinearMap Filter Topology Set Manifold

section HalfCtl

open HalfSpace

/-- (Control input) first corner piece `t ↦ t (e₀ + e₂/2)`. -/
noncomputable def sigH0 (t : ℝ) : HX :=
  chart.symm (t • (StrictC2.ev 0 + (1 / 2 : ℝ) • StrictC2.ev 2))

/-- (Control input) second corner piece `t ↦ t e₀ + ((λ - t)/2) e₂`. -/
noncomputable def sigH1 (lam t : ℝ) : HX :=
  chart.symm (t • StrictC2.ev 0 + ((lam - t) / 2) • StrictC2.ev 2)

/-- (Control input) the two-piece corner competitor. -/
noncomputable def cornerH (lam t : ℝ) : HX := if t ≤ lam / 2 then sigH0 t else sigH1 lam t

/-- (Control input) test points `qT, qN, qS, qP` and the null-boundary family `q(s)`. -/
noncomputable def qTH (lam : ℝ) : HX := chart.symm (lam • StrictC2.ev 0)
noncomputable def qNH (lam : ℝ) : HX := chart.symm (lam • (StrictC2.ev 0 + StrictC2.ev 2))
noncomputable def qSH (lam : ℝ) : HX := chart.symm (lam • StrictC2.ev 2)
noncomputable def qPH (lam : ℝ) : HX := chart.symm ((-lam) • StrictC2.ev 0)
noncomputable def qBH (lam s : ℝ) : HX := chart.symm ((lam + s) • StrictC2.ev 0 + lam • StrictC2.ev 2)

/-- §7.1 actual local comparison and a non-radial corner competitor in the flat half-space. -/
def ControlHalfCorner : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      qTH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      logVec chart Φ (chart.symm 0) (qTH lam) = lam • StrictC2.ev 0 ∧
      SH.logRelT chart chart_mem Φ (chart.symm 0) (qTH lam) ∧
      SH.logRho chart chart_mem Φ (chart.symm 0) (qTH lam) = lam ∧
      SH.TLPiece (SH.radialC chart Φ (chart.symm 0) (qTH lam)) 0 1 ∧
      SH.properTimeC2 (SH.radialC chart Φ (chart.symm 0) (qTH lam)) 0 1 = lam ∧
      SH.TLPiece sigH0 0 (lam / 2) ∧ SH.TLPiece (sigH1 lam) (lam / 2) lam ∧
      sigH0 (lam / 2) = sigH1 lam (lam / 2) ∧
      EqOn (cornerH lam) sigH0 (Icc 0 (lam / 2)) ∧
      EqOn (cornerH lam) (sigH1 lam) (Icc (lam / 2) lam) ∧
      SH.IsPWFutureTimelikeC2 (cornerH lam) 0 lam ∧
      cornerH lam 0 = chart.symm 0 ∧ cornerH lam lam = qTH lam ∧
      (∀ t ∈ Icc 0 lam, cornerH lam t ∈ chartBallSet chart (chart (chart.symm 0)) ro) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        SH.radialC chart Φ (chart.symm 0) (qTH lam) s ≠ cornerH lam (lam / 2)) ∧
      (∀ t ∈ Icc 0 (lam / 2), SH.gA sigH0 (vel sigH0) (vel sigH0) t = -3 / 4) ∧
      (∀ t ∈ Icc (lam / 2) lam,
        SH.gA (sigH1 lam) (vel (sigH1 lam)) (vel (sigH1 lam)) t = -3 / 4) ∧
      SH.properTimeC2 (cornerH lam) 0 lam = Real.sqrt 3 / 2 * lam ∧
      SH.properTimeC2 (cornerH lam) 0 lam ≤
        SH.logRho chart chart_mem Φ (chart.symm 0) (qTH lam) ∧
      Real.sqrt 3 / 2 * lam < lam

/-- §7.2 null, spacelike and past boundaries and the non-differentiability of `rho` at the null
boundary, all on the same general data in the flat half-space. -/
def ControlHalfBoundary : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧ 0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      -- null boundary
      qNH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      logVec chart Φ (chart.symm 0) (qNH lam) = lam • (StrictC2.ev 0 + StrictC2.ev 2) ∧
      logVec chart Φ (chart.symm 0) (qNH lam) ≠ 0 ∧
      SH.logQ chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 ∧
      SH.logRel0 chart chart_mem Φ (chart.symm 0) (qNH lam) ∧
      ¬ SH.logRelT chart chart_mem Φ (chart.symm 0) (qNH lam) ∧
      SH.CCPiece (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, SH.gA (SH.radialC chart Φ (chart.symm 0) (qNH lam))
        (vel (SH.radialC chart Φ (chart.symm 0) (qNH lam)))
        (vel (SH.radialC chart Φ (chart.symm 0) (qNH lam))) s = 0) ∧
      SH.properTimeC2 (SH.radialC chart Φ (chart.symm 0) (qNH lam)) 0 1 = 0 ∧
      SH.CausIn (chartBallSet chart (chart (chart.symm 0)) ro) (chart.symm 0) (qNH lam) ∧
      ¬ SH.ChronIn (chartBallSet chart (chart (chart.symm 0)) ro) (chart.symm 0) (qNH lam) ∧
      -- spacelike: rho = 0 is not a causal certificate
      qSH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      0 < SH.logQ chart chart_mem Φ (chart.symm 0) (qSH lam) ∧
      SH.logRho chart chart_mem Φ (chart.symm 0) (qSH lam) = 0 ∧
      ¬ SH.logRel0 chart chart_mem Φ (chart.symm 0) (qSH lam) ∧
      ¬ SH.CausIn (chartBallSet chart (chart (chart.symm 0)) ro) (chart.symm 0) (qSH lam) ∧
      -- past: a negative norm alone is not future reachability
      qPH lam ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      SH.logQ chart chart_mem Φ (chart.symm 0) (qPH lam) < 0 ∧
      SH.logRho chart chart_mem Φ (chart.symm 0) (qPH lam) = lam ∧
      ¬ SH.logRel0 chart chart_mem Φ (chart.symm 0) (qPH lam) ∧
      ¬ SH.CausIn (chartBallSet chart (chart (chart.symm 0)) ro) (chart.symm 0) (qPH lam) ∧
      -- `rho` is not differentiable at the null boundary
      (∃ s₀ > (0 : ℝ), ∀ s ∈ Ioo (-s₀) s₀,
        qBH lam s ∈ chartBallSet chart (chart (chart.symm 0)) ro) ∧
      qBH lam 0 = qNH lam ∧
      SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam 0) = 0 ∧
      ¬ DifferentiableAt ℝ (fun s => SH.logRho chart chart_mem Φ (chart.symm 0) (qBH lam s)) 0

end HalfCtl

section TwoChartCtl

open TwoChart

/-- (Control input) first `Carrier` piece `t ↦ H⁻¹(t e₀ + (t/4) e₁)`. -/
noncomputable def sigT0 (t : ℝ) : Carrier :=
  H.symm (t • StrictC2.ev 0 + (t / 4) • StrictC2.ev 1)

/-- (Control input) second `Carrier` piece `t ↦ H⁻¹(t e₀ + ((λ - t)/4) e₁)`. -/
noncomputable def sigT1 (lam t : ℝ) : Carrier :=
  H.symm (t • StrictC2.ev 0 + ((lam - t) / 4) • StrictC2.ev 1)

/-- (Control input) the two-piece `Carrier` competitor. -/
noncomputable def cornerT (lam t : ℝ) : Carrier := if t ≤ lam / 2 then sigT0 t else sigT1 lam t

/-- §7.3 strict `C²` two-chart control: the general root in both charts at `H.symm 0`, chart
coordination by the actual transition, and the actual competitor with varying scale `a(t)`. -/
def ControlTwoChartCompare : Prop :=
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  eMinus (H.symm 0) = 0 ∧ ePlus (H.symm 0) = 0 ∧
  ∃ (ρm κm rom rim : ℝ) (Φm : E4 → E4 → E4) (ρp κp rop rip : ℝ) (Φp : E4 → E4 → E4) (ε : ℝ),
    LocalComparisonAt S eMinus eMinus_mem (H.symm 0) ρm κm rom rim Φm ∧
    LocalComparisonAt S ePlus ePlus_mem (H.symm 0) ρp κp rop rip Φp ∧
    0 < ε ∧ ε ≤ 1 ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      gamma lam ∈ chartBallSet eMinus (eMinus (H.symm 0)) rim ∧
      gamma lam ∈ chartBallSet ePlus (ePlus (H.symm 0)) rip ∧
      eMinus (gamma lam) = lam • StrictC2.ev 0 ∧
      ePlus (gamma lam) = lam • StrictC2.ev 0 + lam ^ 2 • StrictC2.ev 1 ∧
      transition eMinus ePlus (lam • StrictC2.ev 0) = lam • StrictC2.ev 0 + lam ^ 2 • StrictC2.ev 1 ∧
      logVec eMinus Φm (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 ∧
      logVec ePlus Φp (H.symm 0) (gamma lam) = lam • StrictC2.ev 0 ∧
      S.logRelT eMinus eMinus_mem Φm (H.symm 0) (gamma lam) ∧
      S.logRelT ePlus ePlus_mem Φp (H.symm 0) (gamma lam) ∧
      S.logRho eMinus eMinus_mem Φm (H.symm 0) (gamma lam) = lam ∧
      S.logRho ePlus ePlus_mem Φp (H.symm 0) (gamma lam) = lam ∧
      S.properTimeC2 (S.radialC eMinus Φm (H.symm 0) (gamma lam)) 0 1 = lam ∧
      S.properTimeC2 (S.radialC ePlus Φp (H.symm 0) (gamma lam)) 0 1 = lam ∧
      S.TLPiece sigT0 0 (lam / 2) ∧ S.TLPiece (sigT1 lam) (lam / 2) lam ∧
      sigT0 (lam / 2) = sigT1 lam (lam / 2) ∧
      EqOn (cornerT lam) sigT0 (Icc 0 (lam / 2)) ∧
      EqOn (cornerT lam) (sigT1 lam) (Icc (lam / 2) lam) ∧
      S.IsPWFutureTimelikeC2 (cornerT lam) 0 lam ∧
      cornerT lam 0 = H.symm 0 ∧ cornerT lam lam = gamma lam ∧
      (∀ t ∈ Icc 0 lam, cornerT lam t ∈ chartBallSet eMinus (eMinus (H.symm 0)) rom) ∧
      (∀ t ∈ Icc 0 lam, cornerT lam t ∈ chartBallSet ePlus (ePlus (H.symm 0)) rop) ∧
      (∀ t ∈ Icc 0 (lam / 2),
        S.gA sigT0 (vel sigT0) (vel sigT0) t = -1 + StrictC2.a t ^ 2 / 16) ∧
      (∀ t ∈ Icc (lam / 2) lam,
        S.gA (sigT1 lam) (vel (sigT1 lam)) (vel (sigT1 lam)) t = -1 + StrictC2.a t ^ 2 / 16) ∧
      (∀ t ∈ Icc 0 lam, 1 ≤ StrictC2.a t ∧ StrictC2.a t ≤ 2) ∧
      S.properTimeC2 (cornerT lam) 0 lam ≤ Real.sqrt 15 / 4 * lam ∧
      Real.sqrt 15 / 4 * lam < lam ∧
      S.properTimeC2 (cornerT lam) 0 lam ≤ S.logRho eMinus eMinus_mem Φm (H.symm 0) (gamma lam) ∧
      S.properTimeC2 (cornerT lam) 0 lam ≤ S.logRho ePlus ePlus_mem Φp (H.symm 0) (gamma lam)

end TwoChartCtl

end SG27Spec

end SingularityLab.Geometry
