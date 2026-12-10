import SingularityLab.Geometry.ScalarKGHP
import SingularityLab.Geometry.MatterBudgetHP
import SingularityLab.Geometry.PointBudgetControls

/-!
# SG-11 R3: the point-source budget and conjugate point for the actual scalar stress

The SG-11 controls verified the scalar EFE, the wave operator and the range along `γN`, and the
SG-10 control produced a conjugate point for the hand-written stress `qTwoT`.  The SG-11 contract
requires the point-source budget for the **independently constructed** `pw.scalarStress phiU UZero`,
so that the conjugate point really passes through the scalar field's own stress rather than through
the SG-10 stand-in.

Everything below uses `phiU_scalarEFE` (the full scalar Einstein equation at `κ = 2`, `Λ = 0`) and the
already proved point budget for `γN`; the window cost equality transports the budget to the scalar
stress, and SG-10's `exists_conjugate_of_matterPointBudget_along` is then **called** with that
budget to get a real conjugate point with the window bound `b ≤ t₁ + 2R`.

`γN` stays a complete maximal future null geodesic and the space-time is not causally generic: this
is a local conjugate-point control, not an incompleteness example, and nothing is claimed about the
whole light cone or about layers 2b/3.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE Minkowski PlaneWave

/-- The scalar stress of the `q = 2` control is the independent `qTwoT` in every chart, so the null
flux along `γN` is `1`: a real binding of the SG-10 flux to the SG-11 stress. -/
theorem phiU_scalarStress_flux_gamN (t : ℝ) :
    LorentzSpacetime.fluxT (pw.scalarStress phiU UZero) gamN t = 1 :=
  phiU_flux_eq_one t

/-- **The window cost of the actual scalar stress is the Ricci index cost**, obtained from the full
scalar Einstein equation; this is the transport that lets the point budget apply to
`pw.scalarStress phiU UZero` itself. -/
theorem phiU_scalarStress_indexCost_eq {R : ℝ} (hR : 0 < R) :
    LorentzSpacetime.matterIndexCost 2 (pw.scalarStress phiU UZero) 2 gamN
        (3 * Real.pi / 4) R =
      indexCost 2 (pw.ricA gamN) (3 * Real.pi / 4) R :=
  pw.matterIndexCost_eq_indexCost_window (T := pw.scalarStress phiU UZero) phiU_scalarEFE
    (fun t _ => (gamN_null contDiff_qTwo t).2.1) hR.le (subset_univ _)

/-- **R3: the point-source focusing budget for the actual scalar stress** `pw.scalarStress phiU
UZero`, with the real window cost transported by `phiU_scalarEFE`. -/
theorem phiU_scalarStress_matterBudget :
    LorentzSpacetime.matterPlateauFocusingBudget 2 (pw.scalarStress phiU UZero) 2 gamN
      (3 * Real.pi / 4)
      (theta (pw.jacobiMatA gamN nE sinJ (3 * Real.pi / 4))
        (pw.jacobiMatA' gamN nE sinJ (3 * Real.pi / 4))) := by
  obtain ⟨R, hR, hlt⟩ := has_pointBudget
  exact ⟨R, hR, by rw [phiU_scalarStress_indexCost_eq hR]; exact hlt⟩

/-- **R3: the conjugate point from SG-10's matter point-source lemma**, for the actual scalar stress
budget.  The window is the one supplied by the budget, `t₁ = 3π/4`, `a = 0`, with the real Jacobi
family `sin • e_j` and the bound `b ≤ 3π/4 + 2R`. -/
theorem phiU_scalarStress_conjugate :
    ∃ R, 0 < R ∧ ∃ b, 3 * Real.pi / 4 < b ∧ b ≤ 3 * Real.pi / 4 + 2 * R ∧
      pw.IsConjugateAlong gamN univ 0 b :=
  pw.exists_conjugate_of_matterPointBudget_along (T := pw.scalarStress phiU UZero) phiU_scalarEFE
    nullFrame_pw (fun j => isJacobi_sin j) (mem_univ 0) (by linarith [Real.pi_pos])
    (subset_univ _) (fun j => sinJ_zero j) (fun j => covDA_sinJ_zero j) det_sin_at
    phiU_scalarStress_matterBudget

/-- Scope of the R3 control: `γN` is a maximal complete future null geodesic, the space-time is not
causally generic, and the conjugate point is local.  No incompleteness, no light-cone statement. -/
theorem phiU_scalarStress_conjugate_scope :
    pw.IsMaximalSpacetimeGeodesic gamN univ ∧ (∀ t, pw.CCone (gamN t) (vel gamN t)) ∧
      ¬ pw.CausalGeneric :=
  phiU_control_scope

end SingularityLab.Geometry
