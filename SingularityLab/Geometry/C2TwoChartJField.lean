import SingularityLab.Geometry.C2TwoChartTFrame
import SingularityLab.Geometry.C2TwoChartNFrame

/-!
# SG-20 (controls): covariant derivatives and curvature terms of the control fields

Physical constant fields along the two control curves, read in preferred charts.  Proved here (no
Jacobi statement): the actual `covDA` of the physical `e₁` is the preferred reading of the physical
`(a'/a) e₁`, the second actual `covDA` is the preferred reading of `(a''/a) e₁`, constant fields
without `e₁` part have vanishing `covDA`, and the actual curvature terms `R(J, γ', γ')` are the
preferred readings of `−(a''/a) e₁` (for `J = e₁`) and of `0` (for `J = e₂, e₃`).  All along
`gamma` (timelike) and `gammaN` (null), crossing the chart switch.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### Along `gamma` -/

theorem covDA_gamma_e1 (s : ℝ) :
    S.covDA gamma (physField gamma (fun _ => (StrictC2.ev 1 : E4))) s =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4)) s := by
  rw [covDA_physField (gamma_curveDiff s) (differentiableAt_const _), H_comp_gamma]
  simp only [physField]
  rw [covD_gam_e1]

theorem covDA_gamma_eq_e1 :
    S.covDA gamma (physField gamma (fun _ => (StrictC2.ev 1 : E4))) =
      physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4)) :=
  funext covDA_gamma_e1

theorem differentiableAt_ratio_e1 (t : ℝ) :
    DifferentiableAt ℝ (fun r => (StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4)) t :=
  ((hasDerivAt_ratio t).smul_const (StrictC2.ev 1)).differentiableAt

theorem covDA2_gamma_e1 (s : ℝ) :
    S.covDA gamma (S.covDA gamma (physField gamma (fun _ => (StrictC2.ev 1 : E4)))) s =
      physField gamma (fun r => (StrictC2.dda r / StrictC2.a r) • (StrictC2.ev 1 : E4)) s := by
  rw [covDA_gamma_eq_e1, covDA_physField (gamma_curveDiff s) (differentiableAt_ratio_e1 s),
    H_comp_gamma]
  simp only [physField]
  rw [covD_gam_ratio]

theorem covDA_gamma_const {v : E4} (hv : v 1 = 0) (s : ℝ) :
    S.covDA gamma (physField gamma (fun _ => v)) s = 0 := by
  rw [covDA_physField (gamma_curveDiff s) (differentiableAt_const _), H_comp_gamma,
    physField_eq_zero_iff]
  exact covD_gam_const hv s

theorem covDA_gamma_eq_const {v : E4} (hv : v 1 = 0) :
    S.covDA gamma (physField gamma (fun _ => v)) = fun _ => 0 :=
  funext (covDA_gamma_const hv)

theorem riemA_gamma_e1 (s : ℝ) :
    S.riemA gamma (physField gamma (fun _ => (StrictC2.ev 1 : E4))) (vel gamma) (vel gamma) s =
      physField gamma
        (fun r => (-(StrictC2.dda r / StrictC2.a r)) • (StrictC2.ev 1 : E4)) s := by
  rw [vel_gamma_eq, riemA_physField]
  simp only [physField]
  rw [riem_e1_e0_e0, H_gamma_zero]

theorem riemA_gamma_const {v : E4} (hv0 : v 0 = 0) (hv1 : v 1 = 0) (s : ℝ) :
    S.riemA gamma (physField gamma (fun _ => v)) (vel gamma) (vel gamma) s = 0 := by
  rw [vel_gamma_eq, riemA_physField, physField_eq_zero_iff]
  exact riem_u_e0_e0 _ v hv0 hv1

/-! ### Along `gammaN` -/

theorem covDA_gammaN_e1 (s : ℝ) :
    S.covDA gammaN (physField gammaN (fun _ => (StrictC2.ev 1 : E4))) s =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4)) s := by
  rw [covDA_physField (gammaN_curveDiff s) (differentiableAt_const _), H_comp_gammaN]
  simp only [physField]
  rw [covD_null_e1]

theorem covDA_gammaN_eq_e1 :
    S.covDA gammaN (physField gammaN (fun _ => (StrictC2.ev 1 : E4))) =
      physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • (StrictC2.ev 1 : E4)) :=
  funext covDA_gammaN_e1

theorem covDA2_gammaN_e1 (s : ℝ) :
    S.covDA gammaN (S.covDA gammaN (physField gammaN (fun _ => (StrictC2.ev 1 : E4)))) s =
      physField gammaN (fun r => (StrictC2.dda r / StrictC2.a r) • (StrictC2.ev 1 : E4)) s := by
  rw [covDA_gammaN_eq_e1, covDA_physField (gammaN_curveDiff s) (differentiableAt_ratio_e1 s),
    H_comp_gammaN]
  simp only [physField]
  rw [covD_null_ratio]

theorem covDA_gammaN_const {v : E4} (hv : v 1 = 0) (s : ℝ) :
    S.covDA gammaN (physField gammaN (fun _ => v)) s = 0 := by
  rw [covDA_physField (gammaN_curveDiff s) (differentiableAt_const _), H_comp_gammaN,
    physField_eq_zero_iff]
  exact covD_null_const hv s

theorem covDA_gammaN_eq_const {v : E4} (hv : v 1 = 0) :
    S.covDA gammaN (physField gammaN (fun _ => v)) = fun _ => 0 :=
  funext (covDA_gammaN_const hv)

theorem riemA_gammaN_e1 (s : ℝ) :
    S.riemA gammaN (physField gammaN (fun _ => (StrictC2.ev 1 : E4))) (vel gammaN)
        (vel gammaN) s =
      physField gammaN
        (fun r => (-(StrictC2.dda r / StrictC2.a r)) • (StrictC2.ev 1 : E4)) s := by
  rw [vel_gammaN_eq, riemA_physField]
  simp only [physField]
  rw [riem_e1_null_null, H_gammaN_zero]

theorem riemA_gammaN_const {v : E4} (hv0 : v 0 = 0) (hv1 : v 1 = 0) (s : ℝ) :
    S.riemA gammaN (physField gammaN (fun _ => v)) (vel gammaN) (vel gammaN) s = 0 := by
  rw [vel_gammaN_eq, riemA_physField, physField_eq_zero_iff]
  exact riem_u_null_null _ v hv0 hv1

end TwoChart

end SingularityLab.Geometry
