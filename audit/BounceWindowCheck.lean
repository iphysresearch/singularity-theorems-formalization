import SingularityLab.Geometry.BounceWindowHeight

set_option autoImplicit false

open SingularityLab.Geometry
open SingularityLab.Geometry.BounceWindow
open SingularityLab.Geometry.Minkowski (E4 ev)
open Set

#check metric
#check Γ_apply_zero
#check Γ_apply_succ
#check hasDerivAt_time_velocity
#check momentumSquared_const
#check time_surjective_of_unit_complete
#check heightDerivative_sq_le_sharp
#check complete_unit_momentumSquared_gt_sixteen
#check candidateAngle16_crosses_positive_cap

-- This is the actual library connection of the displayed metric, rather than a candidate ODE.
example : metric.Γ (ev 0) (ev 1) (ev 1) 0 = 4 := by
  rw [Γ_apply_zero (by norm_num [windowDomain, windowTime, ev])]
  norm_num [spatialSquare, Flrw.sdot, ev, Pi.single_apply, Fin.ext_iff]

-- The scalar negative value is deliberately not called actual Ricci until that bridge is proved.
example : rTL 16 0 < 0 := by rw [rTL_at_zero]; norm_num

#print axioms isLorentzian_g
#print axioms Γ_apply_zero
#print axioms Γ_apply_succ
#print axioms momentumSquared_const
#print axioms time_surjective_of_unit_complete
#print axioms heightDerivative_sq_le_sharp
#print axioms complete_unit_momentumSquared_gt_sixteen
