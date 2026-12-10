import SingularityLab

set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

#check c2_strictFDeriv_quadratic_shift
#check c2ChartSpliceError_isLittleO
#check c2ChartSpliceError_small
#check BounceWindow.integrable_inverseSquareWeight
#check BounceWindow.integrable_unitRicciDensity
#check BounceWindow.inverseSquare_integral_eq_four_spatial
#check BounceWindow.unitRicciDensity_integral_pos
#check BounceWindow.clock_jacobian_integrable_total
#check BounceWindow.complete_unit_ricci_integrable_and_total_pos
#check BounceWindow.complete_unit_ricA_integrable_and_total_pos
#check BounceWindow.spacetime_timelikePlateauAverage
#check BounceWindow.spacetime_newFixed
#check BounceWindow.completeTimelikeCircle_compensation

-- The original all-tests New, actual failure of Old and same-line compensation coexist.
-- H/trapping and the full general goal witness remain open.
example : P07PlusSpec.NewFixed BounceWindow.spacetime ∧
    ¬ P07PlusSpec.OldFixed BounceWindow.spacetime ∧
    P07PlusSpec.P07PlusTimelikeCompensation BounceWindow.spacetime :=
  ⟨BounceWindow.spacetime_newFixed, BounceWindow.spacetime_not_oldFixed,
    BounceWindow.completeTimelikeCircle_compensation⟩

#print axioms c2ChartSpliceError_small
#print axioms BounceWindow.inverseSquare_integral_eq_four_spatial
#print axioms BounceWindow.unitRicciDensity_integral_pos
#print axioms BounceWindow.complete_unit_ricci_integrable_and_total_pos
#print axioms BounceWindow.spacetime_timelikePlateauAverage
#print axioms BounceWindow.spacetime_newFixed
#print axioms BounceWindow.completeTimelikeCircle_compensation
