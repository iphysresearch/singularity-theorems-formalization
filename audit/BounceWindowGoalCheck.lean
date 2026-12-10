import SingularityLab

set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

#check BounceWindow.isCompact_trappedSphere
#check BounceWindow.trappedSphere_nonempty
#check BounceWindow.spherePatch_cover
#check BounceWindow.sphere_normal_trace
#check BounceWindow.spherePatch_isTrapped
#check BounceWindow.spacetime_isClosedTrappedSurface
#check BounceWindow.spacetime_hpTrappingCondition
#check BounceWindow.spacetime_hFixed
#check BounceWindow.spacetime_newFixed
#check BounceWindow.spacetime_not_oldFixed
#check BounceWindow.completeFamilies_same_spacetime
#check BounceWindow.completeTimelikeCircle_compensation
#check BounceWindow.spacetime_goalPackage
#check BounceWindow.actual_goalWitness
#check BounceWindow.spacetime_not_causallyComplete
#check BounceWindow.spacetime_incomplete_endpoint
#synth ConnectedSpace BounceWindow.Window
#synth Nonempty BounceWindow.Window

-- Actual inhabitation of the unchanged general target and its full same-spacetime package.
example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness
example : P07PlusSpec.P07PlusGoalPackage BounceWindow.spacetime ∧
    ConnectedSpace BounceWindow.Window := ⟨BounceWindow.spacetime_goalPackage, inferInstance⟩

#print axioms BounceWindow.isCompact_trappedSphere
#print axioms BounceWindow.sphere_normal_trace
#print axioms BounceWindow.spacetime_isClosedTrappedSurface
#print axioms BounceWindow.spacetime_hFixed
#print axioms BounceWindow.spacetime_goalPackage
#print axioms BounceWindow.actual_goalWitness
#print axioms BounceWindow.spacetime_incomplete_endpoint
