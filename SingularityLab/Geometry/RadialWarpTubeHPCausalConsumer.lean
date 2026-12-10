import SingularityLab.Geometry.RadialWarpTubeC2Chronology
import SingularityLab.Geometry.RadialWarpTubeTimelike
import SingularityLab.Geometry.RadialWarpTubeSphereGraph
import SingularityLab.Geometry.C2FaithfulCompactHypersurface

/-! Actual consumers on this same Tube spacetime.
The C2 chronology premise is proved from the real finite-curve bridge. The
causal obstruction below does not assert curvature N, genericity or a finite
endpoint; those remain separate obligations for the final restricted model. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

/-- The real compact hypersurface and real C2 chronology consume the proved HP branch.
There is no supplied chronology, focal, trapped-set or global-core parameter. -/
theorem spacetime_not_allCausalGeodesicsConjugate :
    ¬ (spacetime ha hp hQ hL).toC2.C2AllCausalGeodesicsConjugate := by
  intro hconj
  exact (embeddedUnitSlice ha hp hQ hL).contradiction_of_HP Minkowski.finrank_E4
    (c2_spacetime_isChronological ha hp hQ hL) hconj

/-- Both actual complete test families in the same full-domain spacetime.
The final Good/gates restriction still requires separate membership proofs. -/
theorem spacetime_nonemptyTimelike_and_null (hlower : ∀ t, 1 ≤ a t) :
    P07PlusSpec.P07PlusNonemptyTimelike (spacetime ha hp hQ hL) ∧
      P07PlusSpec.P07PlusNonemptyNull (spacetime ha hp hQ hL) :=
  ⟨spacetime_nonemptyTimelike ha hp hQ hL, spacetime_nonemptyNull ha hlower hQ hL⟩

end SingularityLab.Geometry.RadialWarp.Tube
