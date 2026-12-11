import SingularityLab.Geometry.C2CausalSmoothBridge
import SingularityLab.Geometry.RadialWarpTubeChronology

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem c2_spacetime_isChronological :
    (spacetime ha hp hQ hL).toC2.C2IsChronological :=
  ((spacetime ha hp hQ hL).toC2_isChronological_iff).mpr
    (spacetime_isChronological ha hp hQ hL)

end SingularityLab.Geometry.RadialWarp.Tube
