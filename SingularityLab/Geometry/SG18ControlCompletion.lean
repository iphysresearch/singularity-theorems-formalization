import SingularityLab.Geometry.C3ShearStrict
import SingularityLab.Geometry.C3ShearFlat

/-!
# SG-19 P0: completion of two SG-18 control interfaces (new file; frozen SG-18 sources unchanged)

The SG-18 review accepted the general covariance and the main controls but found two missing
explicit certificates (they were only stated in comments of the frozen files):

* `ShearStrict.g_velocity`: the strict control curve `c(s) = (s, −h(s), 0, 0)` is **unit** timelike
  for the actual pulled-back strict `C²` metric — computed from the frozen complete pullback formula
  `ShearStrict.pullback_g_apply`, `Shear.deriv_c` and `Shear.c_zero`;
* `ShearFlat.Γ_pullback_e0_ne_zero`: the actual pulled-back flat connection satisfies
  `Γ'(e₀)(e₀, e₀) ≠ 0` — from the frozen `ShearFlat.Γ_pullback_e0` (`= 12 e₁`) by reading the
  `e₁`-coordinate `12 ≠ 0`.

These close SG-18 contract obligations; they are proved and verified in SG-19 (not back-dated).
Erratum (recorded, frozen source not edited): `C3ShearFlat.lean:17` calls `h` "not `C³`"; in fact
`h = t|t|³` is `C³` and not `C⁴`, and the flat pulled-back metric `g′` is `C²` and not `C³`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace ShearStrict

/-- **The strict control curve is unit timelike** for the actual pulled-back strict metric. -/
theorem g_velocity (s : ℝ) :
    chart.pullback.g (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) = -1 := by
  rw [Shear.deriv_c, pullback_g_apply, Shear.c_zero]
  simp [Shear.ev, StrictC2.ev, Shear.dh]

end ShearStrict

namespace ShearFlat

/-- **The actual pulled-back flat connection is nonzero at `e₀`**: `Γ'(e₀)(e₀, e₀) = 12 e₁ ≠ 0`. -/
theorem Γ_pullback_e0_ne_zero :
    chart.pullback.Γ (Shear.ev 0) (Shear.ev 0) (Shear.ev 0) ≠ 0 := by
  rw [Γ_pullback_e0]
  intro h
  have h1 := congrFun h 1
  simp [Shear.ev, StrictC2.ev] at h1

end ShearFlat

end SingularityLab.Geometry
