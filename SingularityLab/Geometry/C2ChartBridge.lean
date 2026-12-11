import SingularityLab.Geometry.C2Chart
import SingularityLab.Geometry.ChartChange

/-!
# SG-18 E: one-way bridge (frozen smooth chart change ⇒ `C³`/`C²` chart covariance)

For every frozen smooth metric `M : LorentzMetric E` and every frozen `M.ChartMap` (smooth `φ` on
an open `V`, image in `M.U`, pointwise invertible derivative), the *same* `V`, `φ`, `Dφ` are a
`M.toC2.ChartMapC3` (the `C^∞` regularity lowered to `C³`), and the objects constructed by the
general `C²` covariance layer from the same pulled-back field coincide with the frozen smooth
pulled-back objects lowered by `LorentzMetric.toC2`:

* same domain (`bridge_U`) and same metric field (`bridge_g`);
* same actual Christoffel map, Riemann tensor, Ricci tensor and covariant derivative along curves
  (`bridge_Γ`, `bridge_riem`, `bridge_ricci`, `bridge_covD`, all by `rfl`);
* the geodesic predicates agree on the same curve and interval (`bridge_isGeodesic_iff`).

This is a **one-way consistency bridge**.  The general theorems of `C2Chart` never take a smooth
metric as input; there is no map in the other direction, and the core does not import this file.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

namespace ChartMap

variable (C : M.ChartMap)

/-- The frozen smooth chart map, read as a `C³` chart map for the lowered `C²` metric. -/
noncomputable def toC3 : M.toC2.ChartMapC3 where
  V := C.V
  isOpen_V := C.isOpen_V
  φ := C.φ
  c3 := by
    intro y hy
    have h3 : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact (C.smooth y hy).of_le h3 |>.contDiffWithinAt
  maps := C.maps
  invertible := C.invertible

@[simp] theorem toC3_V : C.toC3.V = C.V := rfl

theorem bridge_U : C.toC3.pullback.U = C.pullback.toC2.U := rfl

theorem bridge_g (y u v : E) :
    C.toC3.pullback.g y u v = C.pullback.toC2.g y u v := rfl

theorem bridge_Γ (y : E) : C.toC3.pullback.Γ y = C.pullback.toC2.Γ y := rfl

theorem bridge_riem (y u v w : E) :
    C.toC3.pullback.riem y u v w = C.pullback.toC2.riem y u v w := rfl

theorem bridge_ricci (y v w : E) :
    C.toC3.pullback.ricci y v w = C.pullback.toC2.ricci y v w := rfl

theorem bridge_covD (c Vf : ℝ → E) (t : ℝ) :
    C.toC3.pullback.covD c Vf t = C.pullback.toC2.covD c Vf t := rfl

/-- The geodesic predicates of the two readings agree on the same curve and interval. -/
theorem bridge_isGeodesic_iff (γ : ℝ → E) (I : Set ℝ) :
    C.toC3.pullback.IsGeodesic γ I ↔ C.pullback.toC2.IsGeodesic γ I :=
  ⟨fun h => ⟨h.isOpen, h.isPreconnected, h.nonempty, h.mem_U, h.hasDerivAt, h.hasDerivAt_deriv⟩,
    fun h => ⟨h.isOpen, h.isPreconnected, h.nonempty, h.mem_U, h.hasDerivAt, h.hasDerivAt_deriv⟩⟩

end ChartMap

end LorentzMetric

end SingularityLab.Geometry
