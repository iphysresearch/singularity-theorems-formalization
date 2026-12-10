import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic
import SingularityLab.Geometry.Curve
import SingularityLab.Geometry.Minkowski

/-!
# SG-17 D: one-way consistency bridge (frozen smooth layer ⇒ `C²` layer)

For every frozen smooth `M : LorentzMetric E`, the lowered object `M.toC2 : LorentzMetricC2 E`
has the same domain and metric field, and the objects constructed by the `C²` layer coincide with
those of the frozen smooth layer: the Christoffel map, the covariant derivative, the Riemann and
Ricci tensors (same convention, same operator, same trace), the covariant derivative along
curves, the spray, and the geodesic predicate (on the same `γ, I`).

These statements are **consistency theorems only**.  The general `C²` theorems
(`LorentzMetricC2.*` in `C2Metric`, `C2Curvature`, `C2Geodesic`) never take a smooth metric as
input; there is no map from `LorentzMetricC2` back to `LorentzMetric`.

Regression control: Minkowski space lowered to the `C²` layer has `Γ = 0`, `Ric = 0`, and the
time line is a geodesic of the new predicate.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

theorem toC2_U : M.toC2.U = M.U := rfl

theorem toC2_g : M.toC2.g = M.g := rfl

theorem toC2_Γ : M.toC2.Γ = M.Γ := rfl

theorem toC2_nabla : M.toC2.nabla = M.nabla := rfl

theorem toC2_riem : M.toC2.riem = M.riem := rfl

theorem toC2_ricci : M.toC2.ricci = M.ricci := rfl

theorem toC2_covD : M.toC2.covD = M.covD := rfl

theorem toC2_geodesicField : M.toC2.geodesicField = M.geodesicField := rfl

theorem isGeodesic_toC2_iff (γ : ℝ → E) (I : Set ℝ) : M.toC2.IsGeodesic γ I ↔ M.IsGeodesic γ I :=
  ⟨fun h => ⟨h.isOpen, h.isPreconnected, h.nonempty, h.mem_U, h.hasDerivAt, h.hasDerivAt_deriv⟩,
    fun h => ⟨h.isOpen, h.isPreconnected, h.nonempty, h.mem_U, h.hasDerivAt, h.hasDerivAt_deriv⟩⟩

/-- **Regression control**: Minkowski space lowered to the `C²` layer. -/
theorem minkowski_toC2_control :
    (∀ x : Minkowski.E4, Minkowski.minkowski.toC2.Γ x = 0) ∧
      (∀ x v w : Minkowski.E4, Minkowski.minkowski.toC2.ricci x v w = 0) ∧
      Minkowski.minkowski.toC2.IsGeodesic Minkowski.timeline univ :=
  ⟨fun x => by rw [toC2_Γ]; exact Minkowski.minkowski_Γ x,
    fun x v w => by rw [toC2_ricci]; exact Minkowski.minkowski_ricci x v w,
    (isGeodesic_toC2_iff _ _ _).2 Minkowski.geodesic_timeline⟩

end LorentzMetric

end SingularityLab.Geometry
