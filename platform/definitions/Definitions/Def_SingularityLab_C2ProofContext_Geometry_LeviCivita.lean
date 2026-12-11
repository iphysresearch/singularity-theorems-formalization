import Mathlib
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian




-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]













/-- A smooth Lorentz metric on an open coordinate domain `U ⊆ E` (coordinate-local model). -/
structure LorentzMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the coordinate domain -/
  U : Set E
  isOpen_U : IsOpen U
  /-- the metric field -/
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) g U
  lorentz : ∀ x ∈ U, IsLorentzian (g x)

namespace LorentzMetric

variable (M : LorentzMetric E) {x : E}



theorem contDiffAt_g (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) M.g x :=
  M.smooth.contDiffAt (M.isOpen_U.mem_nhds hx)



theorem contDiffAt_fderiv_g (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ M.g) x :=
  (M.contDiffAt_g hx).fderiv_right (by simp)



variable [FiniteDimensional ℝ E]

/-- **Christoffel map**, constructed from the metric: `Γ x u v = (g x)⁻¹ (koszul (Dg x) u v)`. -/
noncomputable def Γ (x : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] ℝ) E (M.g x).inverse ∘L koszulL (fderiv ℝ M.g x)

theorem isInvertible (hx : x ∈ M.U) : (M.g x).IsInvertible := (M.lorentz x hx).isInvertible









/-- The Christoffel map is smooth on `U`. -/
theorem contDiffAt_Γ (hx : x ∈ M.U) : ContDiffAt ℝ (⊤ : ℕ∞) M.Γ x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (M.g y).inverse) x :=
    (M.isInvertible hx).contDiffAt_map_inverse.comp x (M.contDiffAt_g hx)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => compL ℝ E (E →L[ℝ] ℝ) E (M.g y).inverse) x := by
    have hL : ContDiff ℝ (⊤ : ℕ∞) (compL ℝ E (E →L[ℝ] ℝ) E) := ContinuousLinearMap.contDiff _
    exact hL.contDiffAt.comp x h1
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => koszulL (fderiv ℝ M.g y)) x := by
    have hK : ContDiff ℝ (⊤ : ℕ∞) (koszulL (E := E)) := ContinuousLinearMap.contDiff _
    exact hK.contDiffAt.comp x (M.contDiffAt_fderiv_g hx)
  exact h2.clm_comp h3



end LorentzMetric

end SingularityLab.Geometry
