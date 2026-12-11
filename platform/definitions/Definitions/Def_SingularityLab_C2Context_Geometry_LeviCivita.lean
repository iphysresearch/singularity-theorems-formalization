import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz




-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `rot3L D u v w = D w u v`, a continuous linear operation on trilinear forms. -/
noncomputable def rot3L : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)
      (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap



/-- The Koszul operation: `koszulL D u v w = ½ (D u v w + D v u w − D w u v)`. -/
noncomputable def koszulL :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap - rot3L)

@[simp] theorem koszulL_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    koszulL D u v w = (1 / 2) * (D u v w + D v u w - D w u v) := by
  rfl

/-- Derivative of `y ↦ c y u v` for a bilinear-map valued `c`. -/
theorem hasFDerivAt_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E}
    (hc : HasFDerivAt c c' x) (u : F) (v : G) :
    HasFDerivAt (fun y => c y u v) ((apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u) ∘L c') x := by
  have h := (apply ℝ H v ∘L apply ℝ (G →L[ℝ] H) u).hasFDerivAt.comp x hc
  exact h

theorem fderiv_apply₂ {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : E → F →L[ℝ] G →L[ℝ] H} {x : E} (hc : DifferentiableAt ℝ c x) (u : F) (v : G) (z : E) :
    fderiv ℝ (fun y => c y u v) x z = fderiv ℝ c x z u v := by
  rw [(hasFDerivAt_apply₂ hc.hasFDerivAt u v).fderiv]
  simp



namespace LorentzMetric













variable [FiniteDimensional ℝ E]

















end LorentzMetric

end SingularityLab.Geometry
