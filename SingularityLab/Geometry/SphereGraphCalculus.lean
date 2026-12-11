import SingularityLab.Geometry.RadialWarpChronology

/-! Calculus and topology of actual coordinate graphs.
Retraction identities concern the actual map, and the clock hypothesis is a
whole-neighborhood germ. No independent tangent map or embedding is supplied. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.SphereChart
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

theorem fderiv_injective_of_linear_retraction
    {f : (Fin 3 → ℝ) → E4} {u : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f u)
    (p : E4 →L[ℝ] (Fin 3 → ℝ)) (hret : (fun v => p (f v)) = id) :
    Function.Injective (fderiv ℝ f u) := by
  have hcomp : HasFDerivAt (fun v => p (f v)) (p.comp (fderiv ℝ f u)) u :=
    p.hasFDerivAt.comp u hf.hasFDerivAt
  rw [hret] at hcomp
  have he := hcomp.unique (hasFDerivAt_id u)
  have hleft : Function.LeftInverse (fun v => p v) (fderiv ℝ f u) := by
    intro w
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) => L w) he
  exact hleft.injective

theorem radialU_fderiv_eq_zero_of_time_germ
    {f : (Fin 3 → ℝ) → E4} {u : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f u)
    (hU : f u ∈ domain) {c : ℝ}
    (hclock : (fun v => cosmicTime (f v)) =ᶠ[𝓝 u] fun _ => c) :
    ∀ w, radialU (f u) (fderiv ℝ f u w) = 0 := by
  have hct : DifferentiableAt ℝ cosmicTime (f u) :=
    (cosmicTime_contDiffOn.contDiffAt (isOpen_domain.mem_nhds hU)).differentiableAt (by simp)
  have hcomp := hct.hasFDerivAt.comp u hf.hasFDerivAt
  have hz : HasFDerivAt (fun v => cosmicTime (f v)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) u :=
    (hasFDerivAt_const (𝕜 := ℝ) c u).congr_of_eventuallyEq hclock
  have he := hcomp.unique hz
  intro w
  have hw := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L w) he
  change fderiv ℝ cosmicTime (f u) (fderiv ℝ f u w) = 0 at hw
  rwa [fderiv_cosmicTime hU] at hw

theorem isEmbedding_restrict_of_continuous_retraction
    {X : Type*} [TopologicalSpace X] {D : Set (Fin 3 → ℝ)}
    {f : (Fin 3 → ℝ) → X} {p : X → (Fin 3 → ℝ)}
    (hf : ContinuousOn f D) (hp : Continuous p) (hret : ∀ u ∈ D, p (f u) = u) :
    IsEmbedding (fun u : D => f (u : Fin 3 → ℝ)) := by
  have hcomp : p ∘ D.domRestrict f = Subtype.val :=
    funext fun u => hret u u.property
  apply IsEmbedding.of_comp hf.domRestrict hp
  rw [hcomp]
  exact IsEmbedding.subtypeVal

end SingularityLab.Geometry.RadialWarp.SphereChart
