import SingularityLab.Geometry.C2EmbeddedCarrierShrink
import SingularityLab.Geometry.C2SelectedNullNormalization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A finite-dimensional C² immersion has a C² parameter retraction near its base point.
The retraction is constructed using a linear left inverse and the inverse function theorem. -/
theorem c2_immersion_parameter_retraction {φ : F → E} {u₀ : F}
    (hφ : ContDiffAt ℝ 2 φ u₀) (hinj : Function.Injective (fderiv ℝ φ u₀)) :
    ∃ R : E → F, ContDiffAt ℝ 2 R (φ u₀) ∧ R (φ u₀) = u₀ ∧
      ∀ᶠ u in 𝓝 u₀, R (φ u) = u := by
  classical
  let D := fderiv ℝ φ u₀
  obtain ⟨A₀, hA₀⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let A : E →L[ℝ] F := A₀.toContinuousLinearMap
  have hAD : A.comp D = ContinuousLinearMap.id ℝ F := by
    ext u
    exact congrArg (fun L : F →ₗ[ℝ] F => L u) hA₀
  let f : F → F := fun u => A (φ u)
  have hf : ContDiffAt ℝ 2 f u₀ := A.contDiff.contDiffAt.comp u₀ hφ
  have hfd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u₀ := by
    have h := A.hasFDerivAt.comp u₀ (hφ.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt (A ∘ φ) (A.comp D) u₀ at h
    rw [hAD] at h
    exact h
  let I := hf.localInverse hfd (by norm_num)
  refine ⟨fun x => I (A x), ?_, ?_, ?_⟩
  · exact (hf.to_localInverse hfd (by norm_num)).comp (φ u₀) A.contDiff.contDiffAt
  · exact hf.localInverse_apply_image hfd (by norm_num)
  · exact (hf.hasStrictFDerivAt' hfd (by norm_num)).eventually_left_inverse

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2EmbeddedCarrierChart

variable {d : ℕ} {Z : Set X} {σ τ : (Fin d → ℝ) → X} {u₀ v₀ : Fin d → ℝ}

theorem continuousAt_base (C : C2EmbeddedCarrierChart Z σ u₀) : ContinuousAt σ u₀ := by
  have hc : ContinuousOn σ C.parameterDomain :=
    continuousOn_iff_continuous_domRestrict.mpr C.embedding.continuous
  exact hc.continuousAt (C.parameterOpen.mem_nhds C.base_mem)

/-- Two regular local parameterizations of exactly the same embedded set have an actual C²
change of surface parameters.  No tangent-plane compatibility provider is assumed. -/
theorem exists_contDiff_transition (C : C2EmbeddedCarrierChart Z σ u₀)
    (D : C2EmbeddedCarrierChart Z τ v₀) (read : X → E)
    (hσ : ContDiffAt ℝ 2 (fun u => read (σ u)) u₀)
    (hτ : ContDiffAt ℝ 2 (fun v => read (τ v)) v₀)
    (hinj : Function.Injective (fderiv ℝ (fun u => read (σ u)) u₀))
    (hpoint : σ u₀ = τ v₀) :
    ∃ f : (Fin d → ℝ) → (Fin d → ℝ), ContDiffAt ℝ 2 f v₀ ∧ f v₀ = u₀ ∧
      ∀ᶠ v in 𝓝 v₀, σ (f v) = τ v := by
  obtain ⟨R, hR, hRbase, hRleft⟩ := c2_immersion_parameter_retraction hσ hinj
  obtain ⟨U, hUsub, hUopen, huU⟩ := mem_nhds_iff.mp
    (inter_mem (C.parameterOpen.mem_nhds C.base_mem) hRleft)
  obtain ⟨O, hO, hpO, himage⟩ := C.exists_ambient_restriction hUopen huU
    (fun u hu => (hUsub hu).1)
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun v => R (read (τ v))
  have hRτ : ContDiffAt ℝ 2 R (read (τ v₀)) := by rwa [← hpoint]
  refine ⟨f, hRτ.comp v₀ hτ, ?_, ?_⟩
  · change R (read (τ v₀)) = u₀
    rwa [← hpoint]
  · have hτO : ∀ᶠ v in 𝓝 v₀, τ v ∈ O :=
      D.continuousAt_base.preimage_mem_nhds (hO.mem_nhds (hpoint ▸ hpO))
    filter_upwards [D.parameterOpen.mem_nhds D.base_mem, hτO] with v hv hvO
    have hτZ : τ v ∈ Z := by
      have hmem : τ v ∈ Z ∩ D.ambientDomain := by
        rw [← D.image_eq]
        exact ⟨v, hv, rfl⟩
      exact hmem.1
    obtain ⟨u, hu, hσu⟩ : τ v ∈ σ '' U := by rw [himage]; exact ⟨hτZ, hvO⟩
    have hru : R (read (σ u)) = u := (hUsub hu).2
    change σ (R (read (τ v))) = τ v
    rw [← hσu, hru]

/-- Tangent-range inclusion follows from the constructed parameter transition. -/
theorem tangent_range_subset (C : C2EmbeddedCarrierChart Z σ u₀)
    (D : C2EmbeddedCarrierChart Z τ v₀) (read : X → E)
    (hσ : ContDiffAt ℝ 2 (fun u => read (σ u)) u₀)
    (hτ : ContDiffAt ℝ 2 (fun v => read (τ v)) v₀)
    (hinj : Function.Injective (fderiv ℝ (fun u => read (σ u)) u₀))
    (hpoint : σ u₀ = τ v₀) :
    ∀ w : Fin d → ℝ, ∃ v : Fin d → ℝ,
      fderiv ℝ (fun u => read (τ u)) v₀ w = fderiv ℝ (fun u => read (σ u)) u₀ v := by
  obtain ⟨f, hf, hbase, heq⟩ := C.exists_contDiff_transition D read hσ hτ hinj hpoint
  have hσ' : HasFDerivAt (fun u => read (σ u))
      (fderiv ℝ (fun u => read (σ u)) u₀) (f v₀) := by
    rw [hbase]
    exact (hσ.differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hσ'.comp v₀ (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hread : (fun v => read (σ (f v))) =ᶠ[𝓝 v₀] (fun v => read (τ v)) :=
    heq.mono fun v hv => congrArg read hv
  intro w
  refine ⟨fderiv ℝ f v₀ w, ?_⟩
  have hder : fderiv ℝ (fun v => read (σ (f v))) v₀ =
      (fderiv ℝ (fun u => read (σ u)) u₀).comp (fderiv ℝ f v₀) := hcomp.fderiv
  rw [← hread.fderiv_eq, hder]
  rfl

end C2EmbeddedCarrierChart

namespace LorentzSpacetimeC2

open SG32Spec

variable {S : LorentzSpacetimeC2 E X}

/-- The unit normal fiber is independent of the actual embedded surface parameterization.
The tangent-range equality used here is proved by local parameter retractions, not assumed. -/
theorem C2SelectedFutureNullPair.unitFutureNormalFiber_subset_of_same_carrier
    (P Q : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀)
    (D : C2EmbeddedCarrierChart Z Q.σ Q.u₀)
    (hpoint : P.σ P.u₀ = Q.σ Q.u₀) :
    P.unitFutureNormalFiber ⊆ Q.unitFutureNormalFiber := by
  let read : X → E := chartAt E (P.σ P.u₀)
  have hP : ContDiffAt ℝ 2 (fun u => read (P.σ u)) P.u₀ := P.plus_normal.2.1
  have hQ : ContDiffAt ℝ 2 (fun u => read (Q.σ u)) Q.u₀ := by
    change ContDiffAt ℝ 2 (fun u => chartAt E (P.σ P.u₀) (Q.σ u)) Q.u₀
    rw [hpoint]
    exact Q.plus_normal.2.1
  have hinj : Function.Injective (fderiv ℝ (fun u => read (P.σ u)) P.u₀) :=
    surfTan_injective S P.plus_normal
  have hrange := C.tangent_range_subset D read hP hQ hinj hpoint
  have hg : gBase S P.σ P.u₀ = gBase S Q.σ Q.u₀ := by simp only [gBase, hpoint]
  intro n hn
  rcases hn with ⟨hnorm, hnull, hnormal, hfuture⟩
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · rwa [← hg]
  · intro w
    obtain ⟨v, hv⟩ := hrange w
    have htan : surfTan (E := E) Q.σ Q.u₀ w = surfTan (E := E) P.σ P.u₀ v := by
      change (fderiv ℝ (fun u => chartAt E (Q.σ Q.u₀) (Q.σ u)) Q.u₀) w =
        (fderiv ℝ (fun u => chartAt E (P.σ P.u₀) (P.σ u)) P.u₀) v
      rw [hpoint]
      simpa only [read, hpoint] using hv
    rw [htan, ← hg]
    exact hnormal v
  · simpa only [hpoint] using hfuture

theorem C2SelectedFutureNullPair.unitFutureNormalFiber_eq_of_same_carrier
    (P Q : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀)
    (D : C2EmbeddedCarrierChart Z Q.σ Q.u₀)
    (hpoint : P.σ P.u₀ = Q.σ Q.u₀) :
    P.unitFutureNormalFiber = Q.unitFutureNormalFiber :=
  Subset.antisymm (P.unitFutureNormalFiber_subset_of_same_carrier Q C D hpoint)
    (Q.unitFutureNormalFiber_subset_of_same_carrier P D C hpoint.symm)

/-- Change of embedded surface parameters may interchange the two branches; the actual
unordered pair is unchanged. -/
theorem C2SelectedFutureNullPair.unit_pair_eq_of_same_carrier
    (P Q : C2SelectedFutureNullPair S) {Z : Set X}
    (C : C2EmbeddedCarrierChart Z P.σ P.u₀)
    (D : C2EmbeddedCarrierChart Z Q.σ Q.u₀)
    (hpoint : P.σ P.u₀ = Q.σ Q.u₀) (hdim : Module.finrank ℝ E = 4) :
    ({P.unitPlus, P.unitMinus} : Set E) = {Q.unitPlus, Q.unitMinus} := by
  rw [← P.unitFutureNormalFiber_eq_pair hdim, ← Q.unitFutureNormalFiber_eq_pair hdim]
  exact P.unitFutureNormalFiber_eq_of_same_carrier Q C D hpoint

end LorentzSpacetimeC2

end SingularityLab.Geometry
