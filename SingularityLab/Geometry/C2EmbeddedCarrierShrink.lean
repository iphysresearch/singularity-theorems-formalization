import SingularityLab.Geometry.C2HP1970Statement

/-! Exact embedded-carrier charts can be shrunk without changing the carrier they describe. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace C2EmbeddedCarrierChart

variable {d : ℕ} {Z : Set X} {σ : (Fin d → ℝ) → X} {u₀ : Fin d → ℝ}

/-- Every open parameter restriction is still exactly a local piece of the same carrier. -/
theorem exists_ambient_restriction (C : C2EmbeddedCarrierChart Z σ u₀)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hu : u₀ ∈ U)
    (hsub : U ⊆ C.parameterDomain) :
    ∃ O : Set X, IsOpen O ∧ σ u₀ ∈ O ∧ σ '' U = Z ∩ O := by
  let f : C.parameterDomain → X := fun u => σ u
  have hopen : IsOpen ((Subtype.val : C.parameterDomain → (Fin d → ℝ)) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  obtain ⟨V, hV, hpre⟩ := C.embedding.isInducing.isOpen_iff.mp hopen
  refine ⟨C.ambientDomain ∩ V, C.ambientOpen.inter hV, ?_, ?_⟩
  · refine ⟨C.point_mem, ?_⟩
    have h : (⟨u₀, C.base_mem⟩ : C.parameterDomain) ∈ f ⁻¹' V := by
      rw [hpre]
      exact hu
    exact h
  · ext x
    constructor
    · rintro ⟨u, huU, rfl⟩
      have himage : σ u ∈ Z ∩ C.ambientDomain := by
        rw [← C.image_eq]
        exact ⟨u, hsub huU, rfl⟩
      have h : (⟨u, hsub huU⟩ : C.parameterDomain) ∈ f ⁻¹' V := by
        rw [hpre]
        exact huU
      exact ⟨himage.1, himage.2, h⟩
    · rintro ⟨hxZ, hxA, hxV⟩
      have hximage : x ∈ σ '' C.parameterDomain := by
        rw [C.image_eq]
        exact ⟨hxZ, hxA⟩
      obtain ⟨u, huP, hux⟩ := hximage
      have h : (⟨u, huP⟩ : C.parameterDomain) ∈ f ⁻¹' V := by
        change σ u ∈ V
        rwa [hux]
      rw [hpre] at h
      exact ⟨u, h, hux⟩

/-- A prescribed parameter neighborhood admits a closed-ball compact piece and an open
ball parameterizing exactly an ambient-open piece of the original carrier. -/
theorem exists_closedBall_restriction (C : C2EmbeddedCarrierChart Z σ u₀)
    {W : Set (Fin d → ℝ)} (hW : W ∈ 𝓝 u₀) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ C.parameterDomain ∩ W ∧
      ∃ O : Set X, IsOpen O ∧ σ u₀ ∈ O ∧ σ '' Metric.ball u₀ r = Z ∩ O := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (C.parameterOpen.mem_nhds C.base_mem) hW)
  refine ⟨r, hr, hball, ?_⟩
  exact C.exists_ambient_restriction Metric.isOpen_ball (Metric.mem_ball_self hr)
    (fun u hu => (hball (Metric.ball_subset_closedBall hu)).1)

end C2EmbeddedCarrierChart

/-- Regression: a genuine spacelike local surface chart cannot parameterize a singleton.
This is precisely the image condition missing from the legacy compact-carrier input. -/
theorem c2_no_singleton_embedded_surface_chart
    {S : LorentzSpacetimeC2 E X} {σ : (Fin 2 → ℝ) → X}
    {ell : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ}
    (hNormal : SG32Spec.IsNullNormalSurfaceAt S σ ell u₀)
    (C : C2EmbeddedCarrierChart {σ u₀} σ u₀) : False := by
  have heq : SG32Spec.surfRead (E := E) σ u₀ =ᶠ[𝓝 u₀]
      fun _ => chartAt E (σ u₀) (σ u₀) := by
    filter_upwards [C.parameterOpen.mem_nhds C.base_mem] with u hu
    have h : σ u ∈ ({σ u₀} : Set X) ∩ C.ambientDomain := by
      rw [← C.image_eq]
      exact ⟨u, hu, rfl⟩
    have hx := mem_singleton_iff.mp h.1
    simp only [SG32Spec.surfRead, hx]
  have hfd := heq.fderiv_eq (𝕜 := ℝ)
  have hc : fderiv ℝ (fun _ : Fin 2 → ℝ => chartAt E (σ u₀) (σ u₀)) u₀ = 0 :=
    (hasFDerivAt_const (chartAt E (σ u₀) (σ u₀)) u₀).fderiv
  rw [hc] at hfd
  have hne : (fun _ : Fin 2 => (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  have hpositive := hNormal.2.2.2.1 (fun _ => 1) hne
  simp [SG32Spec.surfTan, hfd] at hpositive

end SingularityLab.Geometry
