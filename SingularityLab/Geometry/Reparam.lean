import SingularityLab.Geometry.Curve

/-!
# SG-02 A: affine reparametrisation of geodesics ("timelike geodesics can be normalised")

`IsGeodesic.comp_affine`: `s ↦ γ(λ s + μ)` (`λ ≠ 0`) is a geodesic on the preimage interval, with
velocity `λ γ'`.  `exists_unit_reparam`: a timelike geodesic (`g(γ',γ') < 0` at one, hence every,
parameter) has an affine reparametrisation with `g(γ',γ') = −1` everywhere.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

theorem IsGeodesic.comp_affine {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {l : ℝ}
    (hl : l ≠ 0) (m : ℝ) :
    M.IsGeodesic (fun s => γ (l * s + m)) ((fun s => l * s + m) ⁻¹' I) ∧
      ∀ s ∈ (fun s => l * s + m) ⁻¹' I, deriv (fun s => γ (l * s + m)) s = l • deriv γ (l * s + m) := by
  have haff : ∀ s, HasDerivAt (fun s : ℝ => l * s + m) l s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul l).add_const m
  have hd : ∀ s ∈ (fun s => l * s + m) ⁻¹' I,
      HasDerivAt (fun s => γ (l * s + m)) (l • deriv γ (l * s + m)) s := fun s hs => by
    have := (h.hasDerivAt _ hs).scomp s (haff s)
    simpa [Function.comp_def] using this
  have hopen : IsOpen ((fun s => l * s + m) ⁻¹' I) :=
    h.isOpen.preimage (by fun_prop)
  have hderiv_ev : ∀ s ∈ (fun s => l * s + m) ⁻¹' I, deriv (fun s => γ (l * s + m)) =ᶠ[𝓝 s]
      fun r => l • deriv γ (l * r + m) := fun s hs =>
    Filter.mem_of_superset (hopen.mem_nhds hs) fun r hr => (hd r hr).deriv
  refine ⟨⟨hopen, ?_, ?_, fun s hs => h.mem_U _ hs, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => (hd s hs).deriv⟩
  · have heq : (fun s => l * s + m) ⁻¹' I = (fun r => (r - m) / l) '' I := by
      ext s
      simp only [mem_preimage, mem_image]
      constructor
      · intro hs; exact ⟨l * s + m, hs, by field_simp; ring⟩
      · rintro ⟨r, hr, rfl⟩; convert hr using 1; field_simp; ring
    rw [heq]
    exact h.isPreconnected.image _ (by fun_prop)
  · obtain ⟨r, hr⟩ := h.nonempty
    exact ⟨(r - m) / l, by simp only [mem_preimage]; convert hr using 1; field_simp; ring⟩
  · rw [(hd s hs).deriv]; exact hd s hs
  · rw [(hd s hs).deriv]
    have h2 := ((h.hasDerivAt_deriv _ hs).scomp s (haff s)).const_smul l
    refine (h2.congr_of_eventuallyEq (hderiv_ev s hs)).congr_deriv ?_
    simp only [map_smul, smul_apply, smul_neg, smul_smul]

/-- **Unit normalisation of timelike geodesics.** -/
theorem IsGeodesic.exists_unit_reparam {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (htl : M.g (γ t₀) (deriv γ t₀) (deriv γ t₀) < 0) :
    ∃ l ≠ (0 : ℝ), M.IsGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) ∧
      ∀ s ∈ (fun s => l * s) ⁻¹' I,
        M.g (γ (l * s)) (deriv (fun s => γ (l * s)) s) (deriv (fun s => γ (l * s)) s) = -1 := by
  set c := M.g (γ t₀) (deriv γ t₀) (deriv γ t₀)
  set l := 1 / Real.sqrt (-c)
  have hsq : 0 < Real.sqrt (-c) := Real.sqrt_pos.2 (by linarith)
  have hl : l ≠ 0 := by positivity
  obtain ⟨hg, hd⟩ := h.comp_affine hl 0
  simp only [add_zero] at hg hd
  refine ⟨l, hl, hg, fun s hs => ?_⟩
  rw [hd s hs]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [h.g_velocity_const hs ht₀]
  have : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (by linarith)
  simp only [l]
  field_simp
  linarith

end LorentzMetric

end SingularityLab.Geometry
