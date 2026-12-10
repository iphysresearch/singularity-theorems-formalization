import SingularityLab.Geometry.C2SpacelikeEmbeddedLocal

/-!
Pure Lorentzian four-dimensional linear algebra:
a nonzero null vector cannot be orthogonal to a positive three-plane.
The original pure proof is reused, not a smooth-spacetime theorem or cast.
The actual C² wrapper uses the SAME actual preferred-chart metric and tangent
map of the faithful hypersurface. No normal field, curvature or causal hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Set Filter Topology SG32Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem c2_exists_not_perp_spacelike_hyperplane {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] (hF : Module.finrank ℝ F' = 3) (hE : Module.finrank ℝ E = 4)
    {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) (D : F' →L[ℝ] E)
    (hsp : ∀ u, u ≠ 0 → 0 < b (D u) (D u)) {v : E} (hv : b v v = 0) (hv0 : v ≠ 0) :
    ∃ w, b v (D w) ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  apply hv0
  have hinj : Function.Injective D := by
    intro u₁ u₂ h
    by_contra hne
    have := hsp (u₁ - u₂) (sub_ne_zero.2 hne)
    simp [map_sub, h] at this
  set W : Submodule ℝ E := LinearMap.range (D : F' →ₗ[ℝ] E)
  have hW : Module.finrank ℝ W = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj, hF]
  have hvW : v ∉ W := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h => hv0 (by rw [← hu, h]; simp)
    have := hsp u hu0
    simp only [ContinuousLinearMap.coe_coe] at hu
    rw [hu, hv] at this
    exact lt_irrefl _ this
  have hinf : W ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hzW, hzv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hzv
    by_contra hc
    have hc0 : c ≠ 0 := fun h => hc (by simp [h])
    exact hvW (by simpa [hc0] using W.smul_mem c⁻¹ hzW)
  have hsup : W ⊔ Submodule.span ℝ {v} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v})
    rw [hinf, finrank_bot, add_zero, hW, finrank_span_singleton hv0] at h1
    rw [h1, hE]
  refine hb.eq_zero_of_forall fun z => ?_
  have hz : z ∈ W ⊔ Submodule.span ℝ {v} := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  simp only [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe, hno u, hv, mul_zero,
    zero_add]


variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The pure three-plane lemma instantiated in the ACTUAL metric and actual
tangent map of an actual C² spacelike hypersurface at its base. -/
theorem c2_exists_not_perp_spacelike_hypersurface (hdim : Module.finrank ℝ E = 4)
    {σ : (Fin 3 → ℝ) → X} {u₀ : Fin 3 → ℝ}
    (hσ : S.C2SpacelikeHypersurfaceAt σ u₀) {v : E}
    (hnull : gBase S σ u₀ v v = 0) (hne : v ≠ 0) :
    ∃ w : Fin 3 → ℝ, gBase S σ u₀ v (surfTan σ u₀ w) ≠ 0 := by
  let p : X := σ u₀
  have hU : chartAt E p p ∈ (S.met p).U :=
    S.metric_mem_U (chart_mem_atlas E p) (mem_chart_source E p)
  have hb : IsLorentzian (gBase S σ u₀) := (S.met p).lorentz _ hU
  exact c2_exists_not_perp_spacelike_hyperplane
    (F' := Fin 3 → ℝ) (by simp) hdim hb
    (fderiv ℝ (surfRead (E := E) σ u₀) u₀) hσ.2.2 hnull hne

end LorentzSpacetimeC2
end SingularityLab.Geometry
