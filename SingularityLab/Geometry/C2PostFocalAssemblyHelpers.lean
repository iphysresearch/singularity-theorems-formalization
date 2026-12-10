import SingularityLab.Geometry.C2FixedScaleFocalInput
import SingularityLab.Geometry.C2FiniteTimelikeRepair
import SingularityLab.Geometry.C2CausalSets

/-!
Actual initial-ray orientation, canonical repaired nodes and embedded-carrier consumption.
No final post-focal or HP theorem is asserted here: those still require actual simultaneous
construction of all the finite-cell families. Future orientation is ONE ray's initial value.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec SG35Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- ONE actual initial future null normal suffices for the whole normal ray's orientation
and for a constructed small head in the genuine surface base chart. -/
theorem c2_normal_future_small_head (S : LorentzSpacetimeC2 E X)
    {d : ℕ} {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    (∀ t ∈ normalDom S σ ell u₀,
      vel (E := E) (normalGeo S σ ell u₀) t ≠ 0 ∧
      S.gA (normalGeo S σ ell u₀) (vel (normalGeo S σ ell u₀))
        (vel (normalGeo S σ ell u₀)) t = 0 ∧
      S.IsFutureVecC2 (normalGeo S σ ell u₀ t) (vel (normalGeo S σ ell u₀) t)) ∧
    ∃ τ > 0, τ < t₁ ∧ τ ∈ normalDom S σ ell u₀ ∧
      ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source := by
  obtain ⟨h0D, hp0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hprop := hmax.1.future_causal_of_initial h0D
    (by rw [hv0]; exact hσ.2.2.2.2.2)
    (normalGeo_null S hσ h0D).le (by rw [hp0, hv0]; exact hfut)
  refine ⟨fun t ht => ⟨(hprop t ht).1, normalGeo_null S hσ ht, (hprop t ht).2.2⟩, ?_⟩
  let γ := normalGeo S σ ell u₀
  let I := normalDom S σ ell u₀
  let e := chartAt E (σ u₀)
  have hcont : ContinuousOn γ I := fun t ht => (hmax.1.continuousAt S ht).continuousWithinAt
  have hO : IsOpen (I ∩ γ ⁻¹' e.source) := hcont.isOpen_inter_preimage hmax.1.1 e.open_source
  have hO0 : (0 : ℝ) ∈ I ∩ γ ⁻¹' e.source := by
    refine ⟨h0D, ?_⟩
    change normalGeo S σ ell u₀ 0 ∈ (chartAt E (σ u₀)).source
    rw [hp0]
    exact mem_chart_source E (σ u₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 0 hO0
  let τ : ℝ := min (t₁ / 2) (ε / 2)
  have hτ : 0 < τ := lt_min (half_pos ht₁) (half_pos hε)
  have hτt : τ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁)
  have hτε : τ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hhead : ∀ t ∈ Icc 0 τ, t ∈ I ∧ γ t ∈ e.source := by
    intro t ht
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hτε
  exact ⟨τ, hτ, hτt, (hhead τ ⟨hτ.le, le_rfl⟩).1, fun t ht => (hhead t ht).2⟩

/-- Canonical physical nodes are previous raw-cell RIGHT endpoints, so no recursively
repaired error accumulates. The first node is the first canonical raw-cell left endpoint. -/
noncomputable def c2CanonicalCellNode (C : ℕ → ℝ → ℝ → X) (t : ℕ → ℝ)
    (s : ℝ) (i : ℕ) : X :=
  if i = 0 then C 0 s (t 0) else C (i - 1) s (t i)

noncomputable def c2PreviousCanonicalCell (C : ℕ → ℝ → ℝ → X) (i : ℕ) : ℝ → ℝ → X :=
  if i = 0 then C 0 else C (i - 1)

noncomputable def c2FiniteRepairedCell (C : ℕ → ℝ → ℝ → X)
    (e : ℕ → OpenPartialHomeomorph X E) (t : ℕ → ℝ) (i : ℕ) : ℝ → ℝ → X :=
  c2LinearRepair (e i) (C i)
    (c2JunctionMismatch (e i) (c2PreviousCanonicalCell C i) (C i) (t i))
    (t i) (t (i + 1))

theorem c2_previousCanonicalCell_node (C : ℕ → ℝ → ℝ → X) (t : ℕ → ℝ)
    (s : ℝ) (i : ℕ) :
    c2PreviousCanonicalCell C i s (t i) = c2CanonicalCellNode C t s i := by
  by_cases hi : i = 0 <;> simp [c2PreviousCanonicalCell, c2CanonicalCellNode, hi]

/-- Exact left/right endpoint interface for root's finite Chron consumer. Membership in
the right chart is the actual conclusion of the overlap shrinking lemma. -/
theorem c2_finiteRepairedCell_endpoints (C : ℕ → ℝ → ℝ → X)
    (e : ℕ → OpenPartialHomeomorph X E) (t : ℕ → ℝ) (s : ℝ) (i : ℕ)
    (hti : t i < t (i + 1))
    (hleft : c2CanonicalCellNode C t s i ∈ (e i).source)
    (hright : C i s (t (i + 1)) ∈ (e i).source) :
    c2FiniteRepairedCell C e t i s (t i) = c2CanonicalCellNode C t s i ∧
      c2FiniteRepairedCell C e t i s (t (i + 1)) = c2CanonicalCellNode C t s (i + 1) := by
  have hleft' : c2PreviousCanonicalCell C i s (t i) ∈ (e i).source := by
    rw [c2_previousCanonicalCell_node]
    exact hleft
  refine ⟨(c2LinearRepair_left hti hleft').trans (c2_previousCanonicalCell_node C t s i), ?_⟩
  have hnode : c2CanonicalCellNode C t s (i + 1) = C i s (t (i + 1)) := by
    have hni : i + 1 ≠ 0 := by omega
    have hpred : i + 1 - 1 = i := by omega
    simp only [c2CanonicalCellNode, if_neg hni, hpred]
  exact (c2LinearRepair_right hright).trans hnode.symm

/-- Final carrier consumer, after the constructed finite pieces have yielded actual Chron.
The moved start is in the SAME actual embedded carrier by the exact local image theorem. -/
theorem c2_ifut_of_embedded_varying_chron (S : LorentzSpacetimeC2 E X)
    {d : ℕ} {Z : Set X} {σ : (Fin d → ℝ) → X} {u₀ w : Fin d → ℝ} {y : X}
    (C : C2EmbeddedCarrierChart Z σ u₀)
    (hchron : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → S.C2Chron (σ (u₀ + s • w)) y) :
    y ∈ S.C2IFut Z := by
  have hp : ∀ᶠ s in 𝓝 (0 : ℝ), u₀ + s • w ∈ C.parameterDomain := by
    have hc : ContinuousAt (fun s : ℝ => u₀ + s • w) 0 := by fun_prop
    apply hc.preimage_mem_nhds
    apply C.parameterOpen.mem_nhds
    simpa only [zero_smul, add_zero] using C.base_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hchron.and hp)
  let s : ℝ := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsd : s ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    exact half_lt_self hδ
  obtain ⟨hc, hparam⟩ := hball hsd
  refine ⟨σ (u₀ + s • w), ?_, hc hs.ne'⟩
  have hmem : σ (u₀ + s • w) ∈ Z ∩ C.ambientDomain := by
    rw [← C.image_eq]
    exact mem_image_of_mem σ hparam
  exact hmem.1

end SingularityLab.Geometry
