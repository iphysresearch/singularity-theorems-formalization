import SingularityLab.Geometry.C2CausalSets

/-!
Compactness of ACTUAL C2 horismos from explicit
actual continuous causal families and their proved exits/coverage. This is a
conditional intermediate theorem, not an uninstantiated final provider. The
point-cone consumer will derive EVERY displayed hypothesis from actual geometry.
No smooth spacetime theorem or cast is invoked.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- **Compactness of `E⁺(B)` from uniform exits.** -/
theorem c2_isCompact_EFut_of_exits {B : Set X} (hB : IsCompact B) {ι P : Type*} [Fintype ι]
    [TopologicalSpace P] {N : ι → Set P} (hN : ∀ i, IsCompact (N i)) (Φ : ι → P → ℝ → X)
    (hcont : ∀ i, ∀ n ∈ N i, ∀ t, 0 ≤ t → ContinuousAt (fun q : P × ℝ => Φ i q.1 q.2) (n, t))
    (hmono : ∀ i, ∀ n ∈ N i, ∀ s t, 0 ≤ s → s ≤ t → S.C2Caus (Φ i n s) (Φ i n t))
    (hstart : ∀ i, ∀ n ∈ N i, Φ i n 0 ∈ B)
    (hexit : ∀ i, ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ Φ i n t ∈ S.C2IFut B)
    (hcov : ∀ q ∈ S.C2EFut B, q ∈ B ∨ ∃ i, ∃ n ∈ N i, ∃ t, 0 ≤ t ∧ Φ i n t = q) :
    IsCompact (S.C2EFut B) := by
  classical
  -- local persistence of an exit
  have hloc : ∀ i, ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ ∃ U ∈ 𝓝 n, ∀ n' ∈ U, Φ i n' t ∈ S.C2IFut B := by
    intro i n hn
    obtain ⟨t, ht0, htI⟩ := hexit i n hn
    have hpre : (fun q : P × ℝ => Φ i q.1 q.2) ⁻¹' S.C2IFut B ∈ 𝓝 (n, t) :=
      (hcont i n hn t ht0).preimage_mem_nhds ((S.isOpen_c2IFut B).mem_nhds htI)
    have hsl : ContinuousAt (fun n' : P => (n', t)) n :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ⟨t, ht0, _, hsl.preimage_mem_nhds hpre, fun n' hn' => hn'⟩
  have hunif : ∀ i, ∃ T : ℝ, 0 ≤ T ∧ ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ Φ i n t ∈ S.C2IFut B := by
    intro i
    choose! τ hτ0 U hU hUI using hloc i
    obtain ⟨F, hFN, hcovF⟩ := (hN i).elim_nhds_subcover U hU
    refine ⟨∑ m ∈ F, τ m, Finset.sum_nonneg fun m hm => hτ0 m (hFN m hm), fun n hn => ?_⟩
    have := hcovF hn
    simp only [mem_iUnion] at this
    obtain ⟨m, hm, hnm⟩ := this
    refine ⟨τ m, hτ0 m (hFN m hm), ?_, hUI m (hFN m hm) n hnm⟩
    exact Finset.single_le_sum (f := τ) (fun m' hm' => hτ0 m' (hFN m' hm')) hm
  choose T hT0 hT using hunif
  set T₀ : ℝ := ∑ i, T i
  have hTle : ∀ i, T i ≤ T₀ := fun i =>
    Finset.single_le_sum (f := T) (fun j _ => hT0 j) (Finset.mem_univ i)
  -- beyond `T₀` every family point is in `I⁺(B)`
  have hbeyond : ∀ i, ∀ n ∈ N i, ∀ t, T₀ ≤ t → Φ i n t ∈ S.C2IFut B := by
    intro i n hn t ht
    obtain ⟨t₁, ht₁0, ht₁T, ht₁I⟩ := hT i n hn
    obtain ⟨x, hx, hxc⟩ := ht₁I
    exact ⟨x, hx, hxc.trans_caus (hmono i n hn t₁ t ht₁0 (ht₁T.trans ((hTle i).trans ht)))⟩
  -- the compact envelope
  set K : Set X := B ∪ ⋃ i, (fun q : P × ℝ => Φ i q.1 q.2) '' (N i ×ˢ Icc 0 T₀)
  have hK : IsCompact K := by
    refine hB.union (isCompact_iUnion fun i => ?_)
    refine ((hN i).prod isCompact_Icc).image_of_continuousOn fun q hq => ?_
    exact (hcont i q.1 hq.1 q.2 hq.2.1).continuousWithinAt
  have hKJ : K ⊆ S.C2JFut B := by
    rintro q (hq | hq)
    · exact S.subset_c2JFut B hq
    · simp only [mem_iUnion, mem_image] at hq
      obtain ⟨i, ⟨n, t⟩, ⟨hn, ht⟩, rfl⟩ := hq
      exact ⟨_, hstart i n hn, hmono i n hn 0 t le_rfl ht.1⟩
  have heq : S.C2EFut B = K \ S.C2IFut B := by
    ext q
    constructor
    · intro hq
      refine ⟨?_, hq.2⟩
      rcases hcov q hq with hqB | ⟨i, n, hn, t, ht0, rfl⟩
      · exact Or.inl hqB
      · refine Or.inr (mem_iUnion.2 ⟨i, ⟨(n, t), ⟨hn, ht0, ?_⟩, rfl⟩⟩)
        by_contra hlt
        exact hq.2 (hbeyond i n hn t (le_of_lt (not_le.1 hlt)))
    · rintro ⟨hqK, hqI⟩
      exact ⟨hKJ hqK, hqI⟩
  rw [heq]
  exact hK.diff (S.isOpen_c2IFut B)


end LorentzSpacetimeC2
end SingularityLab.Geometry
