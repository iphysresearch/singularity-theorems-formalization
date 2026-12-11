import SingularityLab.Geometry.NullGenerator

/-!
# SG-04 B: compactness of a horismos from uniform exits

`isCompact_EFut_of_exits`: let `B` be compact and suppose every point of `E⁺(B) \ B` lies on one
of finitely many continuous families of future causal curves `Φ i n` (`n ∈ N i`, `N i` compact)
starting on `B`, each of which eventually enters `I⁺(B)`.  Then `E⁺(B)` is compact.

Proof: by openness of `I⁺(B)` and continuity, each exit persists on a neighbourhood of the
parameter; a finite subcover gives a uniform exit time `T`, after which every family point is in
`I⁺(B)` (push-up along the causal curve).  Hence `E⁺(B) ⊆ K := B ∪ ⋃ Φ(N × [0,T])`, which is compact,
and `E⁺(B) = K \ I⁺(B)` because `K ⊆ J⁺(B)`.  No continuity of exit times (e.g. of focal or
conjugate parameters) is used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-- **Compactness of `E⁺(B)` from uniform exits.** -/
theorem isCompact_EFut_of_exits {B : Set X} (hB : IsCompact B) {ι P : Type*} [Fintype ι]
    [TopologicalSpace P] {N : ι → Set P} (hN : ∀ i, IsCompact (N i)) (Φ : ι → P → ℝ → X)
    (hcont : ∀ i, ∀ n ∈ N i, ∀ t, 0 ≤ t → ContinuousAt (fun q : P × ℝ => Φ i q.1 q.2) (n, t))
    (hmono : ∀ i, ∀ n ∈ N i, ∀ s t, 0 ≤ s → s ≤ t → S.Caus (Φ i n s) (Φ i n t))
    (hstart : ∀ i, ∀ n ∈ N i, Φ i n 0 ∈ B)
    (hexit : ∀ i, ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ Φ i n t ∈ S.IFut B)
    (hcov : ∀ q ∈ S.EFut B, q ∈ B ∨ ∃ i, ∃ n ∈ N i, ∃ t, 0 ≤ t ∧ Φ i n t = q) :
    IsCompact (S.EFut B) := by
  classical
  -- local persistence of an exit
  have hloc : ∀ i, ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ ∃ U ∈ 𝓝 n, ∀ n' ∈ U, Φ i n' t ∈ S.IFut B := by
    intro i n hn
    obtain ⟨t, ht0, htI⟩ := hexit i n hn
    have hpre : (fun q : P × ℝ => Φ i q.1 q.2) ⁻¹' S.IFut B ∈ 𝓝 (n, t) :=
      (hcont i n hn t ht0).preimage_mem_nhds ((S.isOpen_IFut B).mem_nhds htI)
    have hsl : ContinuousAt (fun n' : P => (n', t)) n :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ⟨t, ht0, _, hsl.preimage_mem_nhds hpre, fun n' hn' => hn'⟩
  have hunif : ∀ i, ∃ T : ℝ, 0 ≤ T ∧ ∀ n ∈ N i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ Φ i n t ∈ S.IFut B := by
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
  have hbeyond : ∀ i, ∀ n ∈ N i, ∀ t, T₀ ≤ t → Φ i n t ∈ S.IFut B := by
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
  have hKJ : K ⊆ S.JFut B := by
    rintro q (hq | hq)
    · exact S.subset_JFut B hq
    · simp only [mem_iUnion, mem_image] at hq
      obtain ⟨i, ⟨n, t⟩, ⟨hn, ht⟩, rfl⟩ := hq
      exact ⟨_, hstart i n hn, hmono i n hn 0 t le_rfl ht.1⟩
  have heq : S.EFut B = K \ S.IFut B := by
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
  exact hK.diff (S.isOpen_IFut B)

end LorentzSpacetime

end SingularityLab.Geometry
