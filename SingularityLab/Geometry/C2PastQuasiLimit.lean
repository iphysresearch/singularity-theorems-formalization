import SingularityLab.Geometry.C2UniformChartBall

/-!
Production module: incoming quasi-limits of actual finite piecewise future causal curves.
The real parameter is not reversed
in any causal predicate: every retained segment still runs from its earlier
entry parameter to its later endpoint parameter.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem past_exists_tendsto_in_compact
    {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    (𝒰 : Ultrafilter ι) {f : ι → Y} {K : Set Y} (hK : IsCompact K)
    (h : ∀ᶠ i in 𝒰, f i ∈ K) : ∃ z ∈ K, Tendsto f 𝒰 (𝓝 z) := by
  obtain ⟨z, hz, hle⟩ := hK.ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact h)
  exact ⟨z, hz, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hle⟩

private theorem past_c2Caus_of_causIn {R : Set X} {u v : X}
    (h : S.CausIn R u v) : S.C2Caus u v := by
  rcases h with h | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun _ _ => mem_univ _⟩

/-- One incoming step: select a last entry in each original curve, compactify
its sphere points, then retain the actual future direction from the entry
limit to the current endpoint limit. -/
private theorem past_exists_entry_limit
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {r : ℝ} (hr : r < ri) {ι : Type*} (𝒰 : Ultrafilter ι)
    {c : ι → ℝ → X} {a b t : ι → ℝ} {y : X}
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ t i ∧ t i ≤ b i)
    (hy : Tendsto (fun i => c i (t i)) 𝒰 (𝓝 y))
    (hyO : y ∈ C2ChartBall.OB e p r)
    (hex : ∀ᶠ i in 𝒰,
      ∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) :
    ∃ (t' : ι → ℝ) (z : X), z ∈ C2ChartBall.SB e p r ∧
      Tendsto (fun i => c i (t' i)) 𝒰 (𝓝 z) ∧
      (∀ᶠ i in 𝒰, a i ≤ t' i ∧ t' i < t i ∧
        ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r) ∧
      S.CausIn (chartBallSet e (e p) ro) z y ∧ y ≠ z := by
  classical
  have hyOB : ∀ᶠ i in 𝒰, c i (t i) ∈ C2ChartBall.OB e p r :=
    hy ((C2ChartBall.isOpen_OB e p r).mem_nhds hyO)
  have hentry : ∀ i, ∃ t' : ℝ,
      ((S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) ∧
          c i (t i) ∈ C2ChartBall.OB e p r) →
      a i ≤ t' ∧ t' < t i ∧ c i t' ∈ C2ChartBall.SB e p r ∧
        ∀ u ∈ Icc t' (t i), c i u ∈ C2ChartBall.CB e p r := by
    intro i
    by_cases h :
        (S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (a i) (t i), c i s ∉ C2ChartBall.OB e p r) ∧
          c i (t i) ∈ C2ChartBall.OB e p r
    · obtain ⟨⟨hci, _, htbi⟩, ⟨s, hs, hsO⟩, hO⟩ := h
      have hcont : ContinuousOn (c i) (Icc s (t i)) :=
        hci.continuousOn.mono (Icc_subset_Icc hs.1 htbi)
      obtain ⟨t', ht', hS, hC⟩ :=
        C2ChartBall.last_entry hcmp hr hs.2 hcont hsO hO
      exact ⟨t', fun _ => ⟨hs.1.trans ht'.1, ht'.2, hS, hC⟩⟩
    · exact ⟨t i, fun h' => absurd h' h⟩
  choose t' ht' using hentry
  have hev : ∀ᶠ i in 𝒰, a i ≤ t' i ∧ t' i < t i ∧
      c i (t' i) ∈ C2ChartBall.SB e p r ∧
      ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r := by
    filter_upwards [hc, hex, hyOB] with i h1 h2 h3 using ht' i ⟨h1, h2, h3⟩
  obtain ⟨z, hzS, hz⟩ := past_exists_tendsto_in_compact 𝒰
    (C2ChartBall.isCompact_SB hcmp hr) (hev.mono fun _ h => h.2.2.1)
  have hsegments : ∀ᶠ i in 𝒰,
      S.IsPWFutureCausalC2 (c i) (t' i) (t i) ∧
        ∀ u ∈ Icc (t' i) (t i), c i u ∈ C2ChartBall.CB e p r := by
    filter_upwards [hc, hev] with i hci hevi
    exact ⟨hci.1.restrict hevi.1 hevi.2.1 hci.2.2, hevi.2.2.2⟩
  have hrel := local_causIn_of_segment_tendsto hcmp
    (C2ChartBall.isCompact_CB hcmp hr).isClosed
    (C2ChartBall.CB_sub_inner hcmp hr) hz hy hsegments
  refine ⟨t', z, hzS, hz,
    hev.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩), hrel.2.2, ?_⟩
  intro heq
  exact C2ChartBall.not_mem_OB_of_SB hcmp hr hzS (heq ▸ hyO)

/-- Incoming quasi-limit alternatives for original future causal segments.
The infinite alternative runs backwards through marked parameters, but its
actual causal connections retain their original future orientation. -/
theorem pastQuasiLimit {ι : Type*} (𝒰 : Ultrafilter ι)
    (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i)) {z : X}
    (hz : Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z)) :
    (∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x) ∧ S.C2Caus x z) ∨
    ∃ (y : ℕ → X) (t : ℕ → ι → ℝ) (q : ℕ → X)
      (L : ∀ j, S.C2LocalChart (q j)) (r : ℕ → ℝ),
      y 0 = z ∧ t 0 = b ∧ (∀ j, 0 < r j ∧ r j < (L j).ri) ∧
      (∀ j, Tendsto (fun i => c i (t j i)) 𝒰 (𝓝 (y j))) ∧
      (∀ j, ∀ᶠ i in 𝒰, a i ≤ t (j + 1) i ∧ t (j + 1) i < t j i ∧
        t j i ≤ b i ∧
        ∀ s ∈ Icc (t (j + 1) i) (t j i), c i s ∈ (L j).CB (r j)) ∧
      (∀ j, y j ∈ (L j).CB (r j) ∧ y (j + 1) ∈ (L j).SB (r j) ∧
        S.CausIn (chartBallSet (L j).e ((L j).e (q j)) (L j).ro)
          (y (j + 1)) (y j) ∧ y j ≠ y (j + 1)) ∧
      (∀ j, S.C2Caus (y j) z) ∧ ¬ ∃ p, Tendsto y atTop (𝓝 p) := by
  classical
  obtain ⟨q₀, L₀, r₀, hL, hW⟩ := S.exists_uniform_charts
  let Inv : X × (ι → ℝ) → Prop := fun st =>
    Tendsto (fun i => c i (st.2 i)) 𝒰 (𝓝 st.1) ∧
    (∀ᶠ i in 𝒰, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      a i ≤ st.2 i ∧ st.2 i ≤ b i) ∧ S.C2Caus st.1 z
  let Stay : X × (ι → ℝ) → Prop := fun st =>
    ∀ᶠ i in 𝒰, ∀ s ∈ Icc (a i) (st.2 i), c i s ∈ (L₀ st.1).OB (r₀ st.1)
  let Step : X × (ι → ℝ) → X × (ι → ℝ) → Prop := fun st st' =>
    st'.1 ∈ (L₀ st.1).SB (r₀ st.1) ∧
    st.1 ∈ (L₀ st.1).CB (r₀ st.1) ∧
    S.CausIn (chartBallSet (L₀ st.1).e ((L₀ st.1).e (q₀ st.1)) (L₀ st.1).ro)
      st'.1 st.1 ∧ st.1 ≠ st'.1 ∧
    ∀ᶠ i in 𝒰, a i ≤ st'.2 i ∧ st'.2 i < st.2 i ∧
      ∀ s ∈ Icc (st'.2 i) (st.2 i), c i s ∈ (L₀ st.1).CB (r₀ st.1)
  have hfinal : ∀ st, Inv st → Stay st →
      ∃ x, Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x) ∧ S.C2Caus x z := by
    rintro ⟨y, t⟩ ⟨hy, hb, hyz⟩ hst
    simp only at hy hb hyz hst
    have hr := (hL y).2.1
    have hev : ∀ᶠ i in 𝒰,
        c i (a i) ∈ (L₀ y).CB (r₀ y) ∧ c i (t i) ∈ (L₀ y).CB (r₀ y) ∧
        S.CausIn (chartBallSet (L₀ y).e ((L₀ y).e (q₀ y)) (L₀ y).ro)
          (c i (a i)) (c i (t i)) := by
      filter_upwards [hb, hst] with i hbi hsi
      obtain ⟨hci, hati, htbi⟩ := hbi
      have haC : c i (a i) ∈ (L₀ y).CB (r₀ y) :=
        C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y)
          (hsi _ ⟨le_rfl, hati⟩)
      have htC : c i (t i) ∈ (L₀ y).CB (r₀ y) :=
        C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y)
          (hsi _ ⟨hati, le_rfl⟩)
      refine ⟨haC, htC, ?_⟩
      rcases eq_or_lt_of_le hati with heq | hlt
      · exact Or.inl (congrArg (c i) heq)
      · refine Or.inr ⟨c i, a i, t i, hci.restrict le_rfl hlt htbi,
          rfl, rfl, fun s hs => ?_⟩
        exact C2ChartBall.CB_sub_outer (L₀ y).hcmp hr
          (C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y) (hsi s hs))
    obtain ⟨x, _, hx⟩ := past_exists_tendsto_in_compact 𝒰
      (C2ChartBall.isCompact_CB (L₀ y).hcmp hr) (hev.mono fun _ h => h.1)
    have hrel := local_causIn_of_tendsto (L₀ y).hcmp
      (C2ChartBall.isCompact_CB (L₀ y).hcmp hr).isClosed
      (C2ChartBall.CB_sub_inner (L₀ y).hcmp hr) hx hy hev
    exact ⟨x, hx, (past_c2Caus_of_causIn hrel.2.2).trans hyz⟩
  have hstep : ∀ st, Inv st → ¬ Stay st → ∃ st', Step st st' ∧ Inv st' := by
    rintro ⟨y, t⟩ ⟨hy, hb, hyz⟩ hst
    simp only at hy hb hyz hst
    have hr := (hL y).2.1
    have hex : ∀ᶠ i in 𝒰,
        ∃ s ∈ Icc (a i) (t i), c i s ∉ (L₀ y).OB (r₀ y) := by
      have hnot := (𝒰.mem_or_compl_mem
        {i | ∀ s ∈ Icc (a i) (t i), c i s ∈ (L₀ y).OB (r₀ y)}).resolve_left hst
      filter_upwards [hnot] with i hi
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hi
      obtain ⟨s, hs, hsn⟩ := hi
      exact ⟨s, hs, hsn⟩
    obtain ⟨t', y', hy'S, hy', hev, hyrel, hne⟩ :=
      past_exists_entry_limit (L₀ y).hcmp hr 𝒰 hb hy (hL y).2.2 hex
    have hyC : y ∈ (L₀ y).CB (r₀ y) :=
      C2ChartBall.OB_sub_CB (L₀ y).e (q₀ y) (r₀ y) (hL y).2.2
    refine ⟨(y', t'), ⟨hy'S, hyC, hyrel, hne, hev⟩, hy', ?_, ?_⟩
    · filter_upwards [hb, hev] with i hbi hevi
      exact ⟨hbi.1, hevi.1, hevi.2.1.le.trans hbi.2.2⟩
    · exact (past_c2Caus_of_causIn hyrel).trans hyz
  by_cases hfin : ∃ st, Inv st ∧ Stay st
  · obtain ⟨st, h1, h2⟩ := hfin
    exact Or.inl (hfinal st h1 h2)
  push Not at hfin
  right
  have hnext : ∀ st, ∃ st', Inv st → Step st st' ∧ Inv st' := fun st => by
    by_cases h : Inv st
    · obtain ⟨st', h'⟩ := hstep st h (hfin st h)
      exact ⟨st', fun _ => h'⟩
    · exact ⟨st, fun h' => absurd h' h⟩
  choose N hN using hnext
  let sq : ℕ → X × (ι → ℝ) := fun j =>
    Nat.rec (motive := fun _ => X × (ι → ℝ)) (z, b) (fun _ st => N st) j
  have hinv : ∀ j, Inv (sq j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hz, ?_, Or.inl rfl⟩
      filter_upwards [hc] with i hi
      exact ⟨hi, (hi.lt (fun _ _ _ hσ => hσ.1)).le, le_rfl⟩
    | succ j ih => exact (hN (sq j) ih).2
  have hS : ∀ j, Step (sq j) (sq (j + 1)) := fun j => (hN (sq j) (hinv j)).1
  refine ⟨fun j => (sq j).1, fun j => (sq j).2,
    fun j => q₀ (sq j).1, fun j => L₀ (sq j).1, fun j => r₀ (sq j).1,
    rfl, rfl, fun j => ⟨(hL _).1, (hL _).2.1⟩,
    fun j => (hinv j).1, fun j => ?_, fun j => ?_,
    fun j => (hinv j).2.2, ?_⟩
  · filter_upwards [(hinv j).2.1, (hS j).2.2.2.2] with i h1 h2
    exact ⟨h2.1, h2.2.1, h1.2.2, h2.2.2⟩
  · exact ⟨(hS j).2.1, (hS j).1, (hS j).2.2.1, (hS j).2.2.2.1⟩
  · rintro ⟨p, hp⟩
    obtain ⟨W, hW', hWsub⟩ := hW p
    have h1 : ∀ᶠ j in atTop, (sq j).1 ∈ W := hp hW'
    have h2 : ∀ᶠ j in atTop, (sq (j + 1)).1 ∈ W :=
      (tendsto_add_atTop_iff_nat 1).2 hp hW'
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact (L₀ (sq j).1).not_mem_OB_of_SB (hL _).2.1 (hS j).1
      (hWsub _ hj1 hj2)

end LorentzSpacetimeC2
end SingularityLab.Geometry
