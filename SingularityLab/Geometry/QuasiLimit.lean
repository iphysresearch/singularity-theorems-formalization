import SingularityLab.Geometry.CausalRay

/-!
# SG-03 C2: quasi-limits of causal curves, generators of `∂J⁺(A)`

This is the compactness route replacing a general limit-curve theorem (contract §3.1).

* `quasiLimit`: for an ultrafilter-indexed family of causal curves whose initial points converge
  to `x`, either the end points converge to a point of `J⁺(x)`, or there is an infinite chain of
  vertices `y 0 = x, y 1, …` such that consecutive vertices lie in one compact chart ball of a
  local causal chart and are locally causally related, every vertex is the limit of points of the
  curves (in parameter order), the curve segments between these points lie in the chart balls,
  consecutive vertices are distinct and the vertex sequence has **no limit** (locally uniform
  chart balls).
* `exists_generator`: for closed `A` and `z ∈ closure J⁺(A) \ J⁺(A)` there is a
  past-inextendible causal curve ending at `z` inside `closure J⁺(A)` (a past "generator" in
  the weak sense only: it is **not** shown to be a null geodesic; HP's (2.5)/(2.6) null
  generators are not formalised).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Ultrafilter limits inside compact sets. -/
theorem exists_tendsto_of_eventually_mem {α : Type*} [TopologicalSpace α] {ι : Type*}
    (𝒰 : Ultrafilter ι) {f : ι → α} {K : Set α} (hK : IsCompact K) (h : ∀ᶠ i in 𝒰, f i ∈ K) :
    ∃ z ∈ K, Tendsto f 𝒰 (𝓝 z) := by
  obtain ⟨z, hz, hle⟩ := hK.ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact h)
  exact ⟨z, hz, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hle⟩

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

theorem IsCausalCurve.caus_of_mem {c : ℝ → X} {a b s t : ℝ} (h : S.IsCausalCurve c a b)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : S.Caus (c s) (c t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact Caus.refl _
  · exact Or.inr ⟨c, s, t, h.restrict hs hlt ht, rfl, rfl⟩

namespace LCChart

variable {p : X} (L : S.LCChart p)

/-- Local relation and length bound along a curve segment inside the chart region. -/
theorem rel_of_segment {c : ℝ → X} {a b s t : ℝ} (hc : S.IsCausalCurve c a b) (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) (hR : ∀ u ∈ Icc s t, c u ∈ L.R) :
    L.Rel (c s) (c t) ∧ S.properTime c s t ≤ radRho L.D (L.e (c s)) (L.e (c t)) := by
  have hsR : c s ∈ L.R := hR s ⟨le_rfl, hst⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · refine ⟨L.rel_self hsR, ?_⟩
    simp only [properTime_eq_ptInt, intervalIntegral.integral_same]
    exact Real.sqrt_nonneg _
  · obtain ⟨hrel, -, hlen⟩ := L.causal_curve hsR (hc.restrict has hlt htb) hR (L.rel_self hsR)
    rw [L.radRho_self hsR, sub_zero] at hlen
    exact ⟨hrel, hlen⟩

/-- Limits of locally related points in a compact chart ball. -/
theorem rel_of_tendsto {ρ : ℝ} (hρ : ρ < L.D.r) {ι : Type*} {F : Filter ι} [F.NeBot]
    {u v : ι → X} {y z : X} (hu : Tendsto u F (𝓝 y)) (hv : Tendsto v F (𝓝 z))
    (h : ∀ᶠ i in F, u i ∈ L.CB ρ ∧ v i ∈ L.CB ρ ∧ L.Rel (u i) (v i)) :
    y ∈ L.CB ρ ∧ z ∈ L.CB ρ ∧ L.Rel y z :=
  (L.isClosed_rel (L.isCompact_CB hρ).isClosed (L.CB_sub_R hρ)).mem_of_tendsto
    (hu.prodMk_nhds hv) h

end LCChart

/-- **Quasi-limit of causal curves.** -/
theorem quasiLimit {ι : Type*} (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ)
    (hc : ∀ᶠ i in 𝒰, S.IsCausalCurve (c i) (a i) (b i)) {x : X}
    (hx : Tendsto (fun i => c i (a i)) 𝒰 (𝓝 x)) :
    (∃ z, Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z) ∧ S.Caus x z) ∨
    ∃ (y : ℕ → X) (t : ℕ → ι → ℝ) (q : ℕ → X) (L : ∀ j, S.LCChart (q j)) (ρ : ℕ → ℝ),
      y 0 = x ∧ t 0 = a ∧ (∀ j, ρ j < (L j).D.r) ∧
      (∀ j, Tendsto (fun i => c i (t j i)) 𝒰 (𝓝 (y j))) ∧
      (∀ j, ∀ᶠ i in 𝒰, a i ≤ t j i ∧ t j i < t (j + 1) i ∧ t (j + 1) i ≤ b i ∧
        ∀ s ∈ Icc (t j i) (t (j + 1) i), c i s ∈ (L j).CB (ρ j)) ∧
      (∀ j, y j ∈ (L j).CB (ρ j) ∧ y (j + 1) ∈ (L j).CB (ρ j) ∧ (L j).Rel (y j) (y (j + 1)) ∧
        y j ≠ y (j + 1)) ∧
      (∀ j, S.Caus x (y j)) ∧ ¬ ∃ p, Tendsto y atTop (𝓝 p) := by
  classical
  obtain ⟨q₀, L₀, ρ₀, hL, hW⟩ := S.exists_uniform_charts
  let Inv : X × (ι → ℝ) → Prop := fun st => Tendsto (fun i => c i (st.2 i)) 𝒰 (𝓝 st.1) ∧
    (∀ᶠ i in 𝒰, S.IsCausalCurve (c i) (a i) (b i) ∧ a i ≤ st.2 i ∧ st.2 i ≤ b i) ∧
    S.Caus x st.1
  let Stay : X × (ι → ℝ) → Prop := fun st =>
    ∀ᶠ i in 𝒰, ∀ s ∈ Icc (st.2 i) (b i), c i s ∈ (L₀ st.1).OB (ρ₀ st.1)
  let Step : X × (ι → ℝ) → X × (ι → ℝ) → Prop := fun st st' =>
    st'.1 ∈ (L₀ st.1).SB (ρ₀ st.1) ∧ st.1 ∈ (L₀ st.1).CB (ρ₀ st.1) ∧
    (L₀ st.1).Rel st.1 st'.1 ∧
    ∀ᶠ i in 𝒰, st.2 i < st'.2 i ∧ st'.2 i ≤ b i ∧
      ∀ s ∈ Icc (st.2 i) (st'.2 i), c i s ∈ (L₀ st.1).CB (ρ₀ st.1)
  have hfinal : ∀ st, Inv st → Stay st →
      ∃ z, Tendsto (fun i => c i (b i)) 𝒰 (𝓝 z) ∧ S.Caus x z := by
    rintro ⟨y, t⟩ ⟨hy, hb, hxy⟩ hst
    simp only at hy hb hxy hst
    have hρ := (hL y).2.1
    have hyOB : ∀ᶠ i in 𝒰, c i (t i) ∈ (L₀ y).OB (ρ₀ y) :=
      hy (((L₀ y).isOpen_OB _).mem_nhds (hL y).2.2)
    have hev : ∀ᶠ i in 𝒰, c i (t i) ∈ (L₀ y).CB (ρ₀ y) ∧ c i (b i) ∈ (L₀ y).CB (ρ₀ y) ∧
        (L₀ y).Rel (c i (t i)) (c i (b i)) := by
      filter_upwards [hb, hst, hyOB] with i hbi hsi hoi
      obtain ⟨hci, hai, hbi⟩ := hbi
      have hR : ∀ u ∈ Icc (t i) (b i), c i u ∈ (L₀ y).R := fun u hu =>
        (L₀ y).CB_sub_R hρ ((L₀ y).OB_sub_CB _ (hsi u hu))
      exact ⟨(L₀ y).OB_sub_CB _ hoi, (L₀ y).OB_sub_CB _ (hsi _ ⟨hbi, le_rfl⟩),
        ((L₀ y).rel_of_segment hci hai hbi le_rfl hR).1⟩
    obtain ⟨z, -, hz⟩ := exists_tendsto_of_eventually_mem 𝒰 ((L₀ y).isCompact_CB hρ)
      (hev.mono fun i h => h.2.1)
    obtain ⟨hyC, hzC, hrel⟩ := (L₀ y).rel_of_tendsto hρ hy hz hev
    exact ⟨z, hz, hxy.trans ((L₀ y).caus_of_rel ((L₀ y).CB_sub_R hρ hyC)
      ((L₀ y).CB_sub_R hρ hzC) hrel)⟩
  have hstep : ∀ st, Inv st → ¬ Stay st → ∃ st', Step st st' ∧ Inv st' := by
    rintro ⟨y, t⟩ ⟨hy, hb, hxy⟩ hst
    simp only at hy hb hxy hst
    have hρ := (hL y).2.1
    have hex : ∀ᶠ i in 𝒰, ∃ s ∈ Icc (t i) (b i), c i s ∉ (L₀ y).OB (ρ₀ y) := by
      have := (𝒰.mem_or_compl_mem {i | ∀ s ∈ Icc (t i) (b i), c i s ∈ (L₀ y).OB (ρ₀ y)}).resolve_left
        hst
      filter_upwards [this] with i hi
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hi
      obtain ⟨s, hs, hsn⟩ := hi
      exact ⟨s, hs, hsn⟩
    have hyOB : ∀ᶠ i in 𝒰, c i (t i) ∈ (L₀ y).OB (ρ₀ y) :=
      hy (((L₀ y).isOpen_OB _).mem_nhds (hL y).2.2)
    have hexit : ∀ i, ∃ t' : ℝ, ((S.IsCausalCurve (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
        (∃ s ∈ Icc (t i) (b i), c i s ∉ (L₀ y).OB (ρ₀ y)) ∧ c i (t i) ∈ (L₀ y).OB (ρ₀ y)) →
        t i < t' ∧ t' ≤ b i ∧ c i t' ∈ (L₀ y).SB (ρ₀ y) ∧
          ∀ u ∈ Icc (t i) t', c i u ∈ (L₀ y).CB (ρ₀ y) := by
      intro i
      by_cases h : (S.IsCausalCurve (c i) (a i) (b i) ∧ a i ≤ t i ∧ t i ≤ b i) ∧
          (∃ s ∈ Icc (t i) (b i), c i s ∉ (L₀ y).OB (ρ₀ y)) ∧ c i (t i) ∈ (L₀ y).OB (ρ₀ y)
      · obtain ⟨⟨hci, hai, -⟩, ⟨s, hs, hsO⟩, hO⟩ := h
        have hcont : ContinuousOn (c i) (Icc (t i) s) :=
          hci.continuousOn.mono (Icc_subset_Icc hai hs.2)
        obtain ⟨t', ht', hS, hC⟩ := (L₀ y).first_exit hρ hs.1 hcont hO hsO
        exact ⟨t', fun _ => ⟨ht'.1, ht'.2.trans hs.2, hS, hC⟩⟩
      · exact ⟨t i, fun h' => absurd h' h⟩
    choose t' ht' using hexit
    have hev : ∀ᶠ i in 𝒰, t i < t' i ∧ t' i ≤ b i ∧ c i (t' i) ∈ (L₀ y).SB (ρ₀ y) ∧
        ∀ u ∈ Icc (t i) (t' i), c i u ∈ (L₀ y).CB (ρ₀ y) := by
      filter_upwards [hb, hex, hyOB] with i h1 h2 h3 using ht' i ⟨h1, h2, h3⟩
    obtain ⟨y', hy'S, hy'⟩ := exists_tendsto_of_eventually_mem 𝒰 ((L₀ y).isCompact_SB hρ)
      (hev.mono fun i h => h.2.2.1)
    have hrel_ev : ∀ᶠ i in 𝒰, c i (t i) ∈ (L₀ y).CB (ρ₀ y) ∧ c i (t' i) ∈ (L₀ y).CB (ρ₀ y) ∧
        (L₀ y).Rel (c i (t i)) (c i (t' i)) := by
      filter_upwards [hb, hev] with i hbi hevi
      obtain ⟨hci, hai, -⟩ := hbi
      obtain ⟨h1, h2, -, h4⟩ := hevi
      exact ⟨h4 _ ⟨le_rfl, h1.le⟩, h4 _ ⟨h1.le, le_rfl⟩,
        ((L₀ y).rel_of_segment hci hai h1.le h2 fun u hu => (L₀ y).CB_sub_R hρ (h4 u hu)).1⟩
    obtain ⟨hyC, hy'C, hrel⟩ := (L₀ y).rel_of_tendsto hρ hy hy' hrel_ev
    refine ⟨(y', t'), ⟨hy'S, hyC, hrel, hev.mono fun i h => ⟨h.1, h.2.1, h.2.2.2⟩⟩, hy', ?_, ?_⟩
    · filter_upwards [hb, hev] with i hbi hevi
      exact ⟨hbi.1, hbi.2.1.trans hevi.1.le, hevi.2.1⟩
    · exact hxy.trans ((L₀ y).caus_of_rel ((L₀ y).CB_sub_R hρ hyC) ((L₀ y).CB_sub_R hρ hy'C) hrel)
  by_cases hfin : ∃ st, Inv st ∧ Stay st
  · obtain ⟨st, h1, h2⟩ := hfin; exact Or.inl (hfinal st h1 h2)
  push Not at hfin
  right
  have hnext : ∀ st, ∃ st', Inv st → Step st st' ∧ Inv st' := fun st => by
    by_cases h : Inv st
    · obtain ⟨st', h'⟩ := hstep st h (hfin st h); exact ⟨st', fun _ => h'⟩
    · exact ⟨st, fun h' => absurd h' h⟩
  choose N hN using hnext
  let sq : ℕ → X × (ι → ℝ) := fun j => Nat.rec (motive := fun _ => X × (ι → ℝ)) (x, a)
    (fun _ st => N st) j
  have hinv : ∀ j, Inv (sq j) := by
    intro j
    induction j with
    | zero => exact ⟨hx, hc.mono fun i hi => ⟨hi, le_rfl, hi.lt.le⟩, Caus.refl x⟩
    | succ j ih => exact (hN (sq j) ih).2
  have hS : ∀ j, Step (sq j) (sq (j + 1)) := fun j => (hN (sq j) (hinv j)).1
  refine ⟨fun j => (sq j).1, fun j => (sq j).2, fun j => q₀ (sq j).1, fun j => L₀ (sq j).1,
    fun j => ρ₀ (sq j).1, rfl, rfl, fun j => (hL _).2.1, fun j => (hinv j).1, fun j => ?_,
    fun j => ?_, fun j => (hinv j).2.2, ?_⟩
  · filter_upwards [(hinv j).2.1, (hS j).2.2.2] with i h1 h2
    exact ⟨h1.2.1, h2.1, h2.2.1, h2.2.2⟩
  · obtain ⟨hS1, hC, hrel, -⟩ := hS j
    refine ⟨hC, (L₀ _).SB_sub_CB _ hS1, hrel, fun h => ?_⟩
    have := (L₀ (sq j).1).not_mem_OB_of_SB (hL _).2.1 hS1
    have h' : (sq (j + 1)).1 = (sq j).1 := h.symm
    rw [h'] at this; exact this (hL _).2.2
  · rintro ⟨p, hp⟩
    obtain ⟨W, hW', hWsub⟩ := hW p
    have h1 : ∀ᶠ j in atTop, (sq j).1 ∈ W := hp hW'
    have h2 : ∀ᶠ j in atTop, (sq (j + 1)).1 ∈ W := (tendsto_add_atTop_iff_nat 1).2 hp hW'
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    exact (L₀ (sq j).1).not_mem_OB_of_SB (hL _).2.1 (hS j).1 (hWsub _ hj1 hj2)

/-! ### Generators of `∂J⁺(A)` -/

theorem mem_closure_JFut_of_caus {A : Set X} {y w : X} (hy : y ∈ closure (S.JFut A))
    (h : S.Caus y w) : w ∈ closure (S.JFut A) := by
  rw [mem_closure_iff_nhds] at hy ⊢
  intro W hW
  obtain ⟨w', hw'W, hw'⟩ := S.exists_chron_near w W hW
  have hyw' : S.Chron y w' := h.trans_chron hw'
  obtain ⟨y', hy'U, a, ha, hay'⟩ := hy _ ((S.isOpen_chronPast w').mem_nhds hyw')
  exact ⟨w', hw'W, a, ha, hay'.trans hy'U.caus⟩

/-- **A past-inextendible causal curve in `closure J⁺(A)` ending at `z ∉ J⁺(A)`** (not shown
to be a null geodesic). -/
theorem exists_generator {A : Set X} (hA : IsClosed A) {z : X} (hz : z ∈ closure (S.JFut A))
    (hzJ : z ∉ S.JFut A) :
    ∃ β : ℝ → X, S.IsPastInextCausal β ∧ β 0 = z ∧ ∀ t ≤ 0, β t ∈ closure (S.JFut A) := by
  classical
  have hz' : z ∈ closure (S.IFut A) :=
    closure_minimal (S.JFut_subset_closure_IFut A) isClosed_closure hz
  obtain ⟨𝒰, h𝒰I, h𝒰z⟩ := mem_closure_iff_ultrafilter.1 hz'
  have hcurve : ∀ w : X, ∃ (κ : ℝ → X) (α β : ℝ), w ∈ S.IFut A →
      S.IsTimelikeCurve κ α β ∧ κ α ∈ A ∧ κ β = w := by
    intro w
    by_cases hw : w ∈ S.IFut A
    · obtain ⟨a, ha, κ, α, β, hκ, h1, h2⟩ := hw
      exact ⟨κ, α, β, fun _ => ⟨hκ, h1 ▸ ha, h2⟩⟩
    · exact ⟨fun _ => w, 0, 1, fun h => absurd h hw⟩
  choose κ α β hκ using hcurve
  have hstart : Tendsto (fun w => (fun t => κ w (-t)) (-β w)) 𝒰 (𝓝 z) := by
    have : (fun w => (fun t => κ w (-t)) (-β w)) =ᶠ[(𝒰 : Filter X)] id := by
      filter_upwards [h𝒰I] with w hw; simp [(hκ w hw).2.2]
    exact (tendsto_id.mono_left h𝒰z).congr' this.symm
  rcases S.rev.quasiLimit 𝒰 (fun w t => κ w (-t)) (fun w => -β w) (fun w => -α w)
      (by filter_upwards [h𝒰I] with w hw using (hκ w hw).1.causal.reverse) hstart with
    ⟨z', hz', hcaus⟩ | ⟨y, t, q, L, ρ, hy0, -, hρ, hlim, hbd, hrel, -, hend⟩
  · exfalso
    simp only [neg_neg] at hz'
    have hz'A : z' ∈ A := hA.mem_of_tendsto hz' (by
      filter_upwards [h𝒰I] with w hw using (hκ w hw).2.1)
    exact hzJ ⟨z', hz'A, (S.rev_caus).1 hcaus⟩
  -- the vertices lie in `closure J⁺(A)`
  have hyJ : ∀ j, y j ∈ closure (S.JFut A) := by
    intro j
    refine mem_closure_of_tendsto (hlim j) ?_
    filter_upwards [h𝒰I, hbd j] with w hw hb
    obtain ⟨h1, h2, h3, -⟩ := hb
    obtain ⟨hκw, hA', -⟩ := hκ w hw
    exact ⟨κ w (α w), hA', hκw.causal.caus_of_mem le_rfl (by linarith) (by linarith)⟩
  -- the pieces
  have hpiece : ∀ j : ℕ, ∃ σ : ℝ → X, S.IsCausalCurve σ (-((j : ℝ) + 1)) (-(j : ℝ)) ∧
      σ (-((j : ℝ) + 1)) = y (j + 1) ∧ σ (-(j : ℝ)) = y j := by
    intro j
    obtain ⟨hyC, hy'C, hr, hne⟩ := hrel j
    rcases (L j).causLen_of_rel ((L j).CB_sub_R (hρ j) hyC) ((L j).CB_sub_R (hρ j) hy'C) hr with
      ⟨h, -⟩ | ⟨κ', a', b', hκ', h1, h2, -⟩
    · exact absurd h hne
    have hrev := hκ'.of_rev
    obtain ⟨σ, hσ, hσ1, hσ2, -, -⟩ := hrev.reparam (show -((j : ℝ) + 1) < -(j : ℝ) by linarith)
    refine ⟨σ, hσ, ?_, ?_⟩
    · rw [hσ1]; simp [h2]
    · rw [hσ2]; simp [h1]
  choose σ hσ hσa hσb using hpiece
  have hmatch : ∀ j : ℕ, σ (j + 1) (-((j : ℝ) + 1)) = σ j (-((j : ℝ) + 1)) := fun j => by
    have := hσb (j + 1); push_cast at this; rw [this, hσa]
  obtain ⟨heq, hray⟩ := pastRay_of_pieces σ hσ hmatch
  have hβk : ∀ k : ℕ, (fun t => σ ⌊-t⌋₊ t) (-(k : ℝ)) = y k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩, hσb]
  refine ⟨_, ⟨hray, ?_⟩, by simpa [hy0] using hβk 0, fun s hs => ?_⟩
  · rintro ⟨p, hp⟩
    refine hend ⟨p, ?_⟩
    have := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact this.congr fun k => by simp only [Function.comp_def]; exact hβk k
  · set k := ⌊-s⌋₊
    have hk1 : (k : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hk2 : -s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsI : s ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
    have hcs : σ ⌊-s⌋₊ s = σ k s := rfl
    show σ ⌊-s⌋₊ s ∈ closure (S.JFut A)
    rw [hcs]
    refine mem_closure_JFut_of_caus (hyJ (k + 1)) ?_
    rw [← hσa k]
    exact (hσ k).caus_of_mem le_rfl hsI.1 hsI.2

end LorentzSpacetime

end SingularityLab.Geometry
