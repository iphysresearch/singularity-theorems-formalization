import SingularityLab.Geometry.StrongCausal
import SingularityLab.Geometry.GeodesicFamily

/-!
# SG-03 B3: maximal causal geodesics in compact strongly causal regions (HP 1970, (2.11))

Main result `exists_maximal_geodesic`: if `p ≪ q`, every causal curve from `p` to `q` lies in a
compact set `K`, and strong causality holds at every point of `K`, then there is a future timelike
**geodesic** from `p` to `q` whose proper time is at least that of every causal curve from `p`
to `q`.

This is a conditional theorem about the given region `K`; no global hyperbolicity, Cauchy surface
or compactness of other diamonds is assumed.  The proof is a broken-geodesic argument:

1. `greedy_chain`: by strong causality, every causal curve in `K` splits into at most `N` segments,
   each inside one of finitely many local causal charts (`N` independent of the curve);
2. the local length bound (`LCChart.causal_curve`) bounds its proper time by a chain value;
3. chains form a compact space on which the chain value is continuous, so a maximal chain exists;
   chains are realised by broken radial geodesics (`CausLen`);
4. at a corner of a maximal broken geodesic the velocities are positively proportional
   (`corner_improve`), so the broken geodesic is one geodesic (`geodAt_extend`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-! ### Greedy decomposition -/

theorem greedy_chain {L : ∀ x : X, S.LCChart x} {V V' : X → Set X} {F : Finset X}
    (hVo : ∀ i ∈ F, IsOpen (V i)) (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i)
    (hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i →
      ∀ t ∈ Icc a b, c t ∈ (L i).R)
    (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsCausalCurve c a b) :
    ∀ (n : ℕ) (G : Finset X), G ⊆ F → G.card ≤ n → ∀ a' ∈ Icc a b,
      (∀ t ∈ Icc a' b, c t ∈ ⋃ i ∈ G, V i) →
      ∃ (m : ℕ) (τ : ℕ → ℝ) (ι : ℕ → X), m ≤ G.card ∧ τ 0 = a' ∧ τ m = b ∧
        (∀ j < m, τ j ≤ τ (j + 1)) ∧
        ∀ j < m, ι j ∈ G ∧ c (τ j) ∈ closure (V (ι j)) ∧ c (τ (j + 1)) ∈ closure (V (ι j)) ∧
          ∀ t ∈ Icc (τ j) (τ (j + 1)), c t ∈ (L (ι j)).R := by
  classical
  have hcc := hc.continuousOn
  intro n
  induction n with
  | zero =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | h
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl, fun j hj => absurd hj (by omega),
        fun j hj => absurd hj (by omega)⟩
    · have := hcov a' ⟨le_rfl, h.le⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hG)] at this
      simp at this
  | succ n ih =>
    intro G hGF hG a' ha' hcov
    rcases eq_or_lt_of_le ha'.2 with h | hab'
    · exact ⟨0, fun _ => b, fun _ => c a, Nat.zero_le _, h.symm, rfl,
        fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    obtain ⟨i, hiG, hi⟩ : ∃ i ∈ G, c a' ∈ V i := by
      have := hcov a' ⟨le_rfl, hab'.le⟩
      simp only [mem_iUnion] at this
      obtain ⟨i, hi, h⟩ := this; exact ⟨i, hi, h⟩
    set A := {t | t ∈ Icc a' b ∧ c t ∈ V i}
    have hAne : A.Nonempty := ⟨a', ⟨le_rfl, hab'.le⟩, hi⟩
    have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
    set s := sSup A
    have hs₁ : a' ≤ s := le_csSup hAb ⟨⟨le_rfl, hab'.le⟩, hi⟩
    have hs₂ : s ≤ b := csSup_le hAne fun t ht => ht.1.2
    have hsI : s ∈ Icc a b := ⟨ha'.1.trans hs₁, hs₂⟩
    have hcl : c s ∈ closure (V i) := by
      have hsA : s ∈ closure A := csSup_mem_closure hAne hAb
      have hcw : ContinuousWithinAt c A s :=
        (hcc s hsI).mono fun t ht => ⟨ha'.1.trans ht.1.1, ht.1.2⟩
      exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) (hcw.mem_closure_image hsA)
    have hseg : ∀ t ∈ Icc a' s, c t ∈ (L i).R := by
      rcases eq_or_lt_of_le hs₁ with heq | hlt
      · intro t ht
        have : t = a' := le_antisymm (heq ▸ ht.2) ht.1
        rw [this]; exact hV'R i (hGF hiG) (hVV' i (hGF hiG) (subset_closure hi))
      · exact hsc i (hGF hiG) c a' s (hc.restrict ha'.1 hlt hs₂)
          (hVV' i (hGF hiG) (subset_closure hi)) (hVV' i (hGF hiG) hcl)
    have hafter : ∀ t ∈ Ioc s b, c t ∉ V i := fun t ht hct =>
      absurd (le_csSup hAb ⟨⟨hs₁.trans ht.1.le, ht.2⟩, hct⟩) (not_le.2 ht.1)
    rcases eq_or_lt_of_le hs₂ with hsb | hsb
    · refine ⟨1, fun j => if j = 0 then a' else b, fun _ => i, Finset.one_le_card.2 ⟨i, hiG⟩,
        by simp, by simp, fun j hj => ?_, fun j hj => ?_⟩
      · have : j = 0 := by omega
        subst this; simp [hab'.le]
      · have : j = 0 := by omega
        subst this
        simp only
        exact ⟨hiG, subset_closure hi, hsb ▸ hcl, fun t ht => hseg t (hsb ▸ ht)⟩
    · -- `c s ∉ V i`
      have hcs : c s ∉ V i := by
        intro hcs
        have hcw : ContinuousWithinAt c (Icc a b) s := hcc s hsI
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          (hcw.preimage_mem_nhdsWithin ((hVo i (hGF hiG)).mem_nhds hcs))
        set t := min b (s + δ / 2)
        have hts : s < t := lt_min hsb (by linarith)
        apply hafter t ⟨hts, min_le_left _ _⟩
        refine hball ⟨?_, ⟨ha'.1.trans (hs₁.trans hts.le), min_le_left _ _⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right b (s + δ / 2)]
      have hcov' : ∀ t ∈ Icc s b, c t ∈ ⋃ j ∈ G.erase i, V j := by
        intro t ht
        have hct := hcov t ⟨hs₁.trans ht.1, ht.2⟩
        simp only [mem_iUnion] at hct ⊢
        obtain ⟨j, hj, hjt⟩ := hct
        refine ⟨j, Finset.mem_erase.2 ⟨fun hji => ?_, hj⟩, hjt⟩
        subst hji
        rcases eq_or_lt_of_le ht.1 with h | h
        · subst h; exact hcs hjt
        · exact hafter t ⟨h, ht.2⟩ hjt
      have hcard : (G.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem hiG]; omega
      obtain ⟨m', τ', ι', hm', hτ0, hτm, hmono, hprop⟩ :=
        ih (G.erase i) ((Finset.erase_subset i G).trans hGF) hcard s hsI hcov'
      refine ⟨m' + 1, fun j => Nat.casesOn (motive := fun _ => ℝ) j a' τ',
        fun j => Nat.casesOn (motive := fun _ => X) j i ι', ?_, rfl, hτm, ?_, ?_⟩
      · have := Finset.card_erase_of_mem hiG (s := G)
        have h1 : 1 ≤ G.card := Finset.one_le_card.2 ⟨i, hiG⟩
        omega
      · intro j hj
        cases j with
        | zero => show a' ≤ τ' 0; rw [hτ0]; exact hs₁
        | succ k => exact hmono k (by omega)
      · intro j hj
        cases j with
        | zero =>
          show i ∈ G ∧ c a' ∈ closure (V i) ∧ c (τ' 0) ∈ closure (V i) ∧
            ∀ t ∈ Icc a' (τ' 0), c t ∈ (L i).R
          rw [hτ0]; exact ⟨hiG, subset_closure hi, hcl, hseg⟩
        | succ k =>
          obtain ⟨h1, h2, h3, h4⟩ := hprop k (by omega)
          exact ⟨(Finset.mem_erase.1 h1).2, h2, h3, h4⟩

/-! ### Proper time along a chain of parameters -/

theorem chain_bounds {τ : ℕ → ℝ} {m : ℕ} (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    ∀ j ≤ m, τ 0 ≤ τ j ∧ τ j ≤ τ m := by
  have h1 : ∀ k ≤ m, τ 0 ≤ τ k := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hmono k hk)
  have h2 : ∀ j ≤ m, ∀ k ≤ j, τ k ≤ τ j := by
    intro j hj k hkj
    induction j with
    | zero => rw [Nat.le_zero.1 hkj]
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkj) with h | h
      · exact (ih (Nat.le_of_succ_le hj) (Nat.lt_succ_iff.1 h)).trans (hmono j hj)
      · rw [h]
  exact fun k hk => ⟨h1 k hk, h2 m le_rfl k hk⟩

theorem properTime_chain {c : ℝ → X} {a b : ℝ} (hc : S.IsCausalCurve c a b) {τ : ℕ → ℝ} {m : ℕ}
    (hτ0 : τ 0 = a) (hτm : τ m = b) (hmono : ∀ j < m, τ j ≤ τ (j + 1)) :
    S.properTime c a b = ∑ j ∈ Finset.range m, S.properTime c (τ j) (τ (j + 1)) := by
  have hb := chain_bounds hmono
  have hint := S.pw_intervalIntegrable_ptInt hc
  simp only [properTime_eq_ptInt]
  rw [intervalIntegral.sum_integral_adjacent_intervals fun j hj => hint.mono_set ?_, hτ0, hτm]
  rw [uIcc_of_le (hmono j hj), uIcc_of_le hc.lt.le]
  exact Icc_subset_Icc (by rw [← hτ0]; exact (hb j hj.le).1)
    (by rw [← hτm]; exact (hb (j + 1) hj).2)

namespace LCChart

variable {p : X} (L : S.LCChart p)

theorem continuousOn_Φ :
    ContinuousOn (fun q : X × X => L.D.Φ (L.e q.1) (L.e q.2)) (L.R ×ˢ L.R) := by
  have hΦ : ContinuousOn (fun q : E × E => L.D.Φ q.1 q.2)
      (Metric.ball (L.e p) L.D.r ×ˢ Metric.ball (L.e p) L.D.r) := L.D.smooth.continuousOn
  refine hΦ.comp (f := fun q : X × X => (L.e q.1, L.e q.2)) ?_ fun q hq => ⟨hq.1.2, hq.2.2⟩
  exact ((L.e.continuousOn.comp continuousOn_fst fun q hq => hq.1.1).prodMk
    (L.e.continuousOn.comp continuousOn_snd fun q hq => hq.2.1))

theorem continuousOn_g :
    ContinuousOn (fun q : X × X => (S.metric L.e L.he).g (L.e q.1)) (L.R ×ˢ L.R) := by
  refine (continuousOn_g_chart S L.he).comp (L.e.continuousOn.comp continuousOn_fst
    fun q hq => hq.1.1) fun q hq => L.e.map_source hq.1.1

theorem continuousOn_radRho :
    ContinuousOn (fun q : X × X => radRho L.D (L.e q.1) (L.e q.2)) (L.R ×ˢ L.R) := by
  simp only [radRho]
  exact ((L.continuousOn_g.clm_apply L.continuousOn_Φ).clm_apply L.continuousOn_Φ).neg.sqrt

theorem isClosed_rel {C : Set X} (hC : IsClosed C) (hCR : C ⊆ L.R) :
    IsClosed {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ L.Rel q.1 q.2} := by
  have hsub : C ×ˢ C ⊆ L.R ×ˢ L.R := prod_mono hCR hCR
  have hT : ContinuousOn (fun q : X × X => S.timeField L.e L.he (L.e q.1)) (L.R ×ˢ L.R) :=
    (S.timeField_cont L.e L.he).comp (L.e.continuousOn.comp continuousOn_fst fun q hq => hq.1.1)
      fun q hq => L.e.map_source hq.1.1
  have hf : ContinuousOn (fun q : X × X =>
      ((S.metric L.e L.he).g (L.e q.1) (L.D.Φ (L.e q.1) (L.e q.2)) (L.D.Φ (L.e q.1) (L.e q.2)),
       (S.metric L.e L.he).g (L.e q.1) (S.timeField L.e L.he (L.e q.1))
        (L.D.Φ (L.e q.1) (L.e q.2)))) (C ×ˢ C) :=
    (((L.continuousOn_g.clm_apply L.continuousOn_Φ).clm_apply L.continuousOn_Φ).prodMk
      ((L.continuousOn_g.clm_apply hT).clm_apply L.continuousOn_Φ)).mono hsub
  have := hf.preimage_isClosed_of_isClosed (hC.prod hC)
    ((isClosed_Iic (a := (0 : ℝ))).prod (isClosed_Iic (a := (0 : ℝ))))
  convert this using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Iic, Rel, ChartCb]
  tauto

end LCChart

/-! ### Finite covers by strongly causal local charts -/

variable (S) in
/-- A finite cover of `K` by local causal charts with strong-causality neighbourhoods. -/
structure CausalCover (K : Set X) where
  L : ∀ x : X, S.LCChart x
  V : X → Set X
  V' : X → Set X
  F : Finset X
  hFK : ∀ i ∈ F, i ∈ K
  hcov : K ⊆ ⋃ i ∈ F, V i
  hVo : ∀ i ∈ F, IsOpen (V i)
  hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i
  hVc : ∀ i ∈ F, IsCompact (closure (V i))
  hV'R : ∀ i ∈ F, V' i ⊆ (L i).R
  hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i →
    ∀ t ∈ Icc a b, c t ∈ (L i).R

theorem exists_causalCover {K : Set X} (hK : IsCompact K)
    (hsc : ∀ x ∈ K, S.StronglyCausalAt x) : Nonempty (S.CausalCover K) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have L : ∀ x : X, S.LCChart x := fun x => Classical.choice (S.exists_lcChart x)
  have h1 : ∀ x : X, ∃ V' : Set X, x ∈ K → V' ∈ 𝓝 x ∧ V' ⊆ (L x).R ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' → c b ∈ V' →
        ∀ t ∈ Icc a b, c t ∈ (L x).R := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨V', hV', hV'U, hprop⟩ := hsc x hx (L x).R (L x).R_mem_nhds
      exact ⟨V', fun _ => ⟨hV', hV'U, hprop⟩⟩
    · exact ⟨univ, fun h => absurd h hx⟩
  choose V' hV' using h1
  have h2 : ∀ x : X, ∃ V : Set X, x ∈ K → IsOpen V ∧ x ∈ V ∧ closure V ⊆ V' x ∧
      IsCompact (closure V) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨V, hVo, hxV, hcl, hcomp⟩ := exists_open_between_and_isCompact_closure
        (isCompact_singleton (x := x)) isOpen_interior
        (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hV' x hx).1))
      exact ⟨V, fun _ => ⟨hVo, singleton_subset_iff.1 hxV, hcl.trans interior_subset, hcomp⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose V hV using h2
  obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover V fun x hx =>
    (hV x hx).1.mem_nhds (hV x hx).2.1
  exact ⟨⟨L, V, V', F, hFK, hcov, fun i hi => (hV i (hFK i hi)).1,
    fun i hi => (hV i (hFK i hi)).2.2.1, fun i hi => (hV i (hFK i hi)).2.2.2,
    fun i hi => (hV' i (hFK i hi)).2.1, fun i hi => (hV' i (hFK i hi)).2.2⟩⟩

namespace CausalCover

variable {K : Set X} (C : S.CausalCover K)

/-- Index of the `j`-th chart of a chain. -/
noncomputable def idx (x₀ : X) (κ : Fin C.F.card → C.F) (j : ℕ) : X :=
  if h : j < C.F.card then (κ ⟨j, h⟩ : X) else x₀

theorem idx_mem (x₀ : X) (κ : Fin C.F.card → C.F) {j : ℕ} (hj : j < C.F.card) :
    C.idx x₀ κ j ∈ C.F := by
  simp only [idx, dif_pos hj]; exact (κ ⟨j, hj⟩).2

/-- Local radial proper time of the `j`-th step of a chain. -/
noncomputable def dist (x₀ : X) (κ : Fin C.F.card → C.F) (x : ℕ → X) (j : ℕ) : ℝ :=
  radRho (C.L (C.idx x₀ κ j)).D ((C.L (C.idx x₀ κ j)).e (x j)) ((C.L (C.idx x₀ κ j)).e (x (j + 1)))

/-- Admissible chains from `p` to `q` with chart indices `κ`. -/
def Ch (p q : X) (κ : Fin C.F.card → C.F) : Set (ℕ → X) :=
  {x | x 0 = p ∧ (∀ k, C.F.card ≤ k → x k = q) ∧ ∀ j < C.F.card,
    x j ∈ closure (C.V (C.idx p κ j)) ∧ x (j + 1) ∈ closure (C.V (C.idx p κ j)) ∧
      (C.L (C.idx p κ j)).Rel (x j) (x (j + 1))}

/-- Value of a chain. -/
noncomputable def val (p : X) (κ : Fin C.F.card → C.F) (x : ℕ → X) : ℝ :=
  ∑ j ∈ Finset.range C.F.card, C.dist p κ x j

theorem mem_R {p q : X} {κ : Fin C.F.card → C.F} {x : ℕ → X} (hx : x ∈ C.Ch p q κ) {j : ℕ}
    (hj : j < C.F.card) :
    x j ∈ (C.L (C.idx p κ j)).R ∧ x (j + 1) ∈ (C.L (C.idx p κ j)).R := by
  have hi := C.idx_mem p κ hj
  exact ⟨C.hV'R _ hi (C.hVV' _ hi (hx.2.2 j hj).1), C.hV'R _ hi (C.hVV' _ hi (hx.2.2 j hj).2.1)⟩

theorem isCompact_Ch (p q : X) (κ : Fin C.F.card → C.F) : IsCompact (C.Ch p q κ) := by
  classical
  set K' : Set X := (⋃ i ∈ C.F, closure (C.V i)) ∪ {q}
  have hK' : IsCompact K' :=
    (C.F.isCompact_biUnion fun i hi => C.hVc i hi).union isCompact_singleton
  set B : ℕ → Set X := fun k => if k < C.F.card then K' else {q}
  have hB : IsCompact (univ.pi B) := isCompact_univ_pi fun k => by
    simp only [B]; split_ifs
    · exact hK'
    · exact isCompact_singleton
  refine hB.of_isClosed_subset ?_ ?_
  · -- closedness
    have hev : ∀ k, Continuous fun x : ℕ → X => x k := fun k => continuous_apply k
    have h1 : IsClosed {x : ℕ → X | x 0 = p} := isClosed_eq (hev 0) continuous_const
    have h2 : IsClosed {x : ℕ → X | ∀ k, C.F.card ≤ k → x k = q} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (hev k) continuous_const
    have h3 : IsClosed {x : ℕ → X | ∀ j < C.F.card, x j ∈ closure (C.V (C.idx p κ j)) ∧
        x (j + 1) ∈ closure (C.V (C.idx p κ j)) ∧ (C.L (C.idx p κ j)).Rel (x j) (x (j + 1))} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun j => isClosed_iInter fun hj => ?_
      have hi := C.idx_mem p κ hj
      have hcl := (C.L (C.idx p κ j)).isClosed_rel isClosed_closure
        ((C.hVV' _ hi).trans (C.hV'R _ hi))
      exact hcl.preimage ((hev j).prodMk (hev (j + 1)))
    have : C.Ch p q κ = {x | x 0 = p} ∩ {x | ∀ k, C.F.card ≤ k → x k = q} ∩
        {x | ∀ j < C.F.card, x j ∈ closure (C.V (C.idx p κ j)) ∧
          x (j + 1) ∈ closure (C.V (C.idx p κ j)) ∧ (C.L (C.idx p κ j)).Rel (x j) (x (j + 1))} := by
      ext x; simp [Ch, and_assoc]
    rw [this]; exact (h1.inter h2).inter h3
  · intro x hx k _
    simp only [B]
    split_ifs with hk
    · exact Or.inl (mem_biUnion (C.idx_mem p κ hk) (hx.2.2 k hk).1)
    · exact hx.2.1 k (not_lt.1 hk)

theorem continuousOn_val (p q : X) (κ : Fin C.F.card → C.F) :
    ContinuousOn (C.val p κ) (C.Ch p q κ) := by
  refine continuousOn_finsetSum _ fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have hc := (C.L (C.idx p κ j)).continuousOn_radRho
  refine hc.comp (f := fun x : ℕ → X => (x j, x (j + 1)))
    ((continuous_apply j).prodMk (continuous_apply (j + 1))).continuousOn fun x hx => ?_
  exact ⟨(C.mem_R hx hj').1, (C.mem_R hx hj').2⟩

/-- Chains are realised by causal curves (prefix version). -/
theorem realize_prefix {p q : X} {κ : Fin C.F.card → C.F} {x : ℕ → X} (hx : x ∈ C.Ch p q κ) :
    ∀ k ≤ C.F.card, S.CausLen (x 0) (x k) (∑ j ∈ Finset.range k, C.dist p κ x j) := by
  intro k hk
  induction k with
  | zero => simpa using CausLen.refl (x 0)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hkN : k < C.F.card := hk
    exact (ih hkN.le).trans ((C.L (C.idx p κ k)).causLen_of_rel (C.mem_R hx hkN).1
      (C.mem_R hx hkN).2 (hx.2.2 k hkN).2.2)

/-- Chains are realised by causal curves (suffix version). -/
theorem realize_suffix {p q : X} {κ : Fin C.F.card → C.F} {x : ℕ → X} (hx : x ∈ C.Ch p q κ) :
    ∀ k ≤ C.F.card, S.CausLen (x k) (x C.F.card)
      (∑ j ∈ Finset.Ico k C.F.card, C.dist p κ x j) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => simpa using CausLen.refl _
  | of_succ k hkN ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot hkN]
    exact ((C.L (C.idx p κ k)).causLen_of_rel (C.mem_R hx hkN).1 (C.mem_R hx hkN).2
      (hx.2.2 k hkN).2.2).trans ih

theorem dist_eq {p : X} {κ : Fin C.F.card → C.F} {x : ℕ → X} {j : ℕ} {i : X}
    (h : C.idx p κ j = i) :
    C.dist p κ x j = radRho (C.L i).D ((C.L i).e (x j)) ((C.L i).e (x (j + 1))) := by
  subst h; rfl

/-- One step of a curve chain: the local length bound and relation. -/
theorem step_bound {i : X} (_hi : i ∈ C.F) {c : ℝ → X} {a b s t : ℝ} (hc : S.IsCausalCurve c a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (hR : ∀ u ∈ Icc s t, c u ∈ (C.L i).R) :
    (C.L i).Rel (c s) (c t) ∧
      S.properTime c s t ≤ radRho (C.L i).D ((C.L i).e (c s)) ((C.L i).e (c t)) := by
  have hsR : c s ∈ (C.L i).R := hR s ⟨le_rfl, hst⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · refine ⟨(C.L i).rel_self hsR, ?_⟩
    simp only [properTime_eq_ptInt, intervalIntegral.integral_same]
    exact Real.sqrt_nonneg _
  · obtain ⟨hrel, -, hlen⟩ := (C.L i).causal_curve hsR (hc.restrict has hlt htb) hR
      ((C.L i).rel_self hsR)
    rw [(C.L i).radRho_self hsR, sub_zero] at hlen
    exact ⟨hrel, hlen⟩

/-- Every causal curve from `p` to `q` inside `K` gives an admissible chain with at least its
proper time. -/
theorem chain_of_curve {p q : X} {c : ℝ → X} {a b : ℝ} (hc : S.IsCausalCurve c a b)
    (hca : c a = p) (hcb : c b = q) (hK : ∀ t ∈ Icc a b, c t ∈ K) :
    ∃ κ : Fin C.F.card → C.F, ∃ x ∈ C.Ch p q κ, S.properTime c a b ≤ C.val p κ x := by
  classical
  obtain ⟨m, τ, ι, hm, hτ0, hτm, hmono, hprop⟩ := greedy_chain C.hVo C.hVV' C.hsc C.hV'R hc
    C.F.card C.F subset_rfl le_rfl a ⟨le_rfl, hc.lt.le⟩ (fun t ht => C.hcov (hK t ht))
  have hm1 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    rw [hτ0] at hτm; linarith [hc.lt]
  have hbds := chain_bounds hmono
  have hτI : ∀ j ≤ m, a ≤ τ j ∧ τ j ≤ b := fun j hj =>
    ⟨hτ0 ▸ (hbds j hj).1, hτm ▸ (hbds j hj).2⟩
  set κ : Fin C.F.card → C.F := fun j => ⟨ι (min j.1 (m - 1)), C.F.mem_coe.2
    (hprop _ (by omega)).1⟩
  set x : ℕ → X := fun k => c (τ (min k m))
  have hidx : ∀ j < C.F.card, C.idx p κ j = ι (min j (m - 1)) := fun j hj => by
    simp [idx, hj, κ]
  have hxm : ∀ k, m ≤ k → x k = q := fun k hk => by simp [x, min_eq_right hk, hτm, hcb]
  have hq : q ∈ closure (C.V (ι (m - 1))) := by
    have := (hprop (m - 1) (by omega)).2.2.1
    rwa [Nat.sub_add_cancel hm1, hτm, hcb] at this
  have hqR : q ∈ (C.L (ι (m - 1))).R :=
    C.hV'R _ (hprop _ (by omega)).1 (C.hVV' _ (hprop _ (by omega)).1 hq)
  refine ⟨κ, x, ⟨by simp [x, hτ0, hca], fun k hk => hxm k (hm.trans hk), fun j hj => ?_⟩, ?_⟩
  · rw [hidx j hj]
    rcases lt_or_ge j m with hjm | hjm
    · rw [min_eq_left (by omega : j ≤ m - 1)]
      obtain ⟨hi, h1, h2, h3⟩ := hprop j hjm
      have hx1 : x j = c (τ j) := by simp [x, min_eq_left hjm.le]
      have hx2 : x (j + 1) = c (τ (j + 1)) := by simp [x, min_eq_left (by omega : j + 1 ≤ m)]
      rw [hx1, hx2]
      exact ⟨h1, h2, (C.step_bound hi hc (hτI j hjm.le).1 (hmono j hjm)
        (hτI (j + 1) hjm).2 h3).1⟩
    · rw [min_eq_right (by omega : m - 1 ≤ j), hxm j hjm, hxm (j + 1) (by omega)]
      exact ⟨hq, hq, (C.L _).rel_self hqR⟩
  · rw [properTime_chain hc hτ0 hτm hmono, val]
    have hsplit : ∑ j ∈ Finset.range C.F.card, C.dist p κ x j =
        ∑ j ∈ Finset.range m, C.dist p κ x j := by
      rw [← Finset.sum_range_add_sum_Ico _ hm]
      have : ∑ j ∈ Finset.Ico m C.F.card, C.dist p κ x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_Ico.1 hj
        rw [C.dist_eq ((hidx j hj'.2).trans (by rw [min_eq_right (by omega : m - 1 ≤ j)])),
          hxm j hj'.1, hxm (j + 1) (by omega)]
        exact (C.L _).radRho_self hqR
      rw [this, add_zero]
    rw [hsplit]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm := Finset.mem_range.1 hj
    obtain ⟨hi, -, -, h3⟩ := hprop j hjm
    have hx1 : x j = c (τ j) := by simp [x, min_eq_left hjm.le]
    have hx2 : x (j + 1) = c (τ (j + 1)) := by simp [x, min_eq_left (by omega : j + 1 ≤ m)]
    rw [C.dist_eq ((hidx j (by omega)).trans (by rw [min_eq_left (by omega : j ≤ m - 1)])),
      hx1, hx2]
    exact (C.step_bound hi hc (hτI j hjm.le).1 (hmono j hjm) (hτI (j + 1) hjm).2 h3).2

end CausalCover

theorem properTime_split {c : ℝ → X} {a b s : ℝ} (hc : S.IsCausalCurve c a b) (hs : s ∈ Icc a b) :
    S.properTime c a b = S.properTime c a s + S.properTime c s b := by
  have hint := S.pw_intervalIntegrable_ptInt hc
  simp only [properTime_eq_ptInt]
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact hint.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hc.lt.le]; exact Icc_subset_Icc le_rfl hs.2)
  · exact hint.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le hc.lt.le]; exact Icc_subset_Icc hs.1 le_rfl)

/-- The geodesic `geodAt p v` is a future causal curve on `[0,T]` if its initial velocity is. -/
theorem geodAt_isCausalCurve {p : X} {v : E} {T : ℝ} (hT : 0 < T) (hTd : T ∈ S.geodDom p v)
    (hC : S.CCone (S.geodAt p v 0) (vel (S.geodAt p v) 0)) :
    (∀ t ∈ Icc 0 T, S.CCone (S.geodAt p v t) (vel (S.geodAt p v) t)) ∧
      Icc 0 T ⊆ S.geodDom p v ∧ S.IsCausalCurve (S.geodAt p v) 0 T := by
  have hg := S.geodAt_isGeodesic p v
  have h0 := (S.geodAt_spec p v).1
  have hsub : Icc 0 T ⊆ S.geodDom p v := hg.2.1.Icc_subset h0 hTd
  have hCC : ∀ t ∈ Icc 0 T, S.CCone (S.geodAt p v t) (vel (S.geodAt p v) t) := fun t ht =>
    hg.cCone_const S h0 hC t (hsub ht)
  exact ⟨hCC, hsub, hg.isCausalCurve S hT hsub hCC⟩

/-- **Gluing step of the maximal broken geodesic.**  Let `G = geodAt p v` reach `y` at `T ≥ 0`
with proper time `P`, let `y ≠ z` be related in a local causal chart `Lc`, and suppose no causal
connection from `p` to `q` is longer than `P + radRho(y,z) + s`, where `z` is joined to `q` with
length `s`.  Then the radial step continues `G` geodesically: some `geodAt p v'` reaches `z` with
proper time `P + radRho(y,z)`. -/
theorem glue_step {p q : X} {x₀ : X} (Lc : S.LCChart x₀) {y z : X} (hy : y ∈ Lc.R) (hz : z ∈ Lc.R)
    (hrel : Lc.Rel y z) (hyz : z ≠ y) {v : E} {T P s : ℝ} (hT0 : 0 ≤ T)
    (hTd : T ∈ S.geodDom p v) (hGT : S.geodAt p v T = y)
    (hlen : S.properTime (S.geodAt p v) 0 T = P)
    (hcone : 0 < T → S.CCone (S.geodAt p v 0) (vel (S.geodAt p v) 0))
    (hsuf : S.CausLen z q s)
    (hopt : ∀ ℓ, S.CausLen p q ℓ → ℓ ≤ P + radRho Lc.D (Lc.e y) (Lc.e z) + s) :
    ∃ (v' : E) (T' : ℝ), 0 < T' ∧ T' ∈ S.geodDom p v' ∧ S.geodAt p v' T' = z ∧
      S.properTime (S.geodAt p v') 0 T' = P + radRho Lc.D (Lc.e y) (Lc.e z) ∧
      S.CCone (S.geodAt p v' 0) (vel (S.geodAt p v') 0) := by
  classical
  obtain ⟨hρg, hρsub, hρ0, hρ1, hρlen, hρval⟩ := Lc.radial_geodesic hy hz
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = Lc.radialCurve y z := ⟨_, rfl⟩
  rw [← hρdef] at hρg hρ0 hρ1 hρlen hρval
  obtain ⟨J, hJdef⟩ : ∃ J, J = ((S.metric Lc.e Lc.he).maxG (Lc.e y, Lc.D.Φ (Lc.e y) (Lc.e z))).2 :=
    ⟨_, rfl⟩
  rw [← hJdef] at hρg hρsub hρval
  have hJ0 : (0 : ℝ) ∈ J := hρsub ⟨le_rfl, zero_le_one⟩
  have hJ1 : (1 : ℝ) ∈ J := hρsub ⟨zero_le_one, le_rfl⟩
  have hw0 : Lc.D.Φ (Lc.e y) (Lc.e z) ≠ 0 := by
    intro h0
    have hxU := Lc.D.mem_U (Lc.D.ball_r_sub (Lc.mem_ball hy))
    have := Lc.D.exp_Φ _ (Lc.mem_ball hy) _ (Lc.mem_ball hz)
    rw [h0, LorentzMetric.expC_zero hxU] at this
    exact hyz (Lc.e.injOn hz.1 hy.1 this.symm)
  have hρC0 : S.CCone (ρ 0) (vel ρ 0) := by
    have hcd := hρg.curveDiffAt S hJ0
    have hsrc := (hρval 0 hJ0).1
    rw [S.cCone_vel_iff_chart hcd Lc.he hsrc]
    have hev : (fun s => Lc.e (ρ s)) =ᶠ[𝓝 0] fun s =>
        (S.metric Lc.e Lc.he).expC (Lc.e y) (s • Lc.D.Φ (Lc.e y) (Lc.e z)) :=
      Filter.mem_of_superset (hρg.1.mem_nhds hJ0) fun s hs => (hρval s hs).2
    have hfl := Lc.D.flowDom_Φ (Lc.mem_ball hy) (Lc.mem_ball hz)
    have hfl0 := LorentzMetric.flowDom_smul hfl ⟨le_rfl, zero_le_one⟩
    rw [hev.deriv_eq, (LorentzMetric.hasDerivAt_radial hfl0).deriv, zero_smul,
      LorentzMetric.fderiv_expC_zero (hfl.1), hρ0]
    exact chartC_of_cb (target_of_W Lc.D (Lc.mem_ball hy)) hrel hw0
  have hρC : ∀ t ∈ J, S.CCone (ρ t) (vel ρ t) := fun t ht => hρg.cCone_const S hJ0 hρC0 t ht
  rcases eq_or_lt_of_le hT0 with hTz | hTpos
  · -- first nondegenerate step
    subst hTz
    have hyp : y = p := by rw [← hGT]; exact (S.geodAt_spec p v).2.1
    obtain ⟨-, -, -, -, hmaxl⟩ := S.geodAt_spec p (vel ρ 0)
    obtain ⟨hJsub, hEq⟩ := hmaxl ρ J hρg hJ0 (hρ0.trans hyp) rfl
    have hP0 : P = 0 := by rw [← hlen]; simp [properTime]
    refine ⟨vel ρ 0, 1, zero_lt_one, hJsub hJ1, (hEq hJ1).symm.trans hρ1, ?_, ?_⟩
    · rw [hP0, zero_add, ← hρlen]
      exact (S.properTime_congr zero_le_one fun t ht => hEq (hρsub ht)).symm
    · have h1 := hEq hJ0
      have h2 : vel (E := E) (S.geodAt p (vel ρ 0)) 0 = vel ρ 0 :=
        vel_congr (Filter.mem_of_superset (hρg.1.mem_nhds hJ0) fun s hs => (hEq hs).symm)
      rw [← h1, h2]; exact hρC0
  -- later steps
  obtain ⟨hGC, hGsub, hGcurve⟩ := geodAt_isCausalCurve hTpos hTd (hcone hTpos)
  have hGg := S.geodAt_isGeodesic p v
  have hG0 : S.geodAt p v 0 = p := (S.geodAt_spec p v).2.1
  have hcone0 := hcone hTpos
  obtain ⟨G, hGdef⟩ : ∃ G, G = S.geodAt p v := ⟨_, rfl⟩
  rw [← hGdef] at hGC hGcurve hGg hG0 hGT hlen hcone0
  -- the shifted radial piece on `[T, T+1]`
  set ψ₁ : ℝ → X := fun t => ρ (1 * t + -T)
  have hshift : IsPiece S.CCone ψ₁ ((0 - -T) / 1) ((1 - -T) / 1) :=
    (hρg.isPiece S zero_lt_one hρsub fun t ht => hρC t (hρsub ht)).comp_affine
      (fun _ _ _ hl hv => hv.smul S hl) one_pos
  have e1 : (0 - -T) / 1 = T := by ring
  have e2 : (1 - -T) / 1 = T + 1 := by ring
  rw [e1, e2] at hshift
  have hψT : ψ₁ T = y := by simp [ψ₁, hρ0]
  have hψT1 : ψ₁ (T + 1) = z := by simp only [ψ₁]; rw [show 1 * (T + 1) + -T = 1 by ring, hρ1]
  have hvelT : vel (E := E) ψ₁ T = vel ρ 0 := by
    show vel (E := E) (fun t => ρ (1 * t + -T)) T = vel ρ 0
    rw [vel_comp_affine]; simp
  have hψlen : S.properTime ψ₁ T (T + 1) = radRho Lc.D (Lc.e y) (Lc.e z) := by
    have := S.properTime_comp_affine ρ one_pos (-T) 0 1
    rw [e1, e2] at this
    rw [this, hρlen]
  have hψC : S.IsCausalCurve ψ₁ T (T + 1) := PW.piece _ hshift fun _ _ => rfl
  -- alignment
  have hal : ∃ c : ℝ, 0 < c ∧ vel (E := E) ρ 0 = c • vel G T := by
    by_contra hnot
    push Not at hnot
    have hpieceG : IsPiece S.CCone G 0 T := hGg.isPiece S hTpos hGsub hGC
    obtain ⟨a', ha', b', hb', L', hxR, hyR', hrel', hstrict⟩ := corner_improve hpieceG hshift
      (by rw [hψT, hGT]) (fun c hc heq => hnot c hc (by rw [← hvelT]; exact heq))
    have h1 : S.CausLen p (G a') (S.properTime G 0 a') := by
      have := causLen_geodesic hGg ha'.1 (fun t ht => hGsub ⟨ht.1, ht.2.trans ha'.2.le⟩)
        (fun t ht => hGC t ⟨ht.1, ht.2.trans ha'.2.le⟩)
      rwa [hG0] at this
    have h2 := L'.causLen_of_rel hxR hyR' hrel'
    have h3 : S.CausLen (ψ₁ b') z (S.properTime ψ₁ b' (T + 1)) := by
      rw [← hψT1]; exact causLen_restrict hψC hb'.1.le hb'.2 le_rfl
    have htot := hopt _ (((h1.trans h2).trans h3).trans hsuf)
    have hsplitG := properTime_split hGcurve ⟨ha'.1, ha'.2.le⟩
    have hsplitψ := properTime_split hψC ⟨hb'.1.le, hb'.2⟩
    rw [hlen] at hsplitG
    rw [hψlen] at hsplitψ
    linarith
  obtain ⟨c, hc, hceq⟩ := hal
  -- the reparametrised radial geodesic continues `G`
  set ψ : ℝ → X := fun t => ρ (c⁻¹ * t + -(c⁻¹ * T))
  have hψg := hρg.comp_affine S (inv_ne_zero hc.ne') (-(c⁻¹ * T))
  have hTmem : T ∈ (fun t => c⁻¹ * t + -(c⁻¹ * T)) ⁻¹' J := by
    show c⁻¹ * T + -(c⁻¹ * T) ∈ J; rw [add_neg_cancel]; exact hJ0
  have hT'mem : T + c ∈ (fun t => c⁻¹ * t + -(c⁻¹ * T)) ⁻¹' J := by
    show c⁻¹ * (T + c) + -(c⁻¹ * T) ∈ J
    rw [show c⁻¹ * (T + c) + -(c⁻¹ * T) = 1 by field_simp; ring]; exact hJ1
  have hψx : ψ T = G T := by simp only [ψ]; rw [add_neg_cancel, hρ0, hGT]
  have hψv : vel (E := E) ψ T = vel G T := by
    have := vel_comp_affine (E := E) ρ c⁻¹ (-(c⁻¹ * T)) T
    rw [add_neg_cancel, hceq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
    exact this
  obtain ⟨hsubD, hEqψ⟩ := S.geodAt_extend hψg hTmem hTd (hGdef ▸ hψx) (hGdef ▸ hψv)
  rw [← hGdef] at hEqψ
  have hT'd : T + c ∈ S.geodDom p v := hsubD hT'mem
  have hGT' : G (T + c) = z := by
    rw [← hEqψ hT'mem]; simp only
    rw [show c⁻¹ * (T + c) + -(c⁻¹ * T) = 1 by field_simp; ring, hρ1]
  obtain ⟨-, -, hGcurve'⟩ := geodAt_isCausalCurve (by linarith) hT'd (hcone hTpos)
  rw [← hGdef] at hGcurve'
  refine ⟨v, T + c, by linarith, hT'd, by rw [← hGdef]; exact hGT', ?_,
    by rw [← hGdef]; exact hcone0⟩
  rw [← hGdef, properTime_split hGcurve' ⟨hT0, by linarith⟩, hlen]
  congr 1
  have hint : Icc T (T + c) ⊆ (fun t => c⁻¹ * t + -(c⁻¹ * T)) ⁻¹' J :=
    (hψg.2.1).Icc_subset hTmem hT'mem
  rw [S.properTime_congr (by linarith) fun t ht => (hEqψ (hint ht)).symm]
  have := S.properTime_comp_affine ρ (inv_pos.2 hc) (-(c⁻¹ * T)) 0 1
  rw [show (0 - -(c⁻¹ * T)) / c⁻¹ = T by field_simp; ring,
    show (1 - -(c⁻¹ * T)) / c⁻¹ = T + c by field_simp; ring] at this
  rw [this, hρlen]

/-- **HP 1970 (2.11): maximal timelike geodesic.**  Let `p ≪ q`, and let every causal curve from
`p` to `q` lie in a compact set `K` at each point of which strong causality holds.  Then there is a
future timelike geodesic `geodAt p v` on `[0,T]` from `p` to `q` whose proper time is at least that
of every (piecewise `C¹`) causal curve from `p` to `q`. -/
theorem exists_maximal_geodesic {p q : X} (hpq : S.Chron p q) {K : Set X} (hK : IsCompact K)
    (hKc : ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p → c b = q →
      ∀ t ∈ Icc a b, c t ∈ K)
    (hsc : ∀ x ∈ K, S.StronglyCausalAt x) :
    ∃ (v : E) (T : ℝ), 0 < T ∧ T ∈ S.geodDom p v ∧ S.geodAt p v T = q ∧
      (∀ t ∈ Icc 0 T, S.TCone (S.geodAt p v t) (vel (S.geodAt p v) t)) ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p → c b = q →
        S.properTime c a b ≤ S.properTime (S.geodAt p v) 0 T := by
  classical
  obtain ⟨C⟩ := S.exists_causalCover hK hsc
  obtain ⟨c₀, a₀, b₀, hc₀, hc₀a, hc₀b⟩ := hpq
  have hpK : p ∈ K := by
    rw [← hc₀a]; exact hKc c₀ a₀ b₀ hc₀.causal hc₀a hc₀b a₀ ⟨le_rfl, hc₀.lt.le⟩
  have hpq' : p ≠ q := by
    intro h
    exact (hsc p hpK).not_chron_self ⟨c₀, a₀, b₀, hc₀, hc₀a, hc₀b.trans h.symm⟩
  -- a maximal chain
  have hmax : ∀ κ : Fin C.F.card → C.F, ∃ xκ : ℕ → X, (C.Ch p q κ).Nonempty →
      xκ ∈ C.Ch p q κ ∧ IsMaxOn (C.val p κ) (C.Ch p q κ) xκ := by
    intro κ
    by_cases hne : (C.Ch p q κ).Nonempty
    · obtain ⟨x, hx, hm⟩ := (C.isCompact_Ch p q κ).exists_isMaxOn hne (C.continuousOn_val p q κ)
      exact ⟨x, fun _ => ⟨hx, hm⟩⟩
    · exact ⟨fun _ => p, fun h => absurd h hne⟩
  choose xm hxm using hmax
  set I := Finset.univ.filter fun κ : Fin C.F.card → C.F => (C.Ch p q κ).Nonempty
  obtain ⟨κ₀, x₀, hx₀, -⟩ := C.chain_of_curve hc₀.causal hc₀a hc₀b
    (hKc _ _ _ hc₀.causal hc₀a hc₀b)
  have hIne : I.Nonempty := ⟨κ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, x₀, hx₀⟩⟩
  obtain ⟨κs, hκsI, hκmax⟩ := I.exists_max_image (fun κ => C.val p κ (xm κ)) hIne
  have hxs : xm κs ∈ C.Ch p q κs := (hxm κs (Finset.mem_filter.1 hκsI).2).1
  have hbound : ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p → c b = q →
      S.properTime c a b ≤ C.val p κs (xm κs) := by
    intro c a b hc hca hcb
    obtain ⟨κ, x, hx, hl⟩ := C.chain_of_curve hc hca hcb (hKc c a b hc hca hcb)
    have h1 : C.val p κ x ≤ C.val p κ (xm κ) := (hxm κ ⟨x, hx⟩).2 hx
    have h2 : C.val p κ (xm κ) ≤ C.val p κs (xm κs) :=
      hκmax κ (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx⟩)
    linarith
  have hMpos : 0 < C.val p κs (xm κs) := lt_of_lt_of_le (hc₀.properTime_pos S)
    (hbound _ _ _ hc₀.causal hc₀a hc₀b)
  have hnolonger : ∀ ℓ, S.CausLen p q ℓ → ℓ ≤ C.val p κs (xm κs) := by
    rintro ℓ (⟨h, -⟩ | ⟨c, a, b, hc, hca, hcb, rfl⟩)
    · exact absurd h hpq'
    · exact hbound c a b hc hca hcb
  have hxsN : xm κs C.F.card = q := hxs.2.1 _ le_rfl
  have hxs0 : xm κs 0 = p := hxs.1
  -- gluing along the maximal chain
  have hglue : ∀ k ≤ C.F.card, ∃ (v : E) (T : ℝ), 0 ≤ T ∧ T ∈ S.geodDom p v ∧
      S.geodAt p v T = xm κs k ∧
      S.properTime (S.geodAt p v) 0 T = ∑ j ∈ Finset.range k, C.dist p κs (xm κs) j ∧
      (0 < T → S.CCone (S.geodAt p v 0) (vel (S.geodAt p v) 0)) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨h0, hp0, -⟩ := S.geodAt_spec p 0
      exact ⟨0, 0, le_rfl, h0, hp0.trans hxs0.symm, by simp [properTime],
        fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      have hkN : k < C.F.card := hk
      obtain ⟨v, T, hT0, hTd, hGT, hlen, hcone⟩ := ih hkN.le
      obtain ⟨hyR, hzR⟩ := C.mem_R hxs hkN
      rw [Finset.sum_range_succ]
      by_cases hyz : xm κs (k + 1) = xm κs k
      · refine ⟨v, T, hT0, hTd, hGT.trans hyz.symm, ?_, hcone⟩
        rw [hlen]
        simp only [CausalCover.dist, hyz]
        rw [(C.L _).radRho_self hyR, add_zero]
      -- the suffix and optimality
      have hsuf := C.realize_suffix hxs (k + 1) hk
      rw [hxsN] at hsuf
      have hopt : ∀ ℓ, S.CausLen p q ℓ → ℓ ≤ (∑ j ∈ Finset.range k, C.dist p κs (xm κs) j) +
          C.dist p κs (xm κs) k +
          ∑ j ∈ Finset.Ico (k + 1) C.F.card, C.dist p κs (xm κs) j := by
        intro ℓ hℓ
        have h1 := hnolonger ℓ hℓ
        have h2 : C.val p κs (xm κs) = (∑ j ∈ Finset.range k, C.dist p κs (xm κs) j) +
            C.dist p κs (xm κs) k + ∑ j ∈ Finset.Ico (k + 1) C.F.card, C.dist p κs (xm κs) j := by
          rw [CausalCover.val, ← Finset.sum_range_succ,
            Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ C.F.card from hk)]
        linarith
      obtain ⟨v', T', hT', hT'd, hGT', hlen', hcone'⟩ := glue_step (C.L (C.idx p κs k)) hyR hzR
        (hxs.2.2 k hkN).2.2 hyz hT0 hTd hGT hlen hcone hsuf hopt
      exact ⟨v', T', hT'.le, hT'd, hGT', hlen', fun _ => hcone'⟩
  obtain ⟨v, T, hT0, hTd, hGT, hlen, hcone⟩ := hglue C.F.card le_rfl
  rw [hxsN] at hGT
  have hval : S.properTime (S.geodAt p v) 0 T = C.val p κs (xm κs) := hlen
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hT0 with h | h
    · subst h; exact absurd ((S.geodAt_spec p v).2.1.symm.trans hGT) hpq'
    · exact h
  obtain ⟨hGC, hGsub, -⟩ := geodAt_isCausalCurve hTpos hTd (hcone hTpos)
  have hg := S.geodAt_isGeodesic p v
  have h0 := (S.geodAt_spec p v).1
  -- timelike: positive proper time
  have hT : S.TCone (S.geodAt p v 0) (vel (S.geodAt p v) 0) := by
    refine ⟨?_, (hcone hTpos).2.2⟩
    have hpt := hg.properTime_eq S hT0 hGsub
    rw [hval, sub_zero] at hpt
    by_contra hge
    push Not at hge
    have : S.gA (S.geodAt p v) (vel (S.geodAt p v)) (vel (S.geodAt p v)) 0 = 0 :=
      le_antisymm (hcone hTpos).2.1 hge
    rw [this, neg_zero, Real.sqrt_zero, mul_zero] at hpt
    linarith
  refine ⟨v, T, hTpos, hTd, hGT, fun t ht => hg.tCone_const S h0 hT t (hGsub ht), ?_⟩
  intro c a b hc hca hcb
  rw [hval]; exact hbound c a b hc hca hcb

end LorentzSpacetime

end SingularityLab.Geometry
