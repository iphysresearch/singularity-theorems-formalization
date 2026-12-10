import SingularityLab.Geometry.Causal

/-!
# SG-02 closeout 5b: timelike non-maximality from a negative (piecewise) index form

For a unit, future-directed timelike space-time geodesic `γ` and an arbitrary closed segment
`[τ 0, τ n] ⊆ I` (no chart condition), a **piecewise smooth** variation field — smooth fields
`V k` on the pieces `[τ k, τ (k+1)]`, matching at the junctions, vanishing at the ends, orthogonal
to `γ'` — with negative total index `∑ₖ I_{[τ k, τ (k+1)]}(V k) < 0` produces, for some `s ≠ 0`,
the piecewise curve `t ↦ exp_{γ(t)}(s V_k(t))`, which

* has the same end points `γ(τ 0)`, `γ(τ n)` and is continuous at the junctions;
* is future-directed timelike on every closed piece;
* has **strictly larger proper time** than `γ` (`exists_longer_pw`).

The proof is the real second variation of proper time (`length_variation_fixed`:
`L'(0) = 0`, `L''(0) = −∑ I_k > 0`), the strict second-derivative test, and the uniform control of
the causal character and time orientation on the compact segment (`expVar_future`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Uniform time orientation of the varied curves.**  If `γ` has causal, nonzero,
future-directed velocity on `[a,b]`, then for `|s|` small every causal nonzero velocity of the
`t`-curves of `expVar γ V Z` over `[a,b]` is future-directed. -/
theorem expVar_future {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hsub : Icc a b ⊆ I) {V Z : ℝ → E}
    (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ V) t)
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ Z) t)
    (hcaus : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t ≤ 0) (hne : ∀ t ∈ Icc a b, vel (E := E) γ t ≠ 0)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      S.energyV (S.expVar γ V Z) (s, t) ≤ 0 → vel (E := E) (fun t => S.expVar γ V Z (s, t)) t ≠ 0 →
        S.IsFutureVec (S.expVar γ V Z (s, t)) (vel (fun t => S.expVar γ V Z (s, t)) t) := by
  classical
  set c := S.expVar γ V Z
  have hloc : ∀ t₁ ∈ Icc a b, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ ((0 : ℝ), t₁) ∈ N ∧
      ∀ q ∈ N, S.energyV c q ≤ 0 → vel (E := E) (fun t => c (q.1, t)) q.2 ≠ 0 →
        S.IsFutureVec (c q) (vel (fun t => c (q.1, t)) q.2) := by
    intro t₁ ht₁
    set e := chartAt E (γ t₁)
    have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
    obtain ⟨O, hOo, hOmem, hOI, hvar, hbase⟩ := S.expVar_local hγ (hsub ht₁) (hV t₁ ht₁) (hZ t₁ ht₁)
    set Fe := (S.metric e he).expVarC (fun t => e (γ t)) (rep e γ V) (rep e γ Z)
    have hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q :=
      fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
    set φ : ℝ × ℝ → ℝ := fun q => (S.metric e he).g (Fe q) (S.timeField e he (Fe q))
      (fderiv ℝ Fe q (0, 1))
    have hFt : ∀ q ∈ O, Fe q ∈ e.target := fun q hq => by
      have := hvar.mem_U q hq; rwa [S.domain] at this
    have hφc : ∀ q ∈ O, ContinuousAt φ q := fun q hq => by
      have hF := (hvar.contDiffAt q hq).continuousAt
      have hg : ContinuousAt (fun q => (S.metric e he).g (Fe q)) q :=
        ContinuousAt.comp (g := (S.metric e he).g) (f := Fe) (x := q)
          ((S.metric e he).contDiffAt_g (hvar.mem_U q hq)).continuousAt hF
      have hT : ContinuousAt (fun q => S.timeField e he (Fe q)) q :=
        ContinuousAt.comp (g := S.timeField e he) (f := Fe) (x := q)
          ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hFt q hq))) hF
      have hD : ContinuousAt (fun q => fderiv ℝ Fe q (0, 1)) q :=
        ((hvar.contDiffAt q hq).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
      exact (hg.clm_apply hT).clm_apply hD
    -- negativity of `φ` along the base slice
    have hφ0 : φ (0, t₁) < 0 := by
      obtain ⟨hF0, -, -⟩ := hbase t₁ hOmem
      have hcd := hγ.curveDiffAt S (hsub ht₁)
      have hT : fderiv ℝ Fe (0, t₁) (0, 1) = rep e γ (vel γ) t₁ := by
        rw [← hvar.deriv_snd hOmem]
        have hbev : (fun τ => Fe (0, τ)) =ᶠ[𝓝 t₁] fun τ => e (γ τ) :=
          (hvar.eventually_mem_snd hOmem).mono fun τ hτ => (hbase τ hτ).1
        rw [hbev.deriv_eq, deriv_chart hcd he (mem_chart_source E (γ t₁))]
      simp only [φ, hF0, hT]
      exact (S.isFutureVec_iff_chart (hcaus t₁ ht₁) (hne t₁ ht₁) he (mem_chart_source E _)).1
        (hfut t₁ ht₁)
    refine ⟨O ∩ φ ⁻¹' Iio 0, ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hφc q hq).continuousWithinAt) hOo isOpen_Iio, ⟨hOmem, hφ0⟩,
      fun q hq hcq hvq => ?_⟩
    obtain ⟨hcd, hder⟩ := S.curve_of_chart he hmem hvar hq.1
    have hmemq := hmem q hq.1
    rw [S.isFutureVec_iff_chart hcq hvq he hmemq.1]
    have h1 := deriv_chart hcd he hmemq.1
    rw [hder] at h1
    have := hq.2
    simp only [mem_preimage, mem_Iio, φ] at this
    rw [← hmemq.2, h1] at this
    exact this
  choose N hNo hNmem hNfut using hloc
  set N' : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), N t₁ h
  have hN'o : IsOpen N' := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hNo t₁ h
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hNmem t ht⟩⟩
  refine ⟨δ, hδ, fun s hs t ht hcq hvq => ?_⟩
  have := hδN s hs t ht
  simp only [N', mem_iUnion] at this
  obtain ⟨t₁, h, hq⟩ := this
  exact hNfut t₁ h (s, t) hq hcq hvq

/-- **Uniform `C¹` regularity of the varied curves** (SG-03 addition).  For `|s|` small, every
`t`-curve of `expVar γ V Z` is continuous and `C¹` in the preferred chart at every `t ∈ [a,b]`. -/
theorem expVar_c1 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {a b : ℝ}
    (hsub : Icc a b ⊆ I) {V Z : ℝ → E}
    (hV : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ V) t)
    (hZ : ∀ t ∈ Icc a b, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ Z) t) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      ContinuousAt (fun t => S.expVar γ V Z (s, t)) t ∧
      ContDiffAt ℝ 1 (fun t' => chartAt E (S.expVar γ V Z (s, t)) (S.expVar γ V Z (s, t'))) t := by
  classical
  set c := S.expVar γ V Z
  have hloc : ∀ t₁ ∈ Icc a b, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ ((0 : ℝ), t₁) ∈ N ∧
      ∀ q ∈ N, ContinuousAt (fun t => c (q.1, t)) q.2 ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (c q) (c (q.1, t'))) q.2 := by
    intro t₁ ht₁
    set e := chartAt E (γ t₁)
    have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
    obtain ⟨O, hOo, hOmem, hOI, hvar, -⟩ := S.expVar_local hγ (hsub ht₁) (hV t₁ ht₁) (hZ t₁ ht₁)
    set Fe := (S.metric e he).expVarC (fun t => e (γ t)) (rep e γ V) (rep e γ Z)
    have hmem : ∀ q ∈ O, c q ∈ e.source ∧ e (c q) = Fe q :=
      fun q hq => ⟨(hOI q hq).2.2.1, (hOI q hq).2.2.2⟩
    refine ⟨O, hOo, hOmem, fun q hq => ?_⟩
    obtain ⟨s, t⟩ := q
    have hcd := (S.curve_of_chart he hmem hvar hq).1
    have hev : (fun τ => e (c (s, τ))) =ᶠ[𝓝 t] fun τ => Fe (s, τ) :=
      (hvar.eventually_mem_snd hq).mono fun τ hτ => (hmem _ hτ).2
    have hFs : ContDiffAt ℝ 1 (fun τ => Fe (s, τ)) t :=
      ((hvar.contDiffAt _ hq).of_le (by norm_num)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)
    have hce : ContDiffAt ℝ 1 (fun τ => e (c (s, τ))) t := hFs.congr_of_eventuallyEq hev
    have hτ : ContDiffAt ℝ 1 (transition e (chartAt E (c (s, t)))) (e (c (s, t))) :=
      (transition_contDiffAt he (chart_mem_atlas E _)
        (mem_transition_source (hmem _ hq).1 (mem_chart_source E _))).of_le (by norm_num)
    exact ⟨hcd.1, (hτ.comp t hce).congr_of_eventuallyEq
      (chart_curve_eventuallyEq hcd.1 (hmem _ hq).1)⟩
  choose N hNo hNmem hNc using hloc
  set N' : Set (ℝ × ℝ) := ⋃ (t₁ : ℝ) (h : t₁ ∈ Icc a b), N t₁ h
  have hN'o : IsOpen N' := isOpen_iUnion fun t₁ => isOpen_iUnion fun h => hNo t₁ h
  obtain ⟨δ, hδ, hδN⟩ := exists_delta_of_open hN'o fun t ht =>
    mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, hNmem t ht⟩⟩
  refine ⟨δ, hδ, fun s hs t ht => ?_⟩
  have := hδN s hs t ht
  simp only [N', mem_iUnion] at this
  obtain ⟨t₁, h, hq⟩ := this
  exact hNc t₁ h (s, t) hq

/-- A positive number below finitely many positive numbers. -/
theorem exists_pos_le_all {n : ℕ} {f : ℕ → ℝ} (hf : ∀ k < n, 0 < f k) :
    ∃ δ > 0, ∀ k < n, δ ≤ f k := by
  induction n with
  | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun k hk => hf k (Nat.lt_succ_of_lt hk)
    refine ⟨min δ (f n), lt_min hδ (hf n (Nat.lt_succ_self n)), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact (min_le_left _ _).trans (hle k h)
    · rw [h]; exact min_le_right _ _

/-- **Timelike non-maximality from a negative piecewise index form**, with the `C¹` regularity
of the pieces (SG-03 strengthening; `exists_longer_pw` is the corollary without it). -/
theorem exists_longer_pw_c1 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {n : ℕ}
    {τ : ℕ → ℝ} (hτ : ∀ k < n, τ k ≤ τ (k + 1)) (hsub : Icc (τ 0) (τ n) ⊆ I)
    (hunit : ∀ t ∈ Icc (τ 0) (τ n), S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc (τ 0) (τ n), S.IsFutureVec (γ t) (vel γ t)) {V : ℕ → ℝ → E}
    (hV : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ (V k)) t)
    (hperp : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.gA γ (S.covDA γ (V k)) (vel γ) t = 0)
    (hjunc : ∀ k, k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1)))
    (hstart : V 0 (τ 0) = 0) (hend : V (n - 1) (τ n) = 0)
    (hneg : ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0) :
    ∃ s : ℝ, s ≠ 0 ∧
      (∀ k < n, S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (fun _ => 0) (s, t))
        (τ k) (τ (k + 1))) ∧
      (∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        ContinuousAt (fun t => S.expVar γ (V k) (fun _ => 0) (s, t)) t ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (S.expVar γ (V k) (fun _ => 0) (s, t))
          (S.expVar γ (V k) (fun _ => 0) (s, t'))) t) ∧
      S.expVar γ (V 0) (fun _ => 0) (s, τ 0) = γ (τ 0) ∧
      S.expVar γ (V (n - 1)) (fun _ => 0) (s, τ n) = γ (τ n) ∧
      (∀ k, k + 1 < n → S.expVar γ (V k) (fun _ => 0) (s, τ (k + 1)) =
        S.expVar γ (V (k + 1)) (fun _ => 0) (s, τ (k + 1))) ∧
      S.properTime γ (τ 0) (τ n) <
        ∑ k ∈ Finset.range n,
          S.properTime (fun t => S.expVar γ (V k) (fun _ => 0) (s, t)) (τ k) (τ (k + 1)) := by
  classical
  have hmono : ∀ k ≤ n, τ 0 ≤ τ k ∧ τ k ≤ τ n := by
    have h1 : ∀ k ≤ n, τ 0 ≤ τ k := by
      intro k hk
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hτ k hk)
    have h2 : ∀ j ≤ n, ∀ k ≤ j, τ k ≤ τ j := by
      intro j hj k hkj
      induction j with
      | zero => rw [Nat.le_zero.1 hkj]
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hkj) with h | h
        · exact (ih (Nat.le_of_succ_le hj) (Nat.lt_succ_iff.1 h)).trans (hτ j hj)
        · rw [h]
    exact fun k hk => ⟨h1 k hk, h2 n le_rfl k hk⟩
  have hpiece : ∀ k < n, Icc (τ k) (τ (k + 1)) ⊆ Icc (τ 0) (τ n) := fun k hk =>
    Icc_subset_Icc (hmono k hk.le).1 (hmono (k + 1) hk).2
  set c := fun k => S.expVar γ (V k) (fun _ => (0 : E))
  have hzero : ∀ t, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ (fun _ => (0 : E))) t := fun t => by
    have : rep (chartAt E (γ t)) γ (fun _ => (0 : E)) = fun _ => 0 := funext fun r => by simp [rep]
    rw [this]; exact contDiffAt_const
  -- second variation and orientation on every piece (total choice functions)
  have hvar : ∀ k, ∃ δk > 0, ∃ L₁k : ℝ → ℝ, k < n →
      (∀ s ∈ Icc (-δk) δk, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.energyV (c k) (s, t) < 0 ∧
        CurveDiffAt (E := E) (fun t => c k (s, t)) t) ∧
      (∀ s ∈ Ioo (-δk) δk, HasDerivAt
        (fun s => S.properTime (fun t => c k (s, t)) (τ k) (τ (k + 1))) (L₁k s) s) ∧
      L₁k 0 = 0 ∧ HasDerivAt L₁k (-S.indexA γ (V k) (τ k) (τ (k + 1))) 0 ∧
      (∀ s ∈ Icc (-δk) δk, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.energyV (c k) (s, t) ≤ 0 →
        vel (E := E) (fun t => c k (s, t)) t ≠ 0 →
        S.IsFutureVec (c k (s, t)) (vel (fun t => c k (s, t)) t)) ∧
      (∀ s ∈ Icc (-δk) δk, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        ContinuousAt (fun t => c k (s, t)) t ∧
        ContDiffAt ℝ 1 (fun t' => chartAt E (c k (s, t)) (c k (s, t'))) t) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨δ₁, hδ₁, hE, L₁k, hL, hL0, hLd⟩ := S.length_variation_fixed hγ (hτ k hk)
        ((hpiece k hk).trans hsub) (fun t ht => hunit t (hpiece k hk ht)) (hV k hk) (hperp k hk)
      obtain ⟨δ₂, hδ₂, hF⟩ := S.expVar_future hγ ((hpiece k hk).trans hsub) (hV k hk)
        (fun t _ => hzero t) (fun t ht => by rw [hunit t (hpiece k hk ht)]; norm_num)
        (fun t ht h => by
          have := hunit t (hpiece k hk ht)
          rw [show S.gA γ (vel γ) (vel γ) t = 0 by simp [gA, h]] at this; norm_num at this)
        (fun t ht => hfut t (hpiece k hk ht))
      obtain ⟨δ₃, hδ₃, hC⟩ := S.expVar_c1 hγ ((hpiece k hk).trans hsub) (hV k hk)
        (fun t _ => hzero t)
      set δm := min δ₁ (min δ₂ δ₃)
      have hm1 : δm ≤ δ₁ := min_le_left _ _
      have hm2 : δm ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hm3 : δm ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
      have hδm : 0 < δm := lt_min hδ₁ (lt_min hδ₂ hδ₃)
      have h1 : Icc (-δm) δm ⊆ Icc (-δ₁) δ₁ := Icc_subset_Icc (by linarith) hm1
      have h2 : Icc (-δm) δm ⊆ Icc (-δ₂) δ₂ := Icc_subset_Icc (by linarith) hm2
      have h3 : Ioo (-δm) δm ⊆ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith) hm1
      have h4 : Icc (-δm) δm ⊆ Icc (-δ₃) δ₃ := Icc_subset_Icc (by linarith) hm3
      exact ⟨δm, hδm, L₁k, fun _ => ⟨fun s hs => hE s (h1 hs),
        fun s hs => hL s (h3 hs), hL0, hLd, fun s hs => hF s (h2 hs), fun s hs => hC s (h4 hs)⟩⟩
    · exact ⟨1, one_pos, 0, fun h => absurd h hk⟩
  choose δ hδ L₁ hprop using hvar
  obtain ⟨d, hd, hdle⟩ := exists_pos_le_all (n := n) (f := δ) fun k _ => hδ k
  have hIoo : ∀ k < n, ∀ s ∈ Ioo (-d) d, s ∈ Ioo (-δ k) (δ k) := fun k hk s hs =>
    ⟨by linarith [hs.1, hdle k hk], by linarith [hs.2, hdle k hk]⟩
  have hIcc : ∀ k < n, ∀ s ∈ Icc (-d) d, s ∈ Icc (-δ k) (δ k) := fun k hk s hs =>
    ⟨by linarith [hs.1, hdle k hk], by linarith [hs.2, hdle k hk]⟩
  set L : ℝ → ℝ := fun s =>
    ∑ k ∈ Finset.range n, S.properTime (fun t => c k (s, t)) (τ k) (τ (k + 1))
  have hLd : ∀ s ∈ Ioo (-d) d, HasDerivAt L (∑ k ∈ Finset.range n, L₁ k s) s := fun s hs =>
    HasDerivAt.fun_sum fun k hk =>
      ((hprop k (Finset.mem_range.1 hk)).2.1 s (hIoo k (Finset.mem_range.1 hk) s hs))
  have hL0 : ∑ k ∈ Finset.range n, L₁ k 0 = 0 :=
    Finset.sum_eq_zero fun k hk => (hprop k (Finset.mem_range.1 hk)).2.2.1
  have hLdd : HasDerivAt (fun s => ∑ k ∈ Finset.range n, L₁ k s)
      (∑ k ∈ Finset.range n, -S.indexA γ (V k) (τ k) (τ (k + 1))) 0 :=
    HasDerivAt.fun_sum fun k hk => (hprop k (Finset.mem_range.1 hk)).2.2.2.1
  have hpos : 0 < ∑ k ∈ Finset.range n, -S.indexA γ (V k) (τ k) (τ (k + 1)) := by
    rw [Finset.sum_neg_distrib]; linarith
  obtain ⟨ε, hε, hgt⟩ := lt_of_deriv2_pos hd hLd hL0 hpos hLdd
  set s : ℝ := min ε d / 2
  have hm : 0 < min ε d := lt_min hε hd
  have hs0 : 0 < s := half_pos hm
  have hslt : s < min ε d := half_lt_self hm
  have hsε : |s| < ε := by
    rw [abs_of_pos hs0]; exact hslt.trans_le (min_le_left _ _)
  have hsd : s ∈ Icc (-d) d := ⟨by linarith, (hslt.trans_le (min_le_right _ _)).le⟩
  -- proper time of `γ` itself
  have hpt : ∀ α β, α ≤ β → Icc α β ⊆ Icc (τ 0) (τ n) → S.properTime γ α β = β - α := by
    intro α β hαβ hαβs
    simp only [properTime]
    rw [integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
      rw [uIcc_of_le hαβ] at ht; simp [hunit t (hαβs ht)]]
    simp
  have hL0val : L 0 = S.properTime γ (τ 0) (τ n) := by
    simp only [L, c, S.expVar_slice_zero]
    rw [Finset.sum_congr rfl fun k hk => hpt (τ k) (τ (k + 1)) (hτ k (Finset.mem_range.1 hk))
      (hpiece k (Finset.mem_range.1 hk)), Finset.sum_range_sub (fun k => τ k),
      hpt (τ 0) (τ n) (hmono n le_rfl).1 subset_rfl]
  refine ⟨s, hs0.ne', fun k hk t ht => ?_,
    fun k hk t ht => (hprop k hk).2.2.2.2.2 s (hIcc k hk s hsd) t ht, ?_, ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨hE, hcd⟩ := (hprop k hk).1 s (hIcc k hk s hsd) t ht
    have hv : vel (E := E) (fun t => c k (s, t)) t ≠ 0 := fun h => by
      have : S.energyV (c k) (s, t) = 0 := by simp [energyV, gA, h]
      linarith
    exact ⟨hcd, hE, (hprop k hk).2.2.2.2.1 s (hIcc k hk s hsd) t ht hE.le hv⟩
  · simp [expVar, hstart, S.expS_zero]
  · simp [expVar, hend, S.expS_zero]
  · simp only [expVar, hjunc k hk]
  · rw [← hL0val]; exact hgt s hs0.ne' hsε

/-- **Timelike non-maximality from a negative piecewise index form.** -/
theorem exists_longer_pw {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {n : ℕ}
    {τ : ℕ → ℝ} (hτ : ∀ k < n, τ k ≤ τ (k + 1)) (hsub : Icc (τ 0) (τ n) ⊆ I)
    (hunit : ∀ t ∈ Icc (τ 0) (τ n), S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc (τ 0) (τ n), S.IsFutureVec (γ t) (vel γ t)) {V : ℕ → ℝ → E}
    (hV : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ (V k)) t)
    (hperp : ∀ k < n, ∀ t ∈ Icc (τ k) (τ (k + 1)), S.gA γ (S.covDA γ (V k)) (vel γ) t = 0)
    (hjunc : ∀ k, k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1)))
    (hstart : V 0 (τ 0) = 0) (hend : V (n - 1) (τ n) = 0)
    (hneg : ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0) :
    ∃ s : ℝ, s ≠ 0 ∧
      (∀ k < n, S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (fun _ => 0) (s, t))
        (τ k) (τ (k + 1))) ∧
      S.expVar γ (V 0) (fun _ => 0) (s, τ 0) = γ (τ 0) ∧
      S.expVar γ (V (n - 1)) (fun _ => 0) (s, τ n) = γ (τ n) ∧
      (∀ k, k + 1 < n → S.expVar γ (V k) (fun _ => 0) (s, τ (k + 1)) =
        S.expVar γ (V (k + 1)) (fun _ => 0) (s, τ (k + 1))) ∧
      S.properTime γ (τ 0) (τ n) <
        ∑ k ∈ Finset.range n,
          S.properTime (fun t => S.expVar γ (V k) (fun _ => 0) (s, t)) (τ k) (τ (k + 1)) := by
  obtain ⟨s, hs, h1, -, h2⟩ := S.exists_longer_pw_c1 hγ hτ hsub hunit hfut hV hperp hjunc hstart
    hend hneg
  exact ⟨s, hs, h1, h2⟩

end LorentzSpacetime

end SingularityLab.Geometry
