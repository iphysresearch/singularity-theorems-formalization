import SingularityLab.Geometry.NullNonMax
import SingularityLab.Geometry.ChartCausal

/-!
# SG-03 A3: SG-02 comparison curves as curves of the standard class

* `IsSpacetimeGeodesic.c1At`: a space-time geodesic is `C¹` (indeed `C^∞`) at every parameter;
  `IsSpacetimeGeodesic.isPiece`: on `[a,b] ⊆ I` with velocities in a cone field, it is a piece.
* `glueN`: concatenation of finitely many pieces on consecutive (possibly degenerate) intervals;
  `glueN_spec`: the glued curve is piecewise `C¹`, has the right end points, and its proper time is
  the sum of the proper times of the pieces.
* `exists_longer_curve_of_conjugate`: an interior conjugate pair on a unit future timelike geodesic
  segment gives a **piecewise `C¹` future timelike curve** (standard class `IsTimelikeCurve`) with
  the same end points and strictly larger proper time (from `not_maximal_of_conjugate_c1`).
* `chron_of_conjugate_null`: an interior conjugate pair on a future null geodesic segment gives
  `γ a ≪ γ b` (from `timelike_of_conjugate_null_c1`).

The end-point buffer `t₁ < b` of SG-02 is kept.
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
variable (S : LorentzSpacetime E X)

/-! ### Geodesics as curves -/

theorem IsSpacetimeGeodesic.c1At {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : C1At (E := E) γ t := by
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t ht
  refine c1At_of_chart (h.continuousAt S ht) he (hKe t htK) ?_
  exact ((hgeo.contDiffOn).contDiffAt (hgeo.isOpen.mem_nhds htK)).of_le (by norm_num)

theorem IsSpacetimeGeodesic.isPiece {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {K : X → E → Prop} {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hK : ∀ t ∈ Icc a b, K (γ t) (vel γ t)) : IsPiece K γ a b :=
  ⟨hab, fun _ ht => h.c1At S (hsub ht), hK⟩

theorem IsSpacetimeGeodesic.isTimelikeCurve {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hK : ∀ t ∈ Icc a b, S.TCone (γ t) (vel γ t)) : S.IsTimelikeCurve γ a b :=
  PW.piece γ (h.isPiece S hab hsub hK) fun _ _ => rfl

theorem IsSpacetimeGeodesic.isCausalCurve {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hK : ∀ t ∈ Icc a b, S.CCone (γ t) (vel γ t)) : S.IsCausalCurve γ a b :=
  PW.piece γ (h.isPiece S hab hsub hK) fun _ _ => rfl

/-! ### Finite concatenation -/

/-- Concatenation of the pieces `σ 0, …, σ (m-1)` on `[τ 0, τ 1], …, [τ (m-1), τ m]`. -/
noncomputable def glueN (τ : ℕ → ℝ) (σ : ℕ → ℝ → X) : ℕ → ℝ → X
  | 0 => σ 0
  | m + 1 => fun t => if t ≤ τ m then glueN τ σ m t else σ m t

theorem intervalIntegrable_ptInt_of {K : X → E → Prop} {c : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (h : a < b → PW (IsPiece K) c a b) : IntervalIntegrable (S.ptInt c) volume a b := by
  rcases eq_or_lt_of_le hab with h' | h'
  · subst h'; exact IntervalIntegrable.refl
  · exact S.pw_intervalIntegrable_ptInt (h h')

theorem glueN_spec {K : X → E → Prop} {n : ℕ} {τ : ℕ → ℝ} {σ : ℕ → ℝ → X}
    (hmono : ∀ k < n, τ k ≤ τ (k + 1))
    (hpiece : ∀ k < n, τ k < τ (k + 1) → IsPiece K (σ k) (τ k) (τ (k + 1)))
    (hjunc : ∀ k, k + 1 < n → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) :
    ∀ m, 1 ≤ m → m ≤ n → τ 0 ≤ τ m ∧
      (τ 0 < τ m → PW (IsPiece K) (glueN τ σ m) (τ 0) (τ m)) ∧
      glueN τ σ m (τ 0) = σ 0 (τ 0) ∧ glueN τ σ m (τ m) = σ (m - 1) (τ m) ∧
      S.properTime (glueN τ σ m) (τ 0) (τ m) =
        ∑ k ∈ Finset.range m, S.properTime (σ k) (τ k) (τ (k + 1)) := by
  intro m hm1 hmn
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have hg : glueN τ σ 1 = σ 0 := funext fun t => by simp [glueN]
      refine ⟨hmono 0 (by omega), fun h => ?_, by rw [hg], by rw [hg], by rw [hg]; simp⟩
      rw [hg]; exact PW.piece _ (hpiece 0 (by omega) h) fun _ _ => rfl
    obtain ⟨h0m, hpw, hst, hen, hpt⟩ := ih hm0 (by omega)
    have hmm : τ m ≤ τ (m + 1) := hmono m (by omega)
    have hj : σ (m - 1) (τ m) = σ m (τ m) := by
      have := hjunc (m - 1) (by omega)
      rwa [Nat.sub_add_cancel hm0] at this
    have hgl : ∀ t, glueN τ σ (m + 1) t = if t ≤ τ m then glueN τ σ m t else σ m t :=
      fun t => rfl
    have hA : EqOn (glueN τ σ (m + 1)) (glueN τ σ m) (Icc (τ 0) (τ m)) := fun t ht => by
      rw [hgl]; simp [ht.2]
    have hB : EqOn (glueN τ σ (m + 1)) (σ m) (Icc (τ m) (τ (m + 1))) := fun t ht => by
      rw [hgl]
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simp [hen, hj]
      · simp [not_le.2 h]
    have hpwA : τ 0 < τ m → PW (IsPiece K) (glueN τ σ (m + 1)) (τ 0) (τ m) := fun h =>
      PW.congr IsPiece.lt' (hpw h) fun t ht => (hA ht).symm
    have hpwB : τ m < τ (m + 1) → PW (IsPiece K) (glueN τ σ (m + 1)) (τ m) (τ (m + 1)) :=
      fun h => PW.piece _ (hpiece m (by omega) h) hB
    refine ⟨h0m.trans hmm, fun h => ?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le h0m with h0 | h0
      · rcases eq_or_lt_of_le hmm with h1 | h1
        · exact absurd h (by rw [h0, h1]; exact lt_irrefl _)
        · rw [h0]; exact hpwB h1
      · rcases eq_or_lt_of_le hmm with h1 | h1
        · rw [← h1]; exact hpwA h0
        · exact PW.trans (hpwA h0) (hpwB h1)
    · rw [hA ⟨le_rfl, h0m⟩, hst]
    · rw [hB ⟨hmm, le_rfl⟩]; simp
    · rw [properTime_eq_ptInt, ← intervalIntegral.integral_add_adjacent_intervals
        (S.intervalIntegrable_ptInt_of h0m hpwA) (S.intervalIntegrable_ptInt_of hmm hpwB)]
      rw [← properTime_eq_ptInt, ← properTime_eq_ptInt, S.properTime_congr h0m hA,
        S.properTime_congr hmm hB, hpt, Finset.sum_range_succ]

/-! ### SG-02 comparison curves in the standard class -/

theorem isPiece_of_futureTimelikeOn {σ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hf : S.IsFutureTimelikeOn σ a b)
    (hc : ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun t' => chartAt E (σ t) (σ t')) t) :
    IsPiece S.TCone σ a b :=
  ⟨hab, hc, fun t ht => ⟨(hf t ht).2.1, (hf t ht).2.2⟩⟩

/-- **Interior conjugate pair ⇒ strictly longer standard timelike curve** (timelike case). -/
theorem exists_longer_curve_of_conjugate {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀)
    (ht₁b : t₁ < b) (hconj : S.IsConjugateAlong γ I t₀ t₁)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ c : ℝ → X, S.IsTimelikeCurve c a b ∧ c a = γ a ∧ c b = γ b ∧
      S.properTime γ a b < S.properTime c a b := by
  obtain ⟨τ, σ, h0, h3, hm, hf, hc1, hs, he, hj, hl⟩ :=
    S.not_maximal_of_conjugate_c1 hγ hsub hat₀ ht₁b hconj hunit hfut
  subst h0 h3
  have hab : τ 0 < τ 3 := by linarith [hconj.2.2.2.1]
  obtain ⟨-, hpw, hst, hen, hpt⟩ := S.glueN_spec (K := S.TCone) (n := 3) hm
    (fun k hk hlt => S.isPiece_of_futureTimelikeOn hlt (hf k hk) (hc1 k hk)) hj 3 (by omega) le_rfl
  exact ⟨glueN τ σ 3, hpw hab, hst.trans hs, hen.trans he, hpt ▸ hl⟩

/-- **Interior conjugate pair on a null geodesic ⇒ `γ a ≪ γ b`.** -/
theorem chron_of_conjugate_null {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀) (ht₁b : t₁ < b)
    (hconj : S.IsConjugateAlong γ I t₀ t₁) (hnull0 : S.gA γ (vel γ) (vel γ) t₀ = 0)
    (hne0 : vel (E := E) γ t₀ ≠ 0) (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    S.Chron (γ a) (γ b) := by
  obtain ⟨τ, σ, h0, h3, hm, hf, hc1, hs, he, hj⟩ :=
    S.timelike_of_conjugate_null_c1 hγ hsub hat₀ ht₁b hconj hnull0 hne0 hfut
  subst h0 h3
  have hab : τ 0 < τ 3 := by linarith [hconj.2.2.2.1]
  obtain ⟨-, hpw, hst, hen, -⟩ := S.glueN_spec (K := S.TCone) (n := 3) hm
    (fun k hk hlt => S.isPiece_of_futureTimelikeOn hlt (hf k hk) (hc1 k hk)) hj 3 (by omega) le_rfl
  exact ⟨glueN τ σ 3, τ 0, τ 3, hpw hab, hst.trans hs, hen.trans he⟩

end LorentzSpacetime

end SingularityLab.Geometry
