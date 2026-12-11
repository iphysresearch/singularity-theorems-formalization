import SingularityLab.Geometry.ChronStrong

/-!
# SG-03 C1: past-inextendible curves, non-imprisonment, following curves

* `PastRay K c`: `c` is a finite concatenation of `K`-pieces on every `[a, 0]`, `a < 0`;
  `NoPastEnd c`: **no past end point**, `¬ ∃ p, Tendsto c atBot (𝓝 p)`.
  `IsPastInextCausal c` / `IsPastInextTimelike c` combine the two.  The parameter half-line
  `(-∞, 0]` is a convention (a curve on `(α, 0]` can be brought to it by a monotone `C¹`
  reparametrisation; that general reparametrisation is not formalised, only affine ones are,
  and nothing here uses it); inextendibility is the topological "no end point" condition (never
  "finite parameter" or "leaving a chart").
* `PastRay.tendsto_of_frequently` (**non-imprisonment**): if strong causality holds at a cluster
  point `p` of a past causal ray as `t → -∞`, the ray converges to `p`.  Hence in a strongly
  causal space-time a past-inextendible causal curve has no cluster point at its past end and
  eventually leaves every compact set.
* `pastRay_of_pieces`, `PastRay.append`, `PastRay.shift`: infinite and finite concatenation.
* `exists_uniform_charts`: local causal chart balls `(L y).OB (ρ y) ∋ y` that are locally
  uniform: every `p` has a neighbourhood `W` with `W ⊆ (L y).OB (ρ y)` for all `y ∈ W`
  (proved with an auxiliary compatible metric, which does not appear in the statement).
* `exists_pastInextTimelike`: every point is the future end point of a past-inextendible
  timelike curve (chart-line steps leaving locally uniform chart balls).
* `exists_following`: a past-inextendible causal curve `c` and `c 0 ≪ d` give a
  past-inextendible timelike curve from `d` every point of which lies in `I⁺(c)`.
* `TL x y ℓ`: a timelike curve from `x` to `y` of proper time `> ℓ`; push-up with length
  (`Caus.trans_TL`, `TL.trans_caus`).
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

/-! ### Rays (no metric needed) -/

/-- `c` is piecewise `K` on every `[a, 0]`, `a < 0`. -/
def PastRay (K : X → E → Prop) (c : ℝ → X) : Prop := ∀ a < 0, PW (IsPiece K) c a 0

/-- No past end point. -/
def NoPastEnd (c : ℝ → X) : Prop := ¬ ∃ p : X, Tendsto c atBot (𝓝 p)

/-- Cone conditions invariant under positive rescaling. -/
def ConeScale (K : X → E → Prop) : Prop := ∀ x v (l : ℝ), 0 < l → K x v → K x (l • v)

theorem pw_shift {K : X → E → Prop} (hK : ConeScale K) {c : ℝ → X} {a b : ℝ}
    (h : PW (IsPiece K) c a b) (m : ℝ) :
    PW (IsPiece K) (fun t => c (t + m)) (a - m) (b - m) := by
  have := PW.comp_affine (l := 1) (m := m) one_pos
    (fun σ a b hp => hp.comp_affine (fun x v l hl hv => hK x v l hl hv) one_pos) h
  simpa using this

theorem PastRay.mono {K K' : X → E → Prop} (hKK : ∀ x v, K x v → K' x v) {c : ℝ → X}
    (h : PastRay K c) : PastRay K' c := fun a ha =>
  PW.mono (fun _ _ _ hp => hp.mono hKK) (h a ha)

theorem PastRay.shift {K : X → E → Prop} (hK : ConeScale K) {c : ℝ → X} (h : PastRay K c)
    {s : ℝ} (hs : s ≤ 0) : PastRay K (fun t => c (t + s)) := by
  intro a ha
  have h2 := (h (a + s) (by linarith)).restrict IsPiece.restrict' le_rfl (by linarith) hs
  simpa using pw_shift hK h2 s

theorem NoPastEnd.shift {c : ℝ → X} (h : NoPastEnd c) (s : ℝ) :
    NoPastEnd (fun t => c (t + s)) := by
  rintro ⟨p, hp⟩
  refine h ⟨p, ?_⟩
  have := hp.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)
  simpa [Function.comp_def] using this

/-- Infinite concatenation of pieces given on `[-(k+1), -k]`. -/
theorem pastRay_of_pieces {K : X → E → Prop} (κ : ℕ → ℝ → X)
    (hκ : ∀ k : ℕ, PW (IsPiece K) (κ k) (-((k : ℝ) + 1)) (-(k : ℝ)))
    (hmatch : ∀ k : ℕ, κ (k + 1) (-((k : ℝ) + 1)) = κ k (-((k : ℝ) + 1))) :
    (∀ k : ℕ, EqOn (fun t => κ ⌊-t⌋₊ t) (κ k) (Icc (-((k : ℝ) + 1)) (-(k : ℝ)))) ∧
      PastRay K (fun t => κ ⌊-t⌋₊ t) := by
  have heq : ∀ k : ℕ, EqOn (fun t => κ ⌊-t⌋₊ t) (κ k) (Icc (-((k : ℝ) + 1)) (-(k : ℝ))) := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hfl : ⌊-(-((k : ℝ) + 1))⌋₊ = k + 1 := by
        rw [Nat.floor_eq_iff (by rw [neg_neg]; positivity)]
        push_cast; constructor <;> linarith
      simp only [hfl]; exact hmatch k
    · have hfl : ⌊-t⌋₊ = k := by
        rw [Nat.floor_eq_iff (by linarith [ht.2])]
        constructor <;> linarith [ht.2]
      simp only [hfl]
  refine ⟨heq, ?_⟩
  have hn : ∀ n : ℕ, PW (IsPiece K) (fun t => κ ⌊-t⌋₊ t) (-((n : ℝ) + 1)) 0 := by
    intro n
    induction n with
    | zero =>
      have := (hκ 0).congr IsPiece.lt' (fun t ht => (heq 0 ht).symm)
      simpa using this
    | succ n ih =>
      have h1 := (hκ (n + 1)).congr IsPiece.lt' (fun t ht => (heq (n + 1) ht).symm)
      push_cast at h1 ⊢
      exact h1.trans ih
  intro a ha
  obtain ⟨n, hn'⟩ := exists_nat_gt (-a)
  exact (hn n).restrict IsPiece.restrict' (by linarith) ha le_rfl

/-- Concatenation of a curve on `[a, b]` with a past ray ending at its start. -/
noncomputable def appendRay (κ : ℝ → X) (a b : ℝ) (c : ℝ → X) : ℝ → X :=
  fun t => if t ≤ a - b then c (t - (a - b)) else κ (t + b)

theorem appendRay_of_le {κ c : ℝ → X} {a b t : ℝ} (ht : t ≤ a - b) :
    appendRay κ a b c t = c (t - (a - b)) := by simp [appendRay, ht]

theorem appendRay_of_lt {κ c : ℝ → X} {a b t : ℝ} (ht : a - b < t) :
    appendRay κ a b c t = κ (t + b) := by simp [appendRay, not_le.2 ht]

theorem PastRay.append {K : X → E → Prop} (hK : ConeScale K) {κ c : ℝ → X} {a b : ℝ}
    (hκ : PW (IsPiece K) κ a b) (hc : PastRay K c) (hj : κ a = c 0) :
    PastRay K (appendRay κ a b c) := by
  have hab := hκ.lt IsPiece.lt'
  intro a' ha'
  have hκ' : PW (IsPiece K) (fun t => κ (t + b)) (a - b) 0 := by
    simpa using pw_shift hK hκ b
  rcases lt_or_ge a' (a - b) with h | h
  · have hc' : PW (IsPiece K) (fun t => c (t - (a - b))) a' (a - b) := by
      have := pw_shift hK (hc (a' - (a - b)) (by linarith)) (-(a - b))
      have e1 : a' - (a - b) - -(a - b) = a' := by ring
      have e2 : (0 : ℝ) - -(a - b) = a - b := by ring
      rw [e1, e2] at this
      exact this.congr IsPiece.lt' fun t _ => by simp only [sub_eq_add_neg]
    exact PW.glue IsPiece.lt' hc' hκ' (by simp [hj])
  · refine (hκ'.restrict IsPiece.restrict' h ha' le_rfl).congr IsPiece.lt' fun t ht => ?_
    rcases eq_or_lt_of_le (h.trans ht.1) with h' | h'
    · rw [appendRay_of_le h'.symm.le, ← h']; simp [hj]
    · rw [appendRay_of_lt h']

theorem NoPastEnd.append {c : ℝ → X} (hc : NoPastEnd c) (κ : ℝ → X) (a b : ℝ) :
    NoPastEnd (appendRay κ a b c) := by
  rintro ⟨p, hp⟩
  refine hc ⟨p, ?_⟩
  have h1 : (appendRay κ a b c) =ᶠ[atBot] fun t => c (t - (a - b)) := by
    filter_upwards [eventually_le_atBot (a - b)] with t ht
    exact appendRay_of_le ht
  have h2 := (hp.congr' h1).comp (tendsto_atBot_add_const_right atBot (a - b) tendsto_id)
  simpa [Function.comp_def] using h2

theorem appendRay_zero {κ c : ℝ → X} {a b : ℝ} (hab : a < b) : appendRay κ a b c 0 = κ b := by
  rw [appendRay_of_lt (by linarith)]; simp

variable (S : LorentzSpacetime E X)

/-- Past-inextendible causal curve ending at `c 0`. -/
def IsPastInextCausal (c : ℝ → X) : Prop := PastRay S.CCone c ∧ NoPastEnd c

/-- Past-inextendible timelike curve ending at `c 0`. -/
def IsPastInextTimelike (c : ℝ → X) : Prop := PastRay S.TCone c ∧ NoPastEnd c

theorem coneScale_tCone : ConeScale S.TCone := fun _ _ _ hl hv => hv.smul S hl

theorem coneScale_cCone : ConeScale S.CCone := fun _ _ _ hl hv => hv.smul S hl

variable {S}

theorem IsPastInextTimelike.causal {c : ℝ → X} (h : S.IsPastInextTimelike c) :
    S.IsPastInextCausal c := ⟨h.1.mono fun _ _ hv => hv.cCone S, h.2⟩

theorem IsPastInextCausal.curve {c : ℝ → X} (h : S.IsPastInextCausal c) {a : ℝ} (ha : a < 0) :
    S.IsCausalCurve c a 0 := h.1 a ha

theorem IsPastInextTimelike.curve {c : ℝ → X} (h : S.IsPastInextTimelike c) {a : ℝ}
    (ha : a < 0) : S.IsTimelikeCurve c a 0 := h.1 a ha

/-- Points of a past causal ray are causally related in parameter order. -/
theorem PastRay.caus {c : ℝ → X} (h : PastRay S.CCone c) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    S.Caus (c s) (c t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact Caus.refl _
  · exact Or.inr ⟨c, s, t, (h (s - 1) (by linarith)).restrict IsPiece.restrict' (by linarith)
      hlt ht, rfl, rfl⟩

theorem PastRay.chron {c : ℝ → X} (h : PastRay S.TCone c) {s t : ℝ} (hst : s < t) (ht : t ≤ 0) :
    S.Chron (c s) (c t) :=
  ⟨c, s, t, (h (s - 1) (by linarith)).restrict IsPiece.restrict' (by linarith) hst ht, rfl, rfl⟩

/-! ### Reparametrisation -/

theorem IsCausalCurve.reparam {c : ℝ → X} {a b : ℝ} (h : S.IsCausalCurve c a b) {a' b' : ℝ}
    (hab' : a' < b') :
    ∃ c' : ℝ → X, S.IsCausalCurve c' a' b' ∧ c' a' = c a ∧ c' b' = c b ∧
      (∀ t ∈ Icc a' b', ∃ s ∈ Icc a b, c' t = c s) ∧
      S.properTime c' a' b' = S.properTime c a b := by
  have hab := h.lt
  set l := (b - a) / (b' - a')
  have hl : 0 < l := div_pos (by linarith) (by linarith)
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hba' : b' - a' ≠ 0 := (sub_pos.2 hab').ne'
  set m := a - l * a'
  have e1 : (a - m) / l = a' := by simp only [m]; field_simp; ring
  have e2 : (b - m) / l = b' := by
    rw [div_eq_iff hl.ne']; simp only [m, l]; field_simp; ring
  have f1 : l * a' + m = a := by simp only [m]; ring
  have f2 : l * b' + m = b := by rw [← e2]; field_simp; ring
  have h' := h.comp_affine (l := l) (m := m) hl
  rw [e1, e2] at h'
  have hpt := S.properTime_comp_affine c hl m a b
  rw [e1, e2] at hpt
  refine ⟨fun t => c (l * t + m), h', by simp [f1], by simp [f2],
    fun t ht => ⟨l * t + m, ⟨?_, ?_⟩, rfl⟩, hpt⟩
  · rw [← f1]; nlinarith [ht.1]
  · rw [← f2]; nlinarith [ht.2]

theorem IsTimelikeCurve.reparam {c : ℝ → X} {a b : ℝ} (h : S.IsTimelikeCurve c a b) {a' b' : ℝ}
    (hab' : a' < b') :
    ∃ c' : ℝ → X, S.IsTimelikeCurve c' a' b' ∧ c' a' = c a ∧ c' b' = c b ∧
      (∀ t ∈ Icc a' b', ∃ s ∈ Icc a b, c' t = c s) ∧
      S.properTime c' a' b' = S.properTime c a b := by
  have hab := h.lt
  set l := (b - a) / (b' - a')
  have hl : 0 < l := div_pos (by linarith) (by linarith)
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hba' : b' - a' ≠ 0 := (sub_pos.2 hab').ne'
  set m := a - l * a'
  have e1 : (a - m) / l = a' := by simp only [m]; field_simp; ring
  have e2 : (b - m) / l = b' := by
    rw [div_eq_iff hl.ne']; simp only [m, l]; field_simp; ring
  have f1 : l * a' + m = a := by simp only [m]; ring
  have f2 : l * b' + m = b := by rw [← e2]; field_simp; ring
  have h' := h.comp_affine (l := l) (m := m) hl
  rw [e1, e2] at h'
  have hpt := S.properTime_comp_affine c hl m a b
  rw [e1, e2] at hpt
  refine ⟨fun t => c (l * t + m), h', by simp [f1], by simp [f2],
    fun t ht => ⟨l * t + m, ⟨?_, ?_⟩, rfl⟩, hpt⟩
  · rw [← f1]; nlinarith [ht.1]
  · rw [← f2]; nlinarith [ht.2]

/-! ### Non-imprisonment -/

/-- **Non-imprisonment.**  If strong causality holds at `p` and `p` is a cluster point of a past
causal ray as `t → -∞`, the ray converges to `p`. -/
theorem PastRay.tendsto_of_frequently {c : ℝ → X} (hc : PastRay S.CCone c) {p : X}
    (hsc : S.StronglyCausalAt p) (hfr : ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U) :
    Tendsto c atBot (𝓝 p) := by
  intro U hU
  obtain ⟨V, hV, -, hVc⟩ := hsc U hU
  obtain ⟨t₁, ht₁V, ht₁0⟩ := ((hfr V hV).and_eventually (eventually_le_atBot 0)).exists
  rw [Filter.mem_map, mem_atBot_sets]
  refine ⟨t₁, fun t ht => ?_⟩
  obtain ⟨t₂, ht₂V, ht₂⟩ := ((hfr V hV).and_eventually (eventually_lt_atBot t)).exists
  have hcurve : S.IsCausalCurve c t₂ t₁ :=
    (hc (t₂ - 1) (by linarith)).restrict IsPiece.restrict' (by linarith) (by linarith) ht₁0
  exact hVc c t₂ t₁ hcurve ht₂V ht₁V t ⟨ht₂.le, ht⟩

theorem IsPastInextCausal.not_frequently {c : ℝ → X} (hc : S.IsPastInextCausal c)
    (hsc : ∀ p, S.StronglyCausalAt p) (p : X) : ¬ ∀ U ∈ 𝓝 p, ∃ᶠ t in atBot, c t ∈ U :=
  fun hfr => hc.2 ⟨p, hc.1.tendsto_of_frequently (hsc p) hfr⟩

/-- A past-inextendible causal curve eventually leaves every compact set. -/
theorem IsPastInextCausal.eventually_not_mem {c : ℝ → X} (hc : S.IsPastInextCausal c)
    (hsc : ∀ p, S.StronglyCausalAt p) {Q : Set X} (hQ : IsCompact Q) :
    ∀ᶠ t in atBot, c t ∉ Q := by
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [not_not] at h
  obtain ⟨p, -, hp⟩ := hQ.exists_mapClusterPt_of_frequently h
  exact hc.not_frequently hsc p (mapClusterPt_iff_frequently.1 hp)

/-- A past-inextendible causal curve is not contained in a compact set. -/
theorem IsPastInextCausal.exists_not_mem {c : ℝ → X} (hc : S.IsPastInextCausal c)
    (hsc : ∀ p, S.StronglyCausalAt p) {Q : Set X} (hQ : IsCompact Q) (T : ℝ) :
    ∃ t ≤ T, c t ∉ Q :=
  ((hc.eventually_not_mem hsc hQ).and (eventually_le_atBot T)).exists.imp fun _ h => ⟨h.2, h.1⟩

theorem IsPastInextCausal.tendsto_cocompact {c : ℝ → X} (hc : S.IsPastInextCausal c)
    (hsc : ∀ p, S.StronglyCausalAt p) :
    Tendsto (fun n : ℕ => c (-(n : ℝ))) atTop (cocompact X) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
  have h1 := (hc.eventually_not_mem hsc hQ)
  have h2 : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually h1] with n hn
  exact hQs hn

/-! ### Locally uniform chart balls -/

variable (S) in
/-- **Locally uniform chart balls.** -/
theorem exists_uniform_charts :
    ∃ (q : X → X) (L : ∀ y, S.LCChart (q y)) (ρ : X → ℝ),
      (∀ y, 0 < ρ y ∧ ρ y < (L y).D.r ∧ y ∈ (L y).OB (ρ y)) ∧
      ∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ (L y).OB (ρ y) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set G : X → Set ℝ := fun y => {r | 0 < r ∧ r ≤ 1 ∧ ∃ (q : X) (L : S.LCChart q) (ρ : ℝ),
    0 < ρ ∧ ρ < L.D.r ∧ Metric.closedBall y r ⊆ L.OB ρ}
  have hGne : ∀ y, ∃ r, r ∈ G y := by
    intro y
    obtain ⟨L⟩ := S.exists_lcChart y
    have hρ : 0 < L.D.r / 2 := half_pos L.D.r_pos
    obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (L.OB_mem_nhds hρ)
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, y, L, _, hρ, half_lt_self L.D.r_pos,
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hrsub⟩
  have hGbdd : ∀ y, BddAbove (G y) := fun y => ⟨1, fun r hr => hr.2.1⟩
  have hRpos : ∀ y, 0 < sSup (G y) := fun y => by
    obtain ⟨r, hr⟩ := hGne y; exact lt_of_lt_of_le hr.1 (le_csSup (hGbdd y) hr)
  have hchoice : ∀ y, ∃ r ∈ G y, sSup (G y) / 2 < r := fun y =>
    exists_lt_of_lt_csSup (hGne y) (half_lt_self (hRpos y))
  choose r hrG hrlt using hchoice
  choose q L ρ hρ0 hρr hsub using fun y => (hrG y).2.2
  refine ⟨q, L, ρ, fun y => ⟨hρ0 y, hρr y, hsub y (Metric.mem_closedBall_self (hrG y).1.le)⟩,
    fun p => ?_⟩
  have hrp := (hrG p).1
  have hlow : ∀ y ∈ Metric.ball p (r p / 2), r p / 2 ≤ sSup (G y) := by
    intro y hy
    refine le_csSup (hGbdd y) ⟨half_pos hrp, (half_le_self hrp.le).trans (hrG p).2.1,
      q p, L p, ρ p, hρ0 p, hρr p, fun z hz => hsub p ?_⟩
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy
    calc dist z p ≤ dist z y + dist y p := dist_triangle _ _ _
      _ ≤ r p := by linarith
  refine ⟨Metric.ball p (r p / 8), Metric.ball_mem_nhds _ (by positivity), fun y hy z hz => ?_⟩
  have hy' : y ∈ Metric.ball p (r p / 2) :=
    Metric.ball_subset_ball (by linarith) hy
  have h1 := hlow y hy'
  have h2 := hrlt y
  refine hsub y ?_
  rw [Metric.mem_closedBall]
  rw [Metric.mem_ball] at hy hz
  calc dist z y ≤ dist z p + dist p y := dist_triangle _ _ _
    _ = dist z p + dist y p := by rw [dist_comm p y]
    _ ≤ r y := by linarith

/-! ### Existence of past-inextendible timelike curves -/

/-- From a point of a chart ball, a timelike chart line leaves the ball into the past. -/
theorem LCChart.exists_exit_line {p : X} (L : S.LCChart p) {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < L.D.r) {y : X} (hy : y ∈ L.OB ρ) :
    ∃ y' ∈ L.SB ρ, ∃ κ : ℝ → X, S.IsTimelikeCurve κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y ∧
      ∀ t ∈ Icc (-1 : ℝ) 0, κ t ∈ L.CB ρ := by
  classical
  set T := S.timeField L.e L.he (L.e p)
  have hTcone : S.ChartT L.e L.he (L.e p) T := L.hT (L.e p) (Metric.mem_ball_self L.D.r_pos)
  have hTne : T ≠ 0 := by
    intro h0; have := hTcone.1; rw [h0] at this; simp at this
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hTne
  set f : ℝ → ℝ := fun s => dist (L.e y - s • T) (L.e p)
  have hfc : Continuous f := by fun_prop
  have hf0 : f 0 < ρ := by simpa [f] using hy.2
  set A := {s : ℝ | 0 ≤ s ∧ ρ ≤ f s}
  have hAc : IsClosed A := isClosed_Ici.inter (isClosed_le continuous_const hfc)
  set s₀ := (ρ + dist (L.e y) (L.e p)) / ‖T‖
  have hs₀ : s₀ ∈ A := by
    have hpos : 0 ≤ s₀ := div_nonneg (by positivity) hTn.le
    refine ⟨hpos, ?_⟩
    have hnorm : ‖s₀ • T‖ = ρ + dist (L.e y) (L.e p) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, div_mul_cancel₀ _ hTn.ne']
    have := norm_sub_norm_le (s₀ • T) (L.e y - L.e p)
    simp only [f, dist_eq_norm] at this hnorm ⊢
    have e : L.e y - s₀ • T - L.e p = -(s₀ • T - (L.e y - L.e p)) := by abel
    rw [e, norm_neg]
    linarith
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1⟩
  set s₁ := sInf A
  have hs₁A : s₁ ∈ A := hAc.csInf_mem ⟨s₀, hs₀⟩ hAb
  have hs₁pos : 0 < s₁ := lt_of_le_of_ne hs₁A.1 fun h => by
    have := hs₁A.2; rw [← h] at this; linarith
  have hbefore : ∀ s ∈ Ico 0 s₁, f s < ρ := fun s hs => by
    by_contra h; push Not at h
    exact absurd (csInf_le hAb ⟨hs.1, h⟩) (not_le.2 hs.2)
  have hfs₁ : f s₁ = ρ := by
    refine le_antisymm ?_ hs₁A.2
    by_contra h; push Not at h
    have hev : ∀ᶠ s in 𝓝 s₁, ρ < f s := hfc.continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    have := hδs (y := max 0 (s₁ - δ / 2)) (by
      rw [Real.dist_eq, abs_lt]; constructor <;>
        [linarith [le_max_right 0 (s₁ - δ / 2)]; exact by
          rcases le_total 0 (s₁ - δ / 2) with h' | h'
          · rw [max_eq_right h']; linarith
          · rw [max_eq_left h']; linarith])
    have h2 := hbefore (max 0 (s₁ - δ / 2)) ⟨le_max_left _ _, max_lt hs₁pos (by linarith)⟩
    linarith
  have hle : ∀ s ∈ Icc 0 s₁, f s ≤ ρ := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, hfs₁]
    · exact (hbefore s ⟨hs.1, h⟩).le
  set z₀ := L.e y - s₁ • T
  have hpt : ∀ t ∈ Icc (-s₁) 0, z₀ + (t - -s₁) • T ∈ Metric.closedBall (L.e p) ρ := by
    intro t ht
    have e : z₀ + (t - -s₁) • T = L.e y - (-t) • T := by
      simp only [z₀]; rw [sub_neg_eq_add, add_smul]; simp only [neg_smul]; abel
    rw [e, Metric.mem_closedBall]
    exact hle (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hline := S.isPiece_chartLine L.he (a := -s₁) (b := 0) (by linarith) (y₀ := z₀) (u := T)
    (fun t ht => L.closedBall_sub hρr (hpt t ht))
    (fun t ht => L.hT _ (Metric.closedBall_subset_ball hρr (hpt t ht)))
  have hcurve : S.IsTimelikeCurve (fun t => L.e.symm (z₀ + (t - -s₁) • T)) (-s₁) 0 :=
    PW.piece _ hline fun _ _ => rfl
  obtain ⟨κ, hκ, hκa, hκb, hκimg, -⟩ := hcurve.reparam (show (-1 : ℝ) < 0 by norm_num)
  have hz₀ : z₀ ∈ Metric.sphere (L.e p) ρ := by
    rw [Metric.mem_sphere]; exact hfs₁
  refine ⟨L.e.symm z₀, ⟨z₀, hz₀, rfl⟩, κ, hκ, ?_, ?_, fun t ht => ?_⟩
  · rw [hκa]; simp
  · rw [hκb]; simp only [sub_neg_eq_add, zero_add, z₀, sub_add_cancel]; exact L.e.left_inv hy.1
  · obtain ⟨s, hs, hst⟩ := hκimg t ht
    rw [hst]; exact ⟨_, hpt s hs, rfl⟩

variable (S) in
/-- **Every point is the future end point of a past-inextendible timelike curve.** -/
theorem exists_pastInextTimelike (x : X) : ∃ c : ℝ → X, S.IsPastInextTimelike c ∧ c 0 = x := by
  classical
  obtain ⟨q, L, ρ, hL, hW⟩ := S.exists_uniform_charts
  have hstep : ∀ y : X, ∃ y' : X, y' ∉ (L y).OB (ρ y) ∧ ∃ κ : ℝ → X,
      S.IsTimelikeCurve κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y := by
    intro y
    obtain ⟨y', hy', κ, hκ, h1, h2, -⟩ := (L y).exists_exit_line (hL y).1 (hL y).2.1 (hL y).2.2
    exact ⟨y', (L y).not_mem_OB_of_SB (hL y).2.1 hy', κ, hκ, h1, h2⟩
  choose nx hnx κ hκ hκ1 hκ0 using hstep
  set y : ℕ → X := fun k => nx^[k] x
  set σ : ℕ → ℝ → X := fun k t => κ (y k) (t + k)
  have hσ : ∀ k : ℕ, S.IsTimelikeCurve (σ k) (-((k : ℝ) + 1)) (-(k : ℝ)) := fun k => by
    have := (hκ (y k)).shift (k : ℝ)
    have e1 : (-1 : ℝ) - k = -((k : ℝ) + 1) := by ring
    have e2 : (0 : ℝ) - k = -(k : ℝ) := by ring
    rw [e1, e2] at this; exact this
  have hmatch : ∀ k : ℕ, σ (k + 1) (-((k : ℝ) + 1)) = σ k (-((k : ℝ) + 1)) := fun k => by
    simp only [σ]
    rw [show -((k : ℝ) + 1) + ((k + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
      show -((k : ℝ) + 1) + (k : ℝ) = -1 by ring, hκ0, hκ1]
    simp only [y, Function.iterate_succ_apply']
  obtain ⟨heq, hray⟩ := pastRay_of_pieces σ hσ hmatch
  have hy : ∀ k : ℕ, (fun t => σ ⌊-t⌋₊ t) (-(k : ℝ)) = y k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩]; simp [σ, hκ0]
  refine ⟨_, ⟨hray, ?_⟩, by have := hy 0; simpa [y] using this⟩
  rintro ⟨p, hp⟩
  obtain ⟨W, hW', hWsub⟩ := hW p
  have hlim : Tendsto y atTop (𝓝 p) := by
    have := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    refine this.congr fun k => ?_
    simp only [Function.comp_def]; exact hy k
  have h1 : ∀ᶠ k in atTop, y k ∈ W := hlim hW'
  have h2 : ∀ᶠ k in atTop, y (k + 1) ∈ W := (tendsto_add_atTop_iff_nat 1).2 hlim hW'
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  apply hnx (y k)
  have : y (k + 1) = nx (y k) := by simp only [y, Function.iterate_succ_apply']
  rw [← this]
  exact hWsub (y k) hk1 hk2

/-! ### Following curves -/

/-- **Following curve.**  A past-inextendible causal curve `c` and `c 0 ≪ d` give a
past-inextendible timelike curve `c'` from `d` with every point in the chronological future of
some point of `c`. -/
theorem exists_following (hsc : ∀ p, S.StronglyCausalAt p) {c : ℝ → X}
    (hc : S.IsPastInextCausal c) {d : X} (hd : S.Chron (c 0) d) :
    ∃ c' : ℝ → X, S.IsPastInextTimelike c' ∧ c' 0 = d ∧
      ∀ s ≤ 0, ∃ t ≤ 0, S.Chron (c t) (c' s) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hstep : ∀ (k : ℕ) (w : X), ∃ w' : X, S.Chron (c (-(k : ℝ))) w →
      S.Chron (c (-((k : ℝ) + 1))) w' ∧ S.Chron w' w ∧
        dist w' (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := by
    intro k w
    by_cases hw : S.Chron (c (-(k : ℝ))) w
    · have hcaus : S.Caus (c (-((k : ℝ) + 1))) (c (-(k : ℝ))) :=
        hc.1.caus (by linarith) (by simp)
      have h1 : S.Chron (c (-((k : ℝ) + 1))) w := hcaus.trans_chron hw
      have hU : {u | S.Chron u w} ∩ Metric.ball (c (-((k : ℝ) + 1))) (1 / ((k : ℝ) + 2)) ∈
          𝓝 (c (-((k : ℝ) + 1))) :=
        Filter.inter_mem ((S.isOpen_chronPast w).mem_nhds h1)
          (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨w', hw'U, hw'⟩ := S.exists_chron_near _ _ hU
      exact ⟨w', fun _ => ⟨hw', hw'U.1, hw'U.2⟩⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose F hF using hstep
  set w : ℕ → X := fun k => Nat.rec d (fun k w => F k w) k
  have hw0 : w 0 = d := rfl
  have hwsucc : ∀ k, w (k + 1) = F k (w k) := fun k => rfl
  have hinv : ∀ k : ℕ, S.Chron (c (-(k : ℝ))) (w k) := by
    intro k
    induction k with
    | zero => simpa [hw0] using hd
    | succ k ih =>
      rw [hwsucc]; have := (hF k (w k) ih).1; push_cast; exact this
  have hrel : ∀ k : ℕ, S.Chron (w (k + 1)) (w k) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.1
  have hdist : ∀ k : ℕ, dist (w (k + 1)) (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.2
  have hpiece : ∀ k : ℕ, ∃ κ : ℝ → X, S.IsTimelikeCurve κ (-((k : ℝ) + 1)) (-(k : ℝ)) ∧
      κ (-((k : ℝ) + 1)) = w (k + 1) ∧ κ (-(k : ℝ)) = w k := by
    intro k
    obtain ⟨κ, a, b, hκ, ha, hb⟩ := hrel k
    obtain ⟨κ', hκ', h1, h2, -⟩ := hκ.reparam (show -((k : ℝ) + 1) < -(k : ℝ) by linarith)
    exact ⟨κ', hκ', h1.trans ha, h2.trans hb⟩
  choose κ hκ hκa hκb using hpiece
  have hmatch : ∀ k : ℕ, κ (k + 1) (-((k : ℝ) + 1)) = κ k (-((k : ℝ) + 1)) := fun k => by
    have := hκb (k + 1); push_cast at this; rw [this, hκa]
  obtain ⟨heq, hray⟩ := pastRay_of_pieces κ hκ hmatch
  set c' : ℝ → X := fun t => κ ⌊-t⌋₊ t
  have hc'k : ∀ k : ℕ, c' (-(k : ℝ)) = w k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩, hκb]
  refine ⟨c', ⟨hray, ?_⟩, by simpa [hw0] using hc'k 0, fun s hs => ?_⟩
  · rintro ⟨p, hp⟩
    have hlim : Tendsto (fun k : ℕ => w (k + 1)) atTop (𝓝 p) := by
      have h1 := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ => w k) atTop (𝓝 p) :=
        h1.congr fun k => by simp only [Function.comp_def]; exact hc'k k
      exact (tendsto_add_atTop_iff_nat 1).2 h2
    have hlim' : Tendsto (fun k : ℕ => c (-((k : ℝ) + 1))) atTop (𝓝 p) := by
      refine tendsto_iff_dist_tendsto_zero.2 ?_
      have hd0 : Tendsto (fun k : ℕ => dist (w (k + 1)) (c (-((k : ℝ) + 1)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hdist k).le) ?_
        have : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
          tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        refine this.inv_tendsto_atTop.congr fun k => ?_
        simp [one_div]
      have hw := tendsto_iff_dist_tendsto_zero.1 hlim
      have hsum := hd0.add hw
      rw [zero_add] at hsum
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
      show dist (c (-((k : ℝ) + 1))) p ≤
        dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p
      calc dist (c (-((k : ℝ) + 1))) p ≤ dist (c (-((k : ℝ) + 1))) (w (k + 1)) + dist (w (k + 1)) p :=
            dist_triangle _ _ _
        _ = dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p := by rw [dist_comm]
    refine hc.not_frequently hsc p fun U hU => ?_
    have hT : Tendsto (fun k : ℕ => -((k : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [Filter.Frequently]
    intro hev
    have h1 := hT.eventually hev
    have h2 := hlim' hU
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact hk1 hk2
  · set k := ⌊-s⌋₊
    have hk1 : (k : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hk2 : -s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsI : s ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
    refine ⟨-((k : ℝ) + 1), by linarith, ?_⟩
    have hcs : c' s = κ k s := heq k hsI
    have hcaus : S.Caus (w (k + 1)) (c' s) := by
      rw [hcs, ← hκa k]
      rcases eq_or_lt_of_le hsI.1 with h | h
      · rw [← h]; exact Caus.refl _
      · exact Or.inr ⟨κ k, _, s, (hκ k).causal.restrict le_rfl h hsI.2, rfl, rfl⟩
    have := hinv (k + 1); push_cast at this
    exact this.trans_caus hcaus

/-! ### Timelike connections with length bounds -/

variable (S) in
/-- A timelike curve from `x` to `y` of proper time `> ℓ`. -/
def TL (x y : X) (ℓ : ℝ) : Prop :=
  ∃ (c : ℝ → X) (a b : ℝ), S.IsTimelikeCurve c a b ∧ c a = x ∧ c b = y ∧ ℓ < S.properTime c a b

theorem TL.chron {x y : X} {ℓ : ℝ} (h : S.TL x y ℓ) : S.Chron x y := by
  obtain ⟨c, a, b, hc, ha, hb, -⟩ := h; exact ⟨c, a, b, hc, ha, hb⟩

theorem TL.mono {x y : X} {ℓ ℓ' : ℝ} (h : S.TL x y ℓ) (hle : ℓ' ≤ ℓ) : S.TL x y ℓ' := by
  obtain ⟨c, a, b, hc, ha, hb, hl⟩ := h; exact ⟨c, a, b, hc, ha, hb, by linarith⟩

theorem TL_of_chron {x y : X} (h : S.Chron x y) : S.TL x y 0 := by
  obtain ⟨c, a, b, hc, ha, hb⟩ := h; exact ⟨c, a, b, hc, ha, hb, hc.properTime_pos S⟩

theorem TL.trans {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.TL x y ℓ₁) (h₂ : S.TL y z ℓ₂) :
    S.TL x z (ℓ₁ + ℓ₂) := by
  obtain ⟨c₁, a, b, hc₁, rfl, rfl, hl₁⟩ := h₁
  obtain ⟨c₂, a', b', hc₂, hy, rfl, hl₂⟩ := h₂
  obtain ⟨c, hc, hca, hcb, heq1, heq2⟩ := hc₁.concat hc₂ hy.symm
  refine ⟨c, a, b + (b' - a'), hc, hca, hcb, ?_⟩
  have hab := hc₁.lt
  have hb' : b < b + (b' - a') := by linarith [hc₂.lt]
  rw [S.pw_properTime_add (hc.restrict le_rfl hab hb'.le) (hc.restrict hab.le hb' le_rfl),
    S.properTime_congr hab.le heq1, S.properTime_congr hb'.le heq2]
  have := S.properTime_shift c₂ (a' - b) a' b'
  rw [show a' - (a' - b) = b by ring, show b' - (a' - b) = b + (b' - a') by ring] at this
  rw [this]; linarith

/-- **Push-up with length**: `x ≤ y` and a timelike curve `y → z` of length `> ℓ` give one
`x → z`. -/
theorem Caus.trans_TL {x y z : X} {ℓ : ℝ} (h₁ : S.Caus x y) (h₂ : S.TL y z ℓ) : S.TL x z ℓ := by
  obtain ⟨κ, a, b, hκ, rfl, rfl, hl⟩ := h₂
  obtain ⟨U, hU, hUc⟩ := S.exists_start_nbhd hκ (sub_pos.2 hl)
  obtain ⟨y', hy'U, hy'⟩ := S.exists_chron_near (κ a) U hU
  obtain ⟨κ', hκ', h1, h2, hl'⟩ := hUc y' hy'U
  have h3 : S.TL x y' 0 := TL_of_chron (h₁.trans_chron hy')
  have h4 : S.TL y' (κ b) ℓ := ⟨κ', a, b, hκ', h1, h2, by linarith⟩
  simpa using h3.trans h4

theorem TL.trans_caus {x y z : X} {ℓ : ℝ} (h₁ : S.TL x y ℓ) (h₂ : S.Caus y z) : S.TL x z ℓ := by
  obtain ⟨κ, a, b, hκ, rfl, rfl, hl⟩ := h₁
  obtain ⟨V, hV, hVc⟩ := S.exists_end_nbhd hκ (sub_pos.2 hl)
  obtain ⟨y', hy'V, hy'⟩ := S.exists_chron_near_past (κ b) V hV
  obtain ⟨κ', hκ', h1, h2, hl'⟩ := hVc y' hy'V
  have h3 : S.TL (κ a) y' ℓ := ⟨κ', a, b, hκ', h1, h2, by linarith⟩
  have h4 : S.TL y' z 0 := TL_of_chron (hy'.trans_caus h₂)
  simpa using h3.trans h4

end LorentzSpacetime

end SingularityLab.Geometry
