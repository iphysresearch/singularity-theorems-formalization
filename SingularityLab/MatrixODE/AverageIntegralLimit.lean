import SingularityLab.MatrixODE.AverageIntegral

/-!
# SG-16 A (scalar layer): real-parameter limits and the exact classification on the L¹ domain

For `r : ℝ → ℝ` continuous and Lebesgue integrable:

* `tendsto_plateauQ`: `Q_r(a,R) → total r` as the **real** `R → +∞` (filter `atTop : Filter ℝ`);
* `tendsto_halfQ`: `Q⁺_r(a,R) → futurePart r a`;
* `tendsto_halfQ_refl`: `Q⁺_{r(−·)}(−a,R) → pastPart r a` (reflection lands on `Iic a` exactly by
  `integral_comp_neg_Ioi`; no formal swap of endpoints).

Route: the old interval integrals are identified with honest set integrals of the weighted integrand
`bumpAt a R t ^ 2 * r t` (the weight vanishes outside the window by the old `bumpAt_eq_zero`), then
dominated convergence with bound `|r|` (weight in `[0,1]`, equal to `1` once `R ≥ |t − a|` by the
old `bumpAt_eq_one`).

From the limits, the **original** ε/R₀/all-large-R quantifiers are closed in both directions
(`nonneg_iff_of_tendsto`); each start `a` keeps its own threshold:

* `plateauAverageNonneg_iff`, `forwardHalfPlateauAverage_iff`, `twoSidedHalfPlateauAverage_iff`,
  `twoSidedHalfPlateauAverage_iff_past_le_total`;
* zero total: `twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero` (every past integral is
  pinched to `0`, so every finite interval integral vanishes, and continuity + FTC give `r t = 0`
  at **every** `t`, not only a.e.).

All integrability hypotheses are explicit; nothing reads Bochner's default value on a
non-integrable function.
-/

namespace SingularityLab.MatrixODE

open MeasureTheory Set Filter Topology

/-! ### Real integral splits -/

/-- `total r = pastPart r a + futurePart r a` (split at `Iic a` / `Ioi a`). -/
theorem total_eq_pastPart_add_futurePart {r : ℝ → ℝ} (hri : Integrable r volume) (a : ℝ) :
    total r = pastPart r a + futurePart r a := by
  rw [total, pastPart, futurePart, ← compl_Iic, integral_add_compl measurableSet_Iic hri]

/-- Reflection: `futurePart (r(−·)) (−a) = pastPart r a`. -/
theorem futurePart_neg (r : ℝ → ℝ) (a : ℝ) :
    futurePart (fun t => r (-t)) (-a) = pastPart r a := by
  rw [futurePart, integral_comp_neg_Ioi, neg_neg, pastPart]

/-! ### Identification of the old window integrals with set integrals -/

theorem bumpAt_sq_mem (a R t : ℝ) : 0 ≤ bumpAt a R t ^ 2 ∧ bumpAt a R t ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (plateau_nonneg _) (plateau_le_one _)⟩

/-- For `R > 0`, `Q_r(a,R) = ∫_ℝ bumpAt² · r`. -/
theorem plateauQ_eq_integral (r : ℝ → ℝ) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    plateauQ r a R = ∫ t, bumpAt a R t ^ 2 * r t := by
  rw [plateauQ, intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
  have h0 : bumpAt a R t = 0 := by
    refine bumpAt_eq_zero hR ?_
    rcases ht with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [h0]; ring

/-- For `R > 0`, `Q⁺_r(a,R) = ∫_{(a,∞)} bumpAt² · r`. -/
theorem halfQ_eq_setIntegral (r : ℝ → ℝ) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    halfQ r a R = ∫ t in Ioi a, bumpAt a R t ^ 2 * r t := by
  rw [halfQ, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht => ?_).symm
  have ht' : a + 2 * R < t := by
    rcases ht with ⟨h1, h2⟩
    rw [mem_Ioi] at h1
    rw [mem_Ioc, not_and_or, not_lt, not_le] at h2
    rcases h2 with h | h
    · linarith
    · exact h
  rw [bumpAt_eq_zero hR (by rw [abs_of_pos (by linarith)]; linarith)]; ring

/-! ### Dominated convergence along the real filter `atTop` -/

/-- For any measure `μ` on `ℝ` and continuous `μ`-integrable `r`,
`∫ bumpAt a R ² · r dμ → ∫ r dμ` as the real `R → +∞`. -/
theorem tendsto_integral_bumpAt_sq_mul {μ : Measure ℝ} {r : ℝ → ℝ} (hri : Integrable r μ)
    (a : ℝ) :
    Tendsto (fun R : ℝ => ∫ t, bumpAt a R t ^ 2 * r t ∂μ) atTop (𝓝 (∫ t, r t ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖r t‖) ?_ ?_ hri.norm ?_
  · exact Eventually.of_forall fun R =>
      (((continuous_bumpAt a R).pow 2).aestronglyMeasurable).mul hri.aestronglyMeasurable
  · refine Eventually.of_forall fun R => Eventually.of_forall fun t => ?_
    obtain ⟨h0, h1⟩ := bumpAt_sq_mem a R t
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · refine Eventually.of_forall fun t => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 |t - a|)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
    rw [bumpAt_eq_one (t₀ := a) (r := R) hR0 ((le_max_right _ _).trans hR)]
    ring

/-- **Full-line limit**: `Q_r(a,R) → total r` as the real `R → +∞`. -/
theorem tendsto_plateauQ {r : ℝ → ℝ} (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => plateauQ r a R) atTop (𝓝 (total r)) := by
  refine (tendsto_integral_bumpAt_sq_mul hri a).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (plateauQ_eq_integral r a hR).symm

/-- **Future half-line limit**: `Q⁺_r(a,R) → futurePart r a` as the real `R → +∞`. -/
theorem tendsto_halfQ {r : ℝ → ℝ} (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => halfQ r a R) atTop (𝓝 (futurePart r a)) := by
  refine (tendsto_integral_bumpAt_sq_mul (hri.integrableOn (s := Ioi a)) a).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (halfQ_eq_setIntegral r a hR).symm

/-- **Reflected half-line limit**: `Q⁺_{r(−·)}(−a,R) → pastPart r a` as the real `R → +∞`. -/
theorem tendsto_halfQ_refl {r : ℝ → ℝ} (hri : Integrable r volume) (a : ℝ) :
    Tendsto (fun R : ℝ => halfQ (fun t => r (-t)) (-a) R) atTop (𝓝 (pastPart r a)) := by
  rw [← futurePart_neg]
  exact tendsto_halfQ hri.comp_neg (-a)

/-! ### From a real limit to the original ε / R₀ / all-large-R quantifier -/

/-- If `f R → L` along the real `atTop`, the original averaged quantifier for `f` holds iff
`0 ≤ L`. -/
theorem nonneg_iff_of_tendsto {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R → -ε ≤ f R) ↔ 0 ≤ L := by
  constructor
  · intro h
    by_contra hL
    push Not at hL
    obtain ⟨R₀, -, hR₀⟩ := h (-L / 2) (by linarith)
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds (by linarith :
      L < L / 2)))
    have := hR₀ (max R₀ R₁) (le_max_left _ _)
    have := hR₁ (max R₀ R₁) (le_max_right _ _)
    linarith
  · intro hL ε hε
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hf.eventually (lt_mem_nhds (by linarith :
      L - ε < L)))
    exact ⟨max 1 R₁, le_max_left _ _, fun R hR => by
      have := hR₁ R ((le_max_right _ _).trans hR); linarith⟩

/-! ### Exact classification -/

/-- **Full-line classification**: `PlateauAverageNonneg r ↔ 0 ≤ ∫_ℝ r`. -/
theorem plateauAverageNonneg_iff {r : ℝ → ℝ} (hri : Integrable r volume) :
    PlateauAverageNonneg r ↔ 0 ≤ total r := by
  constructor
  · intro h; exact (nonneg_iff_of_tendsto (tendsto_plateauQ hri 0)).1 (h 0)
  · intro h t₀; exact (nonneg_iff_of_tendsto (tendsto_plateauQ hri t₀)).2 h

/-- **Forward half-line classification**: `ForwardHalfPlateauAverage r ↔ ∀ a, 0 ≤ ∫_{(a,∞)} r`. -/
theorem forwardHalfPlateauAverage_iff {r : ℝ → ℝ} (hri : Integrable r volume) :
    ForwardHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ futurePart r a :=
  forall_congr' fun a => nonneg_iff_of_tendsto (tendsto_halfQ hri a)

/-- **Two-sided half-line classification**: every past and every future half-line integral is
non-negative. -/
theorem twoSidedHalfPlateauAverage_iff {r : ℝ → ℝ} (hri : Integrable r volume) :
    TwoSidedHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ pastPart r a ∧ 0 ≤ futurePart r a := by
  rw [TwoSidedHalfPlateauAverage, forwardHalfPlateauAverage_iff hri,
    forwardHalfPlateauAverage_iff hri.comp_neg]
  constructor
  · rintro ⟨hf, hp⟩ a
    exact ⟨by simpa [futurePart_neg] using hp (-a), hf a⟩
  · intro h
    exact ⟨fun a => (h a).2, fun b => by
      rw [show b = -(-b) by ring, futurePart_neg]; exact (h (-b)).1⟩

/-- **Two-sided half-line classification, primitive form**: `0 ≤ F(a) ≤ I` for every `a`. -/
theorem twoSidedHalfPlateauAverage_iff_past_le_total {r : ℝ → ℝ} (hri : Integrable r volume) :
    TwoSidedHalfPlateauAverage r ↔ ∀ a : ℝ, 0 ≤ pastPart r a ∧ pastPart r a ≤ total r := by
  rw [twoSidedHalfPlateauAverage_iff hri]
  refine forall_congr' fun a => and_congr_right fun _ => ?_
  rw [total_eq_pastPart_add_futurePart hri a]
  constructor <;> intro h <;> linarith

/-! ### Zero-total rigidity -/

/-- **Zero-total rigidity** (continuous L¹): if `∫_ℝ r = 0`, the two-sided half-line condition
holds iff `r` vanishes at every point.  This is a statement about the scalar `r` only. -/
theorem twoSidedHalfPlateauAverage_iff_eq_zero_of_total_eq_zero {r : ℝ → ℝ}
    (hrc : Continuous r) (hri : Integrable r volume) (h0 : total r = 0) :
    TwoSidedHalfPlateauAverage r ↔ ∀ t : ℝ, r t = 0 := by
  constructor
  · intro h
    have hF : ∀ a, pastPart r a = 0 := fun a => by
      obtain ⟨h1, h2⟩ := (twoSidedHalfPlateauAverage_iff_past_le_total hri).1 h a
      linarith
    have hI : ∀ u : ℝ, ∫ x in (0 : ℝ)..u, r x = 0 := fun u => by
      rw [← intervalIntegral.integral_Iic_sub_Iic hri.integrableOn hri.integrableOn]
      have h1 := hF u; have h2 := hF 0
      rw [pastPart] at h1 h2
      rw [h1, h2, sub_zero]
    intro t
    have hd := (hrc.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hz : (fun u => ∫ x in (0 : ℝ)..u, r x) = fun _ => (0 : ℝ) := funext hI
    rw [hz] at hd
    exact (hd.unique (hasDerivAt_const t (0 : ℝ))).trans rfl
  · intro h
    exact twoSidedHalfPlateauAverage_of_nonneg fun t => (h t).symm ▸ le_rfl

end SingularityLab.MatrixODE
