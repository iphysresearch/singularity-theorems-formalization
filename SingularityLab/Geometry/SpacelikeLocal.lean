import SingularityLab.Geometry.SpacelikePatch
import SingularityLab.Geometry.TrappedReduce

/-!
# SG-04 B: first-order local causal facts near a spacelike patch

* `exit_of_nonnormal`: if a future null vector `k` at a point of a spacelike patch is **not
  normal** to the patch (`g(k, Dφ w) ≠ 0` for some `w`), the null geodesic with initial velocity
  `k` immediately enters the chronological future of the patch: for all small `t > 0` some patch
  point is `≪ γ(t)`.  Proof: along the patch curve `β(t) = φ(y₀ + μ t w)` the radial vector
  `Φ(β(t), γ(t))` has derivative `k − μ Dφ(w)` at `t = 0` (`hasFDerivAt_Φ_diag`), which is future
  timelike for small `μ > 0`; hence the radial vector is future timelike for small `t > 0` and the
  local causal chart gives `β(t) ≪ γ(t)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem tendsto_clm_apply' {α F' G' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] {l : Filter α} {f : α → F' →L[ℝ] G'}
    {g : α → F'} {f₀ : F' →L[ℝ] G'} {g₀ : F'} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun a => f a (g a)) l (𝓝 (f₀ g₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F') (F := G')).continuous.tendsto (f₀, g₀)).comp
    (hf.prodMk_nhds hg)

/-- Slopes of a function vanishing at `0`. -/
theorem tendsto_inv_smul_of_hasDerivAt {P : ℝ → E} {P' : E} (hP0 : P 0 = 0)
    (hP : HasDerivAt P P' 0) : Tendsto (fun t => t⁻¹ • P t) (𝓝[≠] 0) (𝓝 P') := by
  have := hasDerivAt_iff_tendsto_slope.1 hP
  refine this.congr' (Filter.Eventually.of_forall fun t => ?_)
  simp [slope, hP0]

/-- **Sign of a quadratic form along a curve through `0`.** -/
theorem eventually_quad_neg {P : ℝ → E} {P' : E} (hP0 : P 0 = 0) (hP : HasDerivAt P P' 0)
    {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} (hB : ContinuousAt B 0) (hneg : B 0 P' P' < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), B t (P t) (P t) < 0 := by
  have hs := tendsto_inv_smul_of_hasDerivAt hP0 hP
  have hB' : Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) := hB.tendsto.mono_left nhdsWithin_le_nhds
  have hq := tendsto_clm_apply' (tendsto_clm_apply' hB' hs) hs
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), B t (t⁻¹ • P t) (t⁻¹ • P t) < 0 := hq.eventually (gt_mem_nhds hneg)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), B t (t⁻¹ • P t) (t⁻¹ • P t) < 0 :=
    nhdsWithin_mono _ (fun t (ht : (0 : ℝ) < t) => ht.ne') hev
  filter_upwards [hev', self_mem_nhdsWithin] with t ht htpos
  simp only [map_smul, smul_apply, smul_eq_mul] at ht
  have hpos : 0 < t⁻¹ * t⁻¹ := by have := inv_pos.2 (show (0 : ℝ) < t from htpos); positivity
  nlinarith

/-- **Sign of a linear form along a curve through `0`.** -/
theorem eventually_lin_neg {P : ℝ → E} {P' : E} (hP0 : P 0 = 0) (hP : HasDerivAt P P' 0)
    {ℓ : ℝ → E →L[ℝ] ℝ} (hℓ : ContinuousAt ℓ 0) (hneg : ℓ 0 P' < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ t (P t) < 0 := by
  have hs := tendsto_inv_smul_of_hasDerivAt hP0 hP
  have hℓ' : Tendsto ℓ (𝓝[≠] 0) (𝓝 (ℓ 0)) := hℓ.tendsto.mono_left nhdsWithin_le_nhds
  have hq := tendsto_clm_apply' hℓ' hs
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ℓ t (t⁻¹ • P t) < 0 := hq.eventually (gt_mem_nhds hneg)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ t (t⁻¹ • P t) < 0 :=
    nhdsWithin_mono _ (fun t (ht : (0 : ℝ) < t) => ht.ne') hev
  filter_upwards [hev', self_mem_nhdsWithin] with t ht htpos
  simp only [map_smul, smul_eq_mul] at ht
  have hpos : 0 < t⁻¹ := inv_pos.2 htpos
  nlinarith

/-- **Coercivity of a positive quadratic form on a finite-dimensional space.** -/
theorem exists_coercive {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {q : F' → ℝ} (hq : Continuous q) (hpos : ∀ u, u ≠ 0 → 0 < q u)
    (hhom : ∀ (c : ℝ) u, q (c • u) = c ^ 2 * q u) : ∃ c₀ > 0, ∀ u, c₀ * ‖u‖ ^ 2 ≤ q u := by
  by_cases hne : (Metric.sphere (0 : F') 1).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : F') 1).exists_isMinOn hne hq.continuousOn
    have hu₀0 : u₀ ≠ 0 := fun h => by simp [h] at hu₀
    refine ⟨q u₀, hpos u₀ hu₀0, fun u => ?_⟩
    by_cases hu : u = 0
    · have h0 := hhom 0 0; simp only [zero_smul] at h0
      simp [hu]; nlinarith [h0]
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : F') 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 : q u₀ ≤ q (‖u‖⁻¹ • u) := hmin hmem
    rw [hhom] at h1
    calc q u₀ * ‖u‖ ^ 2 ≤ (‖u‖⁻¹ ^ 2 * q u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = q u := by field_simp
  · refine ⟨1, one_pos, fun u => ?_⟩
    have hu : u = 0 := by
      by_contra hu
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      exact hne ⟨‖u‖⁻¹ • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
    have h0 := hhom 0 0; simp only [zero_smul] at h0
    simp [hu]; nlinarith [h0]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- **The inverse exponential between two nearby points of a spacelike patch is spacelike.** -/
theorem UNData.spacelike_local {x₀ : E} (D : M.UNData x₀) {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {φ : F' → E} {V : Set F'} (hV : IsOpen V)
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ V) {y₀ : F'} (hy₀ : y₀ ∈ V) (hφ0 : φ y₀ = x₀)
    (hsp : ∀ u, u ≠ 0 → 0 < M.g x₀ (fderiv ℝ φ y₀ u) (fderiv ℝ φ y₀ u)) :
    ∃ r > 0, Metric.ball y₀ r ⊆ V ∧ (∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ D.r) ∧
      ∀ y₁ ∈ Metric.ball y₀ r, ∀ y₂ ∈ Metric.ball y₀ r, y₁ ≠ y₂ →
        0 < M.g (φ y₁) (D.Φ (φ y₁) (φ y₂)) (D.Φ (φ y₁) (φ y₂)) := by
  classical
  have hx₀ : x₀ ∈ Metric.ball x₀ D.r := Metric.mem_ball_self D.r_pos
  have hxU : x₀ ∈ M.U := D.mem_U (D.ball_r_sub hx₀)
  have hφa : ContDiffAt ℝ (⊤ : ℕ∞) φ y₀ := hφ.contDiffAt (hV.mem_nhds hy₀)
  set Dφ := fderiv ℝ φ y₀
  set g₀ := M.g x₀
  -- coercivity of the induced metric
  obtain ⟨c₀, hc₀, hcoer⟩ := exists_coercive (q := fun u => g₀ (Dφ u) (Dφ u))
    ((g₀.continuous₂.comp ((Dφ.continuous).prodMk Dφ.continuous))) hsp
    (fun c u => by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
  -- strict differentiability of `H(y₁,y₂) = Φ(φ y₁, φ y₂)`
  set H : F' × F' → E := fun q => D.Φ (φ q.1) (φ q.2)
  have hpair : HasFDerivAt (fun q : F' × F' => (φ q.1, φ q.2))
      ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
      (y₀, y₀) := by
    have h1 := (hφa.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp (y₀, y₀) hasFDerivAt_fst).prodMk (h1.comp (y₀, y₀) hasFDerivAt_snd)
  have hΦd : HasFDerivAt (fun q : E × E => D.Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (φ y₀, φ y₀) := by
    rw [hφ0]; exact D.hasFDerivAt_Φ_diag
  set DH := (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
    ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
  have hHd : HasFDerivAt H DH (y₀, y₀) :=
    HasFDerivAt.comp (g := fun q : E × E => D.Φ q.1 q.2) (f := fun q : F' × F' => (φ q.1, φ q.2))
      (y₀, y₀) hΦd hpair
  have hHc : ContDiffAt ℝ 1 H (y₀, y₀) := by
    have hΦc : ContDiffAt ℝ 1 (fun q : E × E => D.Φ q.1 q.2) (φ y₀, φ y₀) := by
      rw [hφ0]; exact (D.contDiffAt_Φ hx₀ hx₀).of_le (by simp)
    exact hΦc.comp (y₀, y₀) (((hφa.of_le (by simp)).comp _ contDiffAt_fst).prodMk
      ((hφa.of_le (by simp)).comp _ contDiffAt_snd))
  have hstrict := hHc.hasStrictFDerivAt' hHd one_ne_zero
  have hlo := hasStrictFDerivAt_iff_isLittleO.1 hstrict
  -- the constants
  set Cφ := ‖Dφ‖
  set Cg := ‖g₀‖
  set ε : ℝ := min 1 (c₀ / (4 * (Cg * (2 * Cφ + 1) + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεc : Cg * (2 * Cφ + 1) * ε ≤ c₀ / 4 := by
    have h := min_le_right 1 (c₀ / (4 * (Cg * (2 * Cφ + 1) + 1)))
    have hpos : 0 < 4 * (Cg * (2 * Cφ + 1) + 1) := by positivity
    rw [le_div_iff₀ hpos] at h
    nlinarith [norm_nonneg g₀, norm_nonneg Dφ]
  set η : ℝ := c₀ / (4 * (Cφ + 1) ^ 2)
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁p⟩ := Metric.eventually_nhds_iff.1 (hlo.def hε)
  have hgc : ContinuousAt (fun y => M.g (φ y)) y₀ :=
    ContinuousAt.comp (g := M.g) (f := φ) (x := y₀) (by rw [hφ0]; exact
      (M.contDiffAt_g hxU).continuousAt) hφa.continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂p⟩ := Metric.continuousAt_iff.1 hgc η hη
  obtain ⟨δ₃, hδ₃, hδ₃p⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  obtain ⟨δ₄, hδ₄, hδ₄p⟩ := Metric.continuousAt_iff.1 hφa.continuousAt D.r D.r_pos
  set r := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ D.r := fun y hy => by
    have := hδ₄p (lt_of_lt_of_le hy hr4); rwa [hφ0] at this
  refine ⟨r, hr, fun y hy => hδ₃p (Metric.ball_subset_ball hr3 hy), hball, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
  -- the first-order expansion
  have hp : dist ((y₁, y₂), (y₁, y₁)) ((y₀, y₀), (y₀, y₀)) < δ₁ := by
    have h1 : dist y₁ y₀ < δ₁ := lt_of_lt_of_le hy₁ hr1
    have h2 : dist y₂ y₀ < δ₁ := lt_of_lt_of_le hy₂ hr1
    simp only [Prod.dist_eq]
    exact max_lt (max_lt h1 h2) (max_lt h1 h1)
  have hest := hδ₁p hp
  have hH0 : H (y₁, y₁) = 0 := D.Φ_self (hball y₁ hy₁)
  set a := y₂ - y₁
  have ha : a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hDH : DH ((y₁, y₂) - (y₁, y₁)) = Dφ a := by simp [DH, a]
  have hna : ‖((y₁, y₂) - (y₁, y₁) : F' × F')‖ = ‖a‖ := by simp [a, Prod.norm_def]
  simp only [hH0, sub_zero, hDH, hna] at hest
  set Hv := D.Φ (φ y₁) (φ y₂)
  set A := Dφ a
  set R := Hv - A
  have hR : ‖R‖ ≤ ε * ‖a‖ := hest
  have hA : ‖A‖ ≤ Cφ * ‖a‖ := Dφ.le_opNorm a
  have hHv : Hv = A + R := by simp [R]
  have hnH : ‖Hv‖ ≤ (Cφ + 1) * ‖a‖ := by
    rw [hHv]; calc ‖A + R‖ ≤ ‖A‖ + ‖R‖ := norm_add_le _ _
      _ ≤ Cφ * ‖a‖ + ε * ‖a‖ := add_le_add hA hR
      _ ≤ (Cφ + 1) * ‖a‖ := by nlinarith [norm_nonneg a]
  have hg₀ : g₀ Hv Hv ≥ c₀ * ‖a‖ ^ 2 - Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 := by
    rw [hHv]
    have e : g₀ (A + R) (A + R) = g₀ A A + g₀ A R + g₀ R A + g₀ R R := by
      simp only [map_add, _root_.add_apply]; ring
    have b1 : |g₀ A R| ≤ Cg * ‖A‖ * ‖R‖ := by
      have := g₀.le_opNorm₂ A R; rwa [Real.norm_eq_abs] at this
    have b2 : |g₀ R A| ≤ Cg * ‖R‖ * ‖A‖ := by
      have := g₀.le_opNorm₂ R A; rwa [Real.norm_eq_abs] at this
    have b3 : |g₀ R R| ≤ Cg * ‖R‖ * ‖R‖ := by
      have := g₀.le_opNorm₂ R R; rwa [Real.norm_eq_abs] at this
    have hAA := hcoer a
    have hCg : 0 ≤ Cg := norm_nonneg _
    have hRa : Cg * ‖A‖ * ‖R‖ ≤ Cg * Cφ * ε * ‖a‖ ^ 2 := by
      have h1 := mul_le_mul hA hR (norm_nonneg _) (by positivity)
      have h2 : Cg * (‖A‖ * ‖R‖) ≤ Cg * (Cφ * ‖a‖ * (ε * ‖a‖)) := mul_le_mul_of_nonneg_left h1 hCg
      calc Cg * ‖A‖ * ‖R‖ = Cg * (‖A‖ * ‖R‖) := by ring
        _ ≤ Cg * (Cφ * ‖a‖ * (ε * ‖a‖)) := h2
        _ = Cg * Cφ * ε * ‖a‖ ^ 2 := by ring
    have hRR : Cg * ‖R‖ * ‖R‖ ≤ Cg * ε * ‖a‖ ^ 2 := by
      have h1 : ‖R‖ * ‖R‖ ≤ ε * ‖a‖ * (ε * ‖a‖) := mul_le_mul hR hR (norm_nonneg _) (by positivity)
      have h2 : ε * ‖a‖ * (ε * ‖a‖) ≤ ε * ‖a‖ ^ 2 := by
        have : ε * ‖a‖ * (ε * ‖a‖) = ε * (ε * ‖a‖ ^ 2) := by ring
        rw [this]
        have h3 : ε * ‖a‖ ^ 2 ≤ 1 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)
        have h4 : ε * (ε * ‖a‖ ^ 2) ≤ ε * (1 * ‖a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hε.le
        linarith [show ε * (1 * ‖a‖ ^ 2) = ε * ‖a‖ ^ 2 by ring]
      have h5 : Cg * (‖R‖ * ‖R‖) ≤ Cg * (ε * ‖a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hCg
      calc Cg * ‖R‖ * ‖R‖ = Cg * (‖R‖ * ‖R‖) := by ring
        _ ≤ Cg * (ε * ‖a‖ ^ 2) := h5
        _ = Cg * ε * ‖a‖ ^ 2 := by ring
    have hRa' : Cg * ‖R‖ * ‖A‖ ≤ Cg * Cφ * ε * ‖a‖ ^ 2 := by
      have : Cg * ‖R‖ * ‖A‖ = Cg * ‖A‖ * ‖R‖ := by ring
      rw [this]; exact hRa
    have n1 := neg_abs_le (g₀ A R)
    have n2 := neg_abs_le (g₀ R A)
    have n3 := neg_abs_le (g₀ R R)
    rw [e]
    have : Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 =
        2 * (Cg * Cφ * ε * ‖a‖ ^ 2) + Cg * ε * ‖a‖ ^ 2 := by ring
    rw [this]
    linarith
  have hdist : dist (M.g (φ y₁)) (M.g (φ y₀)) < η := hδ₂p (lt_of_lt_of_le hy₁ hr2)
  rw [hφ0] at hdist
  have hdiff : |M.g (φ y₁) Hv Hv - g₀ Hv Hv| ≤ η * ‖Hv‖ * ‖Hv‖ := by
    have h1 := (M.g (φ y₁) - g₀).le_opNorm₂ Hv Hv
    rw [Real.norm_eq_abs] at h1
    simp only [_root_.sub_apply] at h1
    refine h1.trans ?_
    have : ‖M.g (φ y₁) - g₀‖ ≤ η := by rw [← dist_eq_norm]; exact hdist.le
    gcongr
  have hHH : η * ‖Hv‖ * ‖Hv‖ ≤ c₀ / 4 * ‖a‖ ^ 2 := by
    have h1 : ‖Hv‖ * ‖Hv‖ ≤ (Cφ + 1) ^ 2 * ‖a‖ ^ 2 := by
      have := mul_le_mul hnH hnH (norm_nonneg _) (by positivity); nlinarith
    have hC1 : 0 < Cφ + 1 := by positivity
    have h2 : η * (Cφ + 1) ^ 2 = c₀ / 4 := by
      simp only [η]; field_simp
    have h3 : η * (‖Hv‖ * ‖Hv‖) ≤ η * ((Cφ + 1) ^ 2 * ‖a‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
    calc η * ‖Hv‖ * ‖Hv‖ = η * (‖Hv‖ * ‖Hv‖) := by ring
      _ ≤ η * ((Cφ + 1) ^ 2 * ‖a‖ ^ 2) := h3
      _ = c₀ / 4 * ‖a‖ ^ 2 := by rw [← h2]; ring
  have hapos : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
  have hεa : Cg * (2 * Cφ + 1) * ε * ‖a‖ ^ 2 ≤ c₀ / 4 * ‖a‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hεc (sq_nonneg _)
  have n1 := neg_abs_le (M.g (φ y₁) Hv Hv - g₀ Hv Hv)
  have hc4 : 0 < c₀ / 4 * ‖a‖ ^ 2 := by positivity
  linarith

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-- **A non-normal null direction leaves the patch chronologically at once.** -/
theorem exit_of_nonnormal {Sg : Set X} (P : S.SpacelikePatch Sg F) {y₀ : F} (hy₀ : y₀ ∈ P.V)
    {k : E} (hk : (S.metric P.e P.he).g (P.φ y₀) k k = 0)
    (hkf : (S.metric P.e P.he).g (P.φ y₀) (S.timeField P.e P.he (P.φ y₀)) k < 0)
    {w : F} (hw : (S.metric P.e P.he).g (P.φ y₀) k (fderiv ℝ P.φ y₀ w) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ P.V, S.Chron (P.e.symm (P.φ y))
      (S.geodAt (P.e.symm (P.φ y₀))
        (trD P.e (chartAt E (P.e.symm (P.φ y₀))) (P.e.symm (P.φ y₀)) k) t) := by
  classical
  set e := P.e
  have he := P.he
  set M := S.metric P.e P.he
  set x₀ := e.symm (P.φ y₀)
  have hx₀ : x₀ ∈ e.source := P.mem_source hy₀
  have hex₀ : e x₀ = P.φ y₀ := P.e_symm hy₀
  set L := S.lcChartOf P.he hx₀
  have hLe : L.e = e := rfl
  set D := L.D
  -- the null geodesic in the chart
  set z : ℝ → E × E := fun _ => (P.φ y₀, k)
  obtain ⟨h0, hsrc, hpos, hder⟩ := S.data_spec P.he (z := z) (s := 0) (P.mem_target y₀ hy₀)
  set γ := S.geodAt (dataP e z 0) (dataV e z 0)
  have hγeq : γ = S.geodAt x₀ (trD e (chartAt E x₀) x₀ k) := rfl
  have hγg := S.geodAt_isGeodesic (dataP e z 0) (dataV e z 0)
  have hγd := hγg.curveDiffAt S h0
  have hγe : HasDerivAt (fun t => e (γ t)) k 0 := by
    have := hasDerivAt_chart hγd P.he hsrc
    rwa [← (hasDerivAt_chart hγd P.he hsrc).deriv, hder] at this
  have hγ0 : e (γ 0) = P.φ y₀ := hpos
  -- the sign normalisation
  obtain ⟨w₁, ha₁, hw₁⟩ : ∃ w₁ : F, 0 < M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) ∧ w₁ ≠ 0 := by
    rcases lt_or_gt_of_ne hw with h | h
    · refine ⟨-w, by rw [map_neg, map_neg]; linarith, fun h0 => ?_⟩
      rw [neg_eq_zero] at h0; subst h0; simp at h
    · exact ⟨w, h, fun h0 => by subst h0; simp at h⟩
  have hh₁ : 0 < M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁) :=
    P.spacelike y₀ hy₀ w₁ hw₁
  set μ : ℝ := min (M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) /
      M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁))
    (-(M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) k) /
      (2 * (|M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)| + 1)))
  have hμ : 0 < μ := lt_min (div_pos ha₁ hh₁) (div_pos (by linarith) (by positivity))
  have hμ1 : μ * M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁) ≤
      M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) := by
    have := min_le_left (M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) /
      M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁))
      (-(M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) k) /
      (2 * (|M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)| + 1)))
    rw [le_div_iff₀ hh₁] at this; exact this
  have hμ2 : μ * (|M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)| + 1) ≤
      -(M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) k) / 2 := by
    have := min_le_right (M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) /
      M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁))
      (-(M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) k) /
      (2 * (|M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)| + 1)))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  -- the patch curve and the radial vector
  set β : ℝ → E := fun t => P.φ (y₀ + (μ * t) • w₁)
  have hlin : HasDerivAt (fun t : ℝ => y₀ + (μ * t) • w₁) (μ • w₁) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul μ).smul_const w₁).const_add y₀
  have hφd : HasFDerivAt P.φ (fderiv ℝ P.φ y₀) (y₀ + (μ * 0) • w₁) := by
    rw [mul_zero, zero_smul, add_zero]
    exact ((P.smooth.contDiffAt (P.isOpen_V.mem_nhds hy₀)).differentiableAt (by simp)).hasFDerivAt
  have hβ : HasDerivAt β (μ • fderiv ℝ P.φ y₀ w₁) 0 := by
    have := hφd.comp_hasDerivAt 0 hlin
    rw [map_smul] at this
    exact this
  have hβ0 : β 0 = P.φ y₀ := by simp [β]
  set Pf : ℝ → E := fun t => D.Φ (β t) (e (γ t))
  have hΦ := D.hasFDerivAt_Φ_diag
  have hP : HasDerivAt Pf (k - μ • fderiv ℝ P.φ y₀ w₁) 0 := by
    have hpair : HasDerivAt (fun t => (β t, e (γ t))) (μ • fderiv ℝ P.φ y₀ w₁, k) 0 :=
      hβ.prodMk hγe
    have hΦ' : HasFDerivAt (fun q : E × E => D.Φ q.1 q.2)
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (β 0, e (γ 0)) := by
      rw [hβ0, hγ0, ← hex₀]; exact hΦ
    have := hΦ'.comp_hasDerivAt 0 hpair
    refine this.congr_deriv ?_
    simp
  have hP0 : Pf 0 = 0 := by
    simp only [Pf, hβ0, hγ0, ← hex₀]; exact D.Φ_self (L.mem_ball L.mem_R_self)
  -- the limiting cone conditions
  have hg0 : ContinuousAt M.g (β 0) := by
    rw [hβ0]; exact (M.contDiffAt_g (P.mem_U_metric hy₀)).continuousAt
  have hgc : ContinuousAt (fun t => M.g (β t)) 0 :=
    ContinuousAt.comp (g := M.g) (f := β) (x := 0) hg0 hβ.continuousAt
  have hτ0 : ContinuousAt (S.timeField e P.he) (β 0) := by
    rw [hβ0]
    exact (S.timeField_cont e P.he).continuousAt (e.open_target.mem_nhds (P.mem_target y₀ hy₀))
  have hτc : ContinuousAt (fun t => S.timeField e P.he (β t)) 0 :=
    ContinuousAt.comp (g := S.timeField e P.he) (f := β) (x := 0) hτ0 hβ.continuousAt
  have hQlim : M.g (β 0) (k - μ • fderiv ℝ P.φ y₀ w₁) (k - μ • fderiv ℝ P.φ y₀ w₁) < 0 := by
    rw [hβ0]
    have e1 : M.g (P.φ y₀) (k - μ • fderiv ℝ P.φ y₀ w₁) (k - μ • fderiv ℝ P.φ y₀ w₁) =
        M.g (P.φ y₀) k k - μ * M.g (P.φ y₀) k (fderiv ℝ P.φ y₀ w₁) -
          μ * M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) k +
          μ ^ 2 * M.g (P.φ y₀) (fderiv ℝ P.φ y₀ w₁) (fderiv ℝ P.φ y₀ w₁) := by
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring
    rw [e1, hk, M.symm (P.mem_U_metric hy₀) (fderiv ℝ P.φ y₀ w₁) k]
    nlinarith [ha₁, hh₁, hμ1, hμ]
  have hFlim : M.g (β 0) (S.timeField e P.he (β 0)) (k - μ • fderiv ℝ P.φ y₀ w₁) < 0 := by
    rw [hβ0]
    have e1 : M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (k - μ • fderiv ℝ P.φ y₀ w₁) =
        M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) k -
          μ * M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    rw [e1]
    nlinarith [neg_le_abs (M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)),
      abs_nonneg (M.g (P.φ y₀) (S.timeField e P.he (P.φ y₀)) (fderiv ℝ P.φ y₀ w₁)), hμ, hμ2, hkf]
  have hQ := eventually_quad_neg hP0 hP hgc hQlim
  have hF := eventually_lin_neg hP0 hP (hgc.clm_apply hτc) hFlim
  -- the points are in the local causal chart and on the patch
  have hball0 : P.φ y₀ ∈ Metric.ball (e x₀) D.r := by rw [hex₀]; exact Metric.mem_ball_self D.r_pos
  have hβb : ∀ᶠ t in 𝓝 (0 : ℝ), β t ∈ Metric.ball (e x₀) D.r ∧ y₀ + (μ * t) • w₁ ∈ P.V ∧
      β t ∈ e.target := by
    have h1 := hβ.continuousAt.preimage_mem_nhds (by rw [hβ0]; exact Metric.isOpen_ball.mem_nhds hball0)
    have h2 := hlin.continuousAt.preimage_mem_nhds (by simpa using P.isOpen_V.mem_nhds hy₀)
    have h3 := hβ.continuousAt.preimage_mem_nhds (by
      rw [hβ0]; exact e.open_target.mem_nhds (P.mem_target y₀ hy₀))
    filter_upwards [h1, h2, h3] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hγb : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source ∧ e (γ t) ∈ Metric.ball (e x₀) D.r := by
    have hc : ContinuousAt γ 0 := hγg.continuousAt S h0
    have h1 := hc.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
    have hce : ContinuousAt (fun t => e (γ t)) 0 := hγe.continuousAt
    have h2 := hce.preimage_mem_nhds (by rw [hγ0]; exact Metric.isOpen_ball.mem_nhds hball0)
    filter_upwards [h1, h2] with t h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hQ, hF, nhdsWithin_le_nhds hβb, nhdsWithin_le_nhds hγb] with t hQt hFt hβt hγt
  refine ⟨_, hβt.2.1, ?_⟩
  have hxR : e.symm (β t) ∈ L.R := by
    refine ⟨e.map_target hβt.2.2, ?_⟩
    show e (e.symm (β t)) ∈ Metric.ball (e x₀) D.r
    rw [e.right_inv hβt.2.2]; exact hβt.1
  have hyR : γ t ∈ L.R := ⟨hγt.1, hγt.2⟩
  have hT : L.RelT (e.symm (β t)) (γ t) := by
    show S.ChartT e P.he (e (e.symm (β t))) (D.Φ (e (e.symm (β t))) (e (γ t)))
    rw [e.right_inv hβt.2.2]
    exact ⟨hQt, hFt⟩
  exact L.chron_of_relT hxR hyR hT

/-- The parameters of nearby points of `Sg` lie in a prescribed parameter ball. -/
theorem SpacelikePatch.exists_nhds_param {Sg : Set X} (P : S.SpacelikePatch Sg F) {x : X}
    (hx : x ∈ Sg) (hxU : x ∈ P.U) {r : ℝ} (hr : 0 < r) :
    ∃ O ∈ 𝓝 x, O ⊆ P.U ∩ P.e.source ∧ ∀ z ∈ Sg ∩ O,
      P.ψ (P.e z) ∈ Metric.ball (P.ψ (P.e x)) r := by
  obtain ⟨hy₀, hxeq, hφeq⟩ := P.param hx hxU
  have hxsrc : x ∈ P.e.source := by rw [← hxeq]; exact P.mem_source hy₀
  obtain ⟨W, hWo, hWeq⟩ := (continuousOn_iff'.1 P.cont_ψ) (Metric.ball (P.ψ (P.e x)) r)
    Metric.isOpen_ball
  have hexW : P.e x ∈ W := by
    have h1 : P.e x ∈ P.ψ ⁻¹' Metric.ball (P.ψ (P.e x)) r ∩ P.φ '' P.V :=
      ⟨Metric.mem_ball_self hr, ⟨_, hy₀, hφeq⟩⟩
    rw [hWeq] at h1; exact h1.1
  refine ⟨P.U ∩ P.e.source ∩ P.e ⁻¹' W, Filter.inter_mem (Filter.inter_mem
    (P.isOpen_U.mem_nhds hxU) (P.e.open_source.mem_nhds hxsrc))
    ((P.e.continuousAt hxsrc).preimage_mem_nhds (hWo.mem_nhds hexW)),
    fun z hz => ⟨hz.1.1, hz.1.2⟩, fun z ⟨hzS, hzO⟩ => ?_⟩
  obtain ⟨hyz, -, hφz⟩ := P.param hzS hzO.1.1
  have h1 : P.e z ∈ W ∩ P.φ '' P.V := ⟨hzO.2, ⟨_, hyz, hφz⟩⟩
  rw [← hWeq] at h1
  exact h1.1

/-- **Spacelike submanifolds are locally achronal** (strong causality). -/
theorem isLocallyAchronal_of_patches [FiniteDimensional ℝ F] {Sg : Set X}
    (hsc : ∀ x, S.StronglyCausalAt x) (hcov : ∀ x ∈ Sg, ∃ P : S.SpacelikePatch Sg F, x ∈ P.U) :
    S.IsLocallyAchronal Sg := by
  intro x hx
  obtain ⟨P, hxU⟩ := hcov x hx
  obtain ⟨hy₀, hxeq, hφeq⟩ := P.param hx hxU
  set y₀ := P.ψ (P.e x)
  have hxsrc : x ∈ P.e.source := by rw [← hxeq]; exact P.mem_source hy₀
  set L := S.lcChartOf P.he hxsrc
  obtain ⟨r, hr, -, -, hpos⟩ := L.D.spacelike_local P.isOpen_V P.smooth hy₀ hφeq
    (fun u hu => by
      show 0 < (S.metric P.e P.he).g (P.e x) (fderiv ℝ P.φ y₀ u) (fderiv ℝ P.φ y₀ u)
      rw [← hφeq]; exact P.spacelike y₀ hy₀ u hu)
  obtain ⟨V', hV', hV'R, hcaus⟩ := hsc x L.R L.R_mem_nhds
  obtain ⟨O, hO, hOsub, hOpar⟩ := P.exists_nhds_param hx hxU hr
  refine ⟨V' ∩ O, Filter.inter_mem hV' hO, fun z₁ hz₁ z₂ hz₂ hchr => ?_⟩
  obtain ⟨hy₁V, hz₁eq, hφ₁⟩ := P.param hz₁.1 (hOsub hz₁.2.2).1
  obtain ⟨hy₂V, hz₂eq, hφ₂⟩ := P.param hz₂.1 (hOsub hz₂.2.2).1
  have hy₁b := hOpar z₁ ⟨hz₁.1, hz₁.2.2⟩
  have hy₂b := hOpar z₂ ⟨hz₂.1, hz₂.2.2⟩
  by_cases hy : P.ψ (P.e z₁) = P.ψ (P.e z₂)
  · have hz : z₁ = z₂ := by rw [← hz₁eq, ← hz₂eq, hy]
    subst hz
    exact (hsc z₁).not_chron_self hchr
  · obtain ⟨c, a, b, hc, hca, hcb⟩ := hchr
    have hcR : ∀ t ∈ Icc a b, c t ∈ L.R :=
      hcaus c a b hc.causal (by rw [hca]; exact hz₁.2.1) (by rw [hcb]; exact hz₂.2.1)
    have hz₁R : z₁ ∈ L.R := hV'R hz₁.2.1
    have hT := L.timelike_curve hz₁R hc hcR (by rw [hca]; exact L.rel_self hz₁R)
    rw [hcb] at hT
    have h1 := hT.1
    have hLe : L.e = P.e := rfl
    simp only [hLe] at h1
    rw [← hφ₁, ← hφ₂] at h1
    have := hpos _ hy₁b _ hy₂b hy
    exact absurd h1 (not_lt.2 this.le)

end LorentzSpacetime

end SingularityLab.Geometry
