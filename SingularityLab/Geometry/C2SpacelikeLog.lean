import SingularityLab.Geometry.C2InitialNormality

/-! Finite-dimensional C¹ local-log positivity on a spacelike
parametrization. The stated analytic derivative/continuity facts will be instantiated with
actual SG26 log data; no LorentzSpacetime smooth geometry or geometric conclusion provider. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
/-- Two-point C¹ log with actual diagonal derivative preserves strict spacelikeness locally. -/
theorem c2_spacelike_two_point_log {x₀ : E} {R₀ : ℝ} (hR : 0 < R₀)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContinuousAt g x₀) {Φ : E → E → E}
    (hlogc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x₀, x₀))
    (hlogd : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x₀, x₀))
    (hself : ∀ x ∈ Metric.ball x₀ R₀, Φ x x = 0)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {φ : F' → E} {V : Set F'} {y₀ : F'} (hV : IsOpen V)
    (hφ : ContDiffAt ℝ 1 φ y₀) (hy₀ : y₀ ∈ V) (hφ0 : φ y₀ = x₀)
    (hsp : ∀ u, u ≠ 0 → 0 < g x₀ (fderiv ℝ φ y₀ u) (fderiv ℝ φ y₀ u)) :
    ∃ r > 0, Metric.ball y₀ r ⊆ V ∧
      (∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ R₀) ∧
      ∀ y₁ ∈ Metric.ball y₀ r, ∀ y₂ ∈ Metric.ball y₀ r, y₁ ≠ y₂ →
        0 < g (φ y₁) (Φ (φ y₁) (φ y₂)) (Φ (φ y₁) (φ y₂)) := by
  classical
  have hx₀ : x₀ ∈ Metric.ball x₀ R₀ := Metric.mem_ball_self hR
  have hφa : ContDiffAt ℝ 1 φ y₀ := hφ
  set Dφ := fderiv ℝ φ y₀
  set g₀ := g x₀
  -- coercivity of the induced metric
  obtain ⟨c₀, hc₀, hcoer⟩ := exists_coercive (q := fun u => g₀ (Dφ u) (Dφ u))
    ((g₀.continuous₂.comp ((Dφ.continuous).prodMk Dφ.continuous))) hsp
    (fun c u => by simp only [map_smul, _root_.smul_apply, smul_eq_mul]; ring)
  -- strict differentiability of `H(y₁,y₂) = Φ(φ y₁, φ y₂)`
  set H : F' × F' → E := fun q => Φ (φ q.1) (φ q.2)
  have hpair : HasFDerivAt (fun q : F' × F' => (φ q.1, φ q.2))
      ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
      (y₀, y₀) := by
    have h1 := (hφa.differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp (y₀, y₀) hasFDerivAt_fst).prodMk (h1.comp (y₀, y₀) hasFDerivAt_snd)
  have hΦd : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (φ y₀, φ y₀) := by
    rw [hφ0]; exact hlogd
  set DH := (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E).comp
    ((Dφ.comp (ContinuousLinearMap.fst ℝ F' F')).prod (Dφ.comp (ContinuousLinearMap.snd ℝ F' F')))
  have hHd : HasFDerivAt H DH (y₀, y₀) :=
    HasFDerivAt.comp (g := fun q : E × E => Φ q.1 q.2) (f := fun q : F' × F' => (φ q.1, φ q.2))
      (y₀, y₀) hΦd hpair
  have hHc : ContDiffAt ℝ 1 H (y₀, y₀) := by
    have hΦc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (φ y₀, φ y₀) := by
      rw [hφ0]; exact hlogc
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
  have hgc : ContinuousAt (fun y => g (φ y)) y₀ :=
    ContinuousAt.comp (g := g) (f := φ) (x := y₀) (by rw [hφ0]; exact
      hg) hφa.continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂p⟩ := Metric.continuousAt_iff.1 hgc η hη
  obtain ⟨δ₃, hδ₃, hδ₃p⟩ := Metric.isOpen_iff.1 hV y₀ hy₀
  obtain ⟨δ₄, hδ₄, hδ₄p⟩ := Metric.continuousAt_iff.1 hφa.continuousAt R₀ hR
  set r := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ y ∈ Metric.ball y₀ r, φ y ∈ Metric.ball x₀ R₀ := fun y hy => by
    have := hδ₄p (lt_of_lt_of_le hy hr4); rwa [hφ0] at this
  refine ⟨r, hr, fun y hy => hδ₃p (Metric.ball_subset_ball hr3 hy), hball, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
  -- the first-order expansion
  have hp : dist ((y₁, y₂), (y₁, y₁)) ((y₀, y₀), (y₀, y₀)) < δ₁ := by
    have h1 : dist y₁ y₀ < δ₁ := lt_of_lt_of_le hy₁ hr1
    have h2 : dist y₂ y₀ < δ₁ := lt_of_lt_of_le hy₂ hr1
    simp only [Prod.dist_eq]
    exact max_lt (max_lt h1 h2) (max_lt h1 h1)
  have hest := hδ₁p hp
  have hH0 : H (y₁, y₁) = 0 := hself _ (hball y₁ hy₁)
  set a := y₂ - y₁
  have ha : a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hDH : DH ((y₁, y₂) - (y₁, y₁)) = Dφ a := by simp [DH, a]
  have hna : ‖((y₁, y₂) - (y₁, y₁) : F' × F')‖ = ‖a‖ := by simp [a, Prod.norm_def]
  simp only [hH0, sub_zero, hDH, hna] at hest
  set Hv := Φ (φ y₁) (φ y₂)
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
  have hdist : dist (g (φ y₁)) (g (φ y₀)) < η := hδ₂p (lt_of_lt_of_le hy₁ hr2)
  rw [hφ0] at hdist
  have hdiff : |g (φ y₁) Hv Hv - g₀ Hv Hv| ≤ η * ‖Hv‖ * ‖Hv‖ := by
    have h1 := (g (φ y₁) - g₀).le_opNorm₂ Hv Hv
    rw [Real.norm_eq_abs] at h1
    simp only [_root_.sub_apply] at h1
    refine h1.trans ?_
    have : ‖g (φ y₁) - g₀‖ ≤ η := by rw [← dist_eq_norm]; exact hdist.le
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
  have n1 := neg_abs_le (g (φ y₁) Hv Hv - g₀ Hv Hv)
  have hc4 : 0 < c₀ / 4 * ‖a‖ ^ 2 := by positivity
  linarith

end SingularityLab.Geometry
