import SingularityLab.Geometry.SG40Corr

/-!
# SG-40 general proofs, part 3: G37 (weak-regularity uniform criterion for chart corrections)

The uniform remainder control is **proved**: a fixed-`t` second-order Taylor bound by the mean value
inequality, joint continuity of the uncorrected second `s`-derivative, the strict derivative of the
`C²` chart metric along the correction, and compactness (`box_Icc`).  No `t`-regularity of any
`s`-derivative and no joint `C²` of the family is assumed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG40Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### One-variable second-order Taylor bound -/

theorem abs_le_of_mem_uIcc {σ s : ℝ} (h : σ ∈ uIcc 0 s) : |σ| ≤ |s| := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at h; rw [abs_of_nonneg h.1, abs_of_nonneg hs]; exact h.2
  · rw [uIcc_of_ge hs] at h; rw [abs_of_nonpos h.2, abs_of_nonpos hs]; linarith [h.1]

theorem taylor2_bound {φ φ₁ φ₂ : ℝ → ℝ} {s C : ℝ}
    (h1 : ∀ σ ∈ uIcc 0 s, HasDerivAt φ (φ₁ σ) σ) (h2 : ∀ σ ∈ uIcc 0 s, HasDerivAt φ₁ (φ₂ σ) σ)
    (hC : ∀ σ ∈ uIcc 0 s, |φ₂ σ - φ₂ 0| ≤ C) :
    |φ s - φ 0 - s * φ₁ 0 - s ^ 2 / 2 * φ₂ 0| ≤ C * s ^ 2 := by
  have h0 : (0 : ℝ) ∈ uIcc 0 s := left_mem_uIcc
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0 h0)
  have hψ₁ : ∀ σ ∈ uIcc 0 s, ‖φ₁ σ - φ₁ 0 - σ * φ₂ 0‖ ≤ C * |s| := by
    intro σ hσ
    have hsub : uIcc 0 σ ⊆ uIcc 0 s := uIcc_subset_uIcc h0 hσ
    have hd : ∀ r ∈ uIcc 0 σ, HasDerivWithinAt (fun r => φ₁ r - r * φ₂ 0) (φ₂ r - φ₂ 0)
        (uIcc 0 σ) r := fun r hr =>
      (((h2 r (hsub hr)).sub ((hasDerivAt_id r).mul_const (φ₂ 0))).congr_deriv
        (by simp)).hasDerivWithinAt
    have hb : ∀ r ∈ uIcc 0 σ, ‖φ₂ r - φ₂ 0‖ ≤ C := fun r hr => by
      rw [Real.norm_eq_abs]; exact hC r (hsub hr)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 σ)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, sub_zero] at h
    rw [Real.norm_eq_abs, show φ₁ σ - φ₁ 0 - σ * φ₂ 0 = φ₁ σ - σ * φ₂ 0 - (φ₁ 0 - 0 * φ₂ 0) by ring]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc hσ) hC0)
  have hd : ∀ r ∈ uIcc 0 s, HasDerivWithinAt (fun r => φ r - r * φ₁ 0 - r ^ 2 / 2 * φ₂ 0)
      (φ₁ r - φ₁ 0 - r * φ₂ 0) (uIcc 0 s) r := fun r hr => by
    have h := ((h1 r hr).sub ((hasDerivAt_id r).mul_const (φ₁ 0))).sub
      (((hasDerivAt_pow 2 r).div_const 2).mul_const (φ₂ 0))
    exact (h.congr_deriv (by simp)).hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hψ₁ (convex_uIcc 0 s)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  rw [show φ s - φ 0 - s * φ₁ 0 - s ^ 2 / 2 * φ₂ 0 =
    φ s - s * φ₁ 0 - s ^ 2 / 2 * φ₂ 0 - (φ 0 - 0 * φ₁ 0 - 0 ^ 2 / 2 * φ₂ 0) by ring]
  calc _ ≤ C * |s| * |s| := h
    _ = C * s ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring

/-- **Uniform fixed-`t` Taylor bound** from a jointly continuous second `s`-derivative. -/
theorem unif_taylor {D D₁ D₂ : ℝ → ℝ → ℝ} {a b η l r : ℝ} (hη : 0 < η) (hla : l < a)
    (hbr : b < r)
    (hd : ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r,
      HasDerivAt (fun σ => D σ t) (D₁ s t) s ∧ HasDerivAt (fun σ => D₁ σ t) (D₂ s t) s)
    (hc : ContinuousOn (fun p : ℝ × ℝ => D₂ p.1 p.2) (Ioo (-η) η ×ˢ Ioo l r)) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      |D s t - D 0 t - s * D₁ 0 t - s ^ 2 / 2 * D₂ 0 t| ≤ ε * s ^ 2 := by
  intro ε hε
  have hBo : IsOpen (Ioo (-η) η ×ˢ Ioo l r) := isOpen_Ioo.prod isOpen_Ioo
  have hc0 : ContinuousOn (fun p : ℝ × ℝ => D₂ 0 p.2) (Ioo (-η) η ×ˢ Ioo l r) :=
    hc.comp (continuousOn_const.prodMk continuousOn_snd) fun p hp => ⟨⟨by linarith, hη⟩, hp.2⟩
  have hO := ((hc.sub hc0).abs).isOpen_inter_preimage hBo (isOpen_Iio (a := ε))
  obtain ⟨δ, hδ, hbox⟩ := box_Icc hO (a := a) (c := b) fun t ht =>
    ⟨⟨⟨by linarith, hη⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, by simp [hε]⟩
  refine ⟨δ, hδ, fun s hs t ht => ?_⟩
  have hmem : ∀ σ ∈ uIcc 0 s, (σ, t) ∈ (Ioo (-η) η ×ˢ Ioo l r) ∩
      (fun p : ℝ × ℝ => |D₂ p.1 p.2 - D₂ 0 p.2|) ⁻¹' Iio ε := fun σ hσ =>
    hbox σ (abs_le.1 ((abs_le_of_mem_uIcc hσ).trans (abs_le.2 hs))) t ht
  exact taylor2_bound (φ := fun σ => D σ t) (φ₁ := fun σ => D₁ σ t) (φ₂ := fun σ => D₂ σ t)
    (fun σ hσ => (hd σ (hmem σ hσ).1.1 t (hmem σ hσ).1.2).1)
    (fun σ hσ => (hd σ (hmem σ hσ).1.1 t (hmem σ hσ).1.2).2)
    (fun σ hσ => (hmem σ hσ).2.le)

/-! ### The correction expansion of the chart metric -/

theorem corr_identity (M : LorentzMetricC2 E) {z : E} (hz : z ∈ M.U) (u N N' : E) (s K₀ : ℝ)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    M.g (z + s ^ 2 • N) (u + s ^ 2 • N') (u + s ^ 2 • N') - M.g z u u - s ^ 2 * K₀ =
      (M.g (z + s ^ 2 • N) - M.g z - D (z + s ^ 2 • N - z)) (u + s ^ 2 • N') (u + s ^ 2 • N') +
        s ^ 2 * (D N (u + s ^ 2 • N') (u + s ^ 2 • N') + 2 * M.g z u N' +
          s ^ 2 * M.g z N' N' - K₀) := by
  have hs : z + s ^ 2 • N - z = s ^ 2 • N := by abel
  rw [hs]
  simp only [map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [M.symm hz N' u]
  ring

set_option maxHeartbeats 1000000 in
theorem corr_expand (M : LorentzMetricC2 E) {x u : ℝ × ℝ → E} {N N' : ℝ → E} {p₀ : ℝ × ℝ}
    (hp₀ : p₀.1 = 0) (hx : ContinuousAt x p₀) (hu : ContinuousAt u p₀) (hN : ContinuousAt N p₀.2)
    (hN' : ContinuousAt N' p₀.2) (hU : x p₀ ∈ M.U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, |M.g (x p + p.1 ^ 2 • N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) -
      M.g (x p) (u p) (u p) - p.1 ^ 2 * (fderiv ℝ M.g (x p₀) (N p₀.2) (u p₀) (u p₀) +
        2 * M.g (x p₀) (u p₀) (N' p₀.2))| ≤ ε * p.1 ^ 2 := by
  set D := fderiv ℝ M.g (x p₀) with hDdef
  set K₀ := D (N p₀.2) (u p₀) (u p₀) + 2 * M.g (x p₀) (u p₀) (N' p₀.2) with hK₀
  have hstrict : HasStrictFDerivAt M.g D (x p₀) := (M.contDiffAt_g hU).hasStrictFDerivAt (by norm_num)
  have hgc : ContinuousAt M.g (x p₀) := (M.contDiffAt_g hU).continuousAt
  have hN2 : ContinuousAt (fun p : ℝ × ℝ => N p.2) p₀ :=
    ContinuousAt.comp (g := N) (f := fun p : ℝ × ℝ => p.2) (x := p₀) hN continuousAt_snd
  have hN'2 : ContinuousAt (fun p : ℝ × ℝ => N' p.2) p₀ :=
    ContinuousAt.comp (g := N') (f := fun p : ℝ × ℝ => p.2) (x := p₀) hN' continuousAt_snd
  have hs : ContinuousAt (fun p : ℝ × ℝ => p.1) p₀ := continuousAt_fst
  have hy : ContinuousAt (fun p : ℝ × ℝ => x p + p.1 ^ 2 • N p.2) p₀ := hx.add ((hs.pow 2).smul hN2)
  have hy0 : x p₀ + p₀.1 ^ 2 • N p₀.2 = x p₀ := by rw [hp₀]; simp
  have hu' : ContinuousAt (fun p : ℝ × ℝ => u p + p.1 ^ 2 • N' p.2) p₀ := hu.add ((hs.pow 2).smul hN'2)
  have hu'0 : u p₀ + p₀.1 ^ 2 • N' p₀.2 = u p₀ := by rw [hp₀]; simp
  set B := ‖N p₀.2‖ * ‖u p₀‖ ^ 2 + 1 with hBdef
  have hB : 0 < B := by positivity
  have hBev : ∀ᶠ p in 𝓝 p₀, ‖N p.2‖ * ‖u p + p.1 ^ 2 • N' p.2‖ ^ 2 < B := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => ‖N p.2‖ * ‖u p + p.1 ^ 2 • N' p.2‖ ^ 2) p₀ :=
      hN2.norm.mul (hu'.norm.pow 2)
    have h0 : ‖N p₀.2‖ * ‖u p₀ + p₀.1 ^ 2 • N' p₀.2‖ ^ 2 < B := by rw [hu'0]; linarith
    exact hc.eventually (gt_mem_nhds h0)
  have hT : Tendsto (fun p : ℝ × ℝ => (x p + p.1 ^ 2 • N p.2, x p)) (𝓝 p₀) (𝓝 (x p₀, x p₀)) := by
    have h := hy.tendsto.prodMk_nhds hx.tendsto
    rwa [hy0] at h
  have hlo := (hasStrictFDerivAt_iff_isLittleO.1 hstrict).comp_tendsto hT
  have hA := hlo.def (show 0 < ε / (2 * B) by positivity)
  have hΦ : ContinuousAt (fun p : ℝ × ℝ => D (N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) +
      2 * M.g (x p) (u p) (N' p.2) + p.1 ^ 2 * M.g (x p) (N' p.2) (N' p.2)) p₀ := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => D (N p.2)) p₀ := D.continuous.continuousAt.comp hN2
    have hgx : ContinuousAt (fun p : ℝ × ℝ => M.g (x p)) p₀ := hgc.comp hx
    exact ((h1.clm_apply hu').clm_apply hu' |>.add (continuousAt_const.mul
      ((hgx.clm_apply hu).clm_apply hN'2))).add ((hs.pow 2).mul ((hgx.clm_apply hN'2).clm_apply hN'2))
  have hΦ0 : D (N p₀.2) (u p₀ + p₀.1 ^ 2 • N' p₀.2) (u p₀ + p₀.1 ^ 2 • N' p₀.2) +
      2 * M.g (x p₀) (u p₀) (N' p₀.2) + p₀.1 ^ 2 * M.g (x p₀) (N' p₀.2) (N' p₀.2) = K₀ := by
    rw [hu'0, hp₀]; simp [hK₀]
  have hΦev := (hΦ.eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / 2 by positivity)))
  have hUev : ∀ᶠ p in 𝓝 p₀, x p ∈ M.U := hx.preimage_mem_nhds (M.isOpen_U.mem_nhds hU)
  filter_upwards [hA, hΦev, hBev, hUev] with p h1 h2 h3 h4
  have h2' : |D (N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) +
      2 * M.g (x p) (u p) (N' p.2) + p.1 ^ 2 * M.g (x p) (N' p.2) (N' p.2) - K₀| ≤ ε / 2 := by
    rw [← Real.dist_eq]; rw [hΦ0] at h2; exact h2
  simp only [Function.comp] at h1
  rw [corr_identity M h4 (u p) (N p.2) (N' p.2) p.1 K₀ D]
  have hn : ‖x p + p.1 ^ 2 • N p.2 - x p‖ = p.1 ^ 2 * ‖N p.2‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hn] at h1
  set Q := M.g (x p + p.1 ^ 2 • N p.2) - M.g (x p) - D (x p + p.1 ^ 2 • N p.2 - x p)
  have hQ : |Q (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2)| ≤ ε / 2 * p.1 ^ 2 := by
    have h := Q.le_opNorm₂ (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2)
    rw [← Real.norm_eq_abs]
    have hs2 : 0 ≤ p.1 ^ 2 := sq_nonneg _
    calc ‖Q (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2)‖
        ≤ ‖Q‖ * ‖u p + p.1 ^ 2 • N' p.2‖ * ‖u p + p.1 ^ 2 • N' p.2‖ := h
      _ ≤ ε / (2 * B) * (p.1 ^ 2 * ‖N p.2‖) * ‖u p + p.1 ^ 2 • N' p.2‖ ^ 2 := by
          rw [mul_assoc, ← sq]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ε / (2 * B) * p.1 ^ 2 * (‖N p.2‖ * ‖u p + p.1 ^ 2 • N' p.2‖ ^ 2) := by ring
      _ ≤ ε / (2 * B) * p.1 ^ 2 * B := by
          apply mul_le_mul_of_nonneg_left h3.le; positivity
      _ = ε / 2 * p.1 ^ 2 := by field_simp
  have hR : |p.1 ^ 2 * (D (N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) +
      2 * M.g (x p) (u p) (N' p.2) + p.1 ^ 2 * M.g (x p) (N' p.2) (N' p.2) - K₀)| ≤
        ε / 2 * p.1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right h2' (sq_nonneg _)
  calc _ ≤ |Q (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2)| + |p.1 ^ 2 *
      (D (N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) +
        2 * M.g (x p) (u p) (N' p.2) + p.1 ^ 2 * M.g (x p) (N' p.2) (N' p.2) - K₀)| := abs_add_le _ _
    _ ≤ ε / 2 * p.1 ^ 2 + ε / 2 * p.1 ^ 2 := add_le_add hQ hR
    _ = ε * p.1 ^ 2 := by ring

/-- **Uniform correction expansion** by compactness. -/
theorem unif_corr (M : LorentzMetricC2 E) {x u : ℝ × ℝ → E} {N N' : ℝ → E} {a b : ℝ}
    (hx : ∀ t ∈ Icc a b, ContinuousAt x (0, t)) (hu : ∀ t ∈ Icc a b, ContinuousAt u (0, t))
    (hN : ∀ t ∈ Icc a b, ContinuousAt N t) (hN' : ∀ t ∈ Icc a b, ContinuousAt N' t)
    (hU : ∀ t ∈ Icc a b, x (0, t) ∈ M.U) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc a b,
      |M.g (x (s, t) + s ^ 2 • N t) (u (s, t) + s ^ 2 • N' t) (u (s, t) + s ^ 2 • N' t) -
        M.g (x (s, t)) (u (s, t)) (u (s, t)) - s ^ 2 *
          (fderiv ℝ M.g (x (0, t)) (N t) (u (0, t)) (u (0, t)) +
            2 * M.g (x (0, t)) (u (0, t)) (N' t))| ≤ ε * s ^ 2 := by
  intro ε hε
  set C : ℝ → ℝ := fun t => fderiv ℝ M.g (x (0, t)) (N t) (u (0, t)) (u (0, t)) +
    2 * M.g (x (0, t)) (u (0, t)) (N' t) with hCdef
  set O := {p : ℝ × ℝ | |M.g (x p + p.1 ^ 2 • N p.2) (u p + p.1 ^ 2 • N' p.2)
    (u p + p.1 ^ 2 • N' p.2) - M.g (x p) (u p) (u p) - p.1 ^ 2 * C p.2| ≤ ε * p.1 ^ 2} with hOdef
  have hO : ∀ t ∈ Icc a b, O ∈ 𝓝 ((0 : ℝ), t) := fun t ht => by
    have h1 := corr_expand M (p₀ := ((0 : ℝ), t)) rfl (hx t ht) (hu t ht) (hN t ht) (hN' t ht)
      (hU t ht) (half_pos hε)
    have hline : ContinuousAt (fun r : ℝ => ((0 : ℝ), r)) t :=
      (Continuous.prodMk continuous_const continuous_id).continuousAt
    have hx0 : ContinuousAt (fun r => x (0, r)) t :=
      ContinuousAt.comp (g := x) (f := fun r : ℝ => ((0 : ℝ), r)) (x := t) (hx t ht) hline
    have hu0 : ContinuousAt (fun r => u (0, r)) t :=
      ContinuousAt.comp (g := u) (f := fun r : ℝ => ((0 : ℝ), r)) (x := t) (hu t ht) hline
    have hDg : ContinuousAt (fun r => fderiv ℝ M.g (x (0, r))) t :=
      ContinuousAt.comp (g := fderiv ℝ M.g) (f := fun r => x (0, r)) (x := t)
        (M.contDiffOn_fderiv_g.continuousOn.continuousAt (M.isOpen_U.mem_nhds (hU t ht))) hx0
    have hg : ContinuousAt (fun r => M.g (x (0, r))) t :=
      ContinuousAt.comp (g := M.g) (f := fun r => x (0, r)) (x := t)
        (M.contDiffAt_g (hU t ht)).continuousAt hx0
    have hC : ContinuousAt C t :=
      (((hDg.clm_apply (hN t ht)).clm_apply hu0).clm_apply hu0).add
        (continuousAt_const.mul ((hg.clm_apply hu0).clm_apply (hN' t ht)))
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), t), |C p.2 - C t| ≤ ε / 2 := by
      have hC2 : ContinuousAt (fun p : ℝ × ℝ => C p.2) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := C) (f := fun p : ℝ × ℝ => p.2) (x := ((0 : ℝ), t)) hC continuousAt_snd
      filter_upwards [hC2.eventually (Metric.closedBall_mem_nhds _ (half_pos hε))] with p hp
      rwa [Real.dist_eq] at hp
    filter_upwards [h1, h2] with p hp1 hp2
    show |_ - p.1 ^ 2 * C p.2| ≤ ε * p.1 ^ 2
    have hp1' : |M.g (x p + p.1 ^ 2 • N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) -
        M.g (x p) (u p) (u p) - p.1 ^ 2 * C t| ≤ ε / 2 * p.1 ^ 2 := hp1
    have hs2 : 0 ≤ p.1 ^ 2 := sq_nonneg _
    calc _ = |(M.g (x p + p.1 ^ 2 • N p.2) (u p + p.1 ^ 2 • N' p.2) (u p + p.1 ^ 2 • N' p.2) -
          M.g (x p) (u p) (u p) - p.1 ^ 2 * C t) - p.1 ^ 2 * (C p.2 - C t)| := by ring_nf
      _ ≤ ε / 2 * p.1 ^ 2 + p.1 ^ 2 * (ε / 2) := by
          refine (abs_sub _ _).trans (add_le_add hp1' ?_)
          rw [abs_mul, abs_of_nonneg hs2]; exact mul_le_mul_of_nonneg_left hp2 hs2
      _ = ε * p.1 ^ 2 := by ring
  obtain ⟨δ, hδ, hbox⟩ := box_Icc isOpen_interior fun t ht => mem_interior_iff_mem_nhds.2 (hO t ht)
  exact ⟨δ, hδ, fun s hs t ht => interior_subset (s := O) (hbox s hs t ht)⟩

/-! ### Curve facts -/

theorem c1_of_hasDerivAt_Ioo {f f' : ℝ → E} {t c d : ℝ} (ht : t ∈ Ioo c d)
    (hd : ∀ r ∈ Ioo c d, HasDerivAt f (f' r) r) (hc : ContinuousOn f' (Ioo c d)) :
    ContDiffAt ℝ 1 f t := by
  have hO : IsOpen (Ioo c d) := isOpen_Ioo
  have h : ContDiffOn ℝ 1 f (Ioo c d) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_zero.2 hc).congr fun r hr => (hd r hr).deriv
  exact h.contDiffAt (Ioo_mem_nhds ht.1 ht.2)

theorem c1CurveAt_of_chart {c : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hc : ContinuousAt c t) (hte : c t ∈ e.source)
    (h1 : ContDiffAt ℝ 1 (fun r => e (c r)) t) : C1CurveAt (E := E) c t := by
  refine ⟨hc, ?_⟩
  set p := chartAt E (c t) with hpdef
  have hp : p ∈ atlas E X := chart_mem_atlas E (c t)
  set ψ := transition e p with hψdef
  have hψc : ContDiffOn ℝ (⊤ : ℕ∞) ψ ψ.source := (transition_contDiffOn he hp).1
  have hy : e (c t) ∈ ψ.source := by
    simp only [hψdef, transition, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨e.map_source hte, by rw [e.left_inv hte]; exact mem_chart_source E (c t)⟩
  have hcomp : ContDiffAt ℝ 1 (fun r => ψ (e (c r))) t :=
    ((hψc.contDiffAt (ψ.open_source.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)).comp
      (f := fun r => e (c r)) t h1
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ r in 𝓝 t, c r ∈ e.source := hc.preimage_mem_nhds (e.open_source.mem_nhds hte)
  filter_upwards [hev] with r hr
  show p (c r) = p (e.symm (e (c r)))
  rw [e.left_inv hr]

theorem vel_shift (c : ℝ → X) (a r : ℝ) :
    vel (E := E) (fun r => c (a + r)) r = vel (E := E) c (a + r) :=
  deriv_comp_const_add (fun t => chartAt E (c (a + r)) (c t)) a r

theorem ftl_shift (S : LorentzSpacetimeC2 E X) {c : ℝ → X} {a b : ℝ}
    (h : S.IsFutureTimelikeC1On (fun r => c (a + r)) 0 (b - a)) : S.IsFutureTimelikeC1On c a b := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := h (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hca : (fun r => c (a + (r - a))) = c := funext fun r => by rw [add_sub_cancel]
  have hsub : ContDiff ℝ 1 (fun r : ℝ => r - a) := contDiff_id.sub contDiff_const
  have hta : a + (t - a) = t := add_sub_cancel _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ContinuousAt.comp (g := fun r => c (a + r)) (f := fun r : ℝ => r - a) (x := t) h1
      (continuous_id.sub continuous_const).continuousAt
    rw [Function.comp_def, hca] at this
    exact this
  · have := ContDiffAt.comp (g := fun r => chartAt E (c (a + (t - a))) (c (a + r)))
      (f := fun r : ℝ => r - a) t h2 hsub.contDiffAt
    simp only [Function.comp_def, hta] at this
    rw [show (fun r => chartAt E (c t) (c (a + (r - a)))) = fun r => chartAt E (c t) (c r) from
      funext fun r => by rw [add_sub_cancel]] at this
    exact this
  · have h3' := h3
    simp only [LorentzSpacetimeC2.gA, vel_shift, hta] at h3'
    exact h3'
  · have h4' := h4
    rw [vel_shift, hta] at h4'
    simpa only [hta] using h4'

theorem c1_shift {c : ℝ → X} {a r : ℝ} (h : C1CurveAt (E := E) c (a + r)) :
    C1CurveAt (E := E) (fun r => c (a + r)) r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨ContinuousAt.comp (g := c) (f := fun r : ℝ => a + r) (x := r) h1
    (continuous_const.add continuous_id).continuousAt, ?_⟩
  exact ContDiffAt.comp (g := fun t => chartAt E (c (a + r)) (c t)) (f := fun r : ℝ => a + r) r h2
    (contDiffAt_const.add contDiffAt_id)

/-! ### G37 -/

set_option maxHeartbeats 8000000 in
theorem correctedPieceCriterion (S : LorentzSpacetimeC2 E X) : CorrectedPieceCriterion S := by
  intro F γ I e he ν ν' L L' D₁ D₂ a b η l r hγ hlrI hla hab hbr hη hF0 hbox hxc huc hD₂c hνL
    hν'c hL'c hn hD0 hD10
  set M := S.metric e he with hMdef
  have hU : M.U = e.target := S.domain e he
  set x : ℝ × ℝ → E := famRead e F with hxdef
  set u : ℝ × ℝ → E := famVelRead e F with hudef
  set N : ℝ → E := fun t => ν t • L t with hNdef
  set N' : ℝ → E := fun t => ν' t • L t + ν t • L' t with hN'def
  have hBo : IsOpen (Ioo (-η) η ×ˢ Ioo l r) := isOpen_Ioo.prod isOpen_Ioo
  have hIab : ∀ t ∈ Icc a b, t ∈ Ioo l r := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0η : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  have hbn : ∀ t ∈ Icc a b, Ioo (-η) η ×ˢ Ioo l r ∈ 𝓝 ((0 : ℝ), t) := fun t ht =>
    hBo.mem_nhds ⟨h0η, hIab t ht⟩
  have hxat : ∀ t ∈ Icc a b, ContinuousAt x (0, t) := fun t ht => hxc.continuousAt (hbn t ht)
  have huat : ∀ t ∈ Icc a b, ContinuousAt u (0, t) := fun t ht => huc.continuousAt (hbn t ht)
  have hNd : ∀ t ∈ Ioo l r, HasDerivAt N (N' t) t := fun t ht => by
    have h := (hνL t ht).1.smul (hνL t ht).2
    exact h.congr_deriv (by simp only [hN'def]; abel)
  have hνc : ContinuousOn ν (Ioo l r) := fun t ht => (hνL t ht).1.continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Ioo l r) := fun t ht => (hνL t ht).2.continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Ioo l r) := hνc.smul hLc
  have hN'c : ContinuousOn N' (Ioo l r) := (hν'c.smul hLc).add (hνc.smul hL'c)
  have hN'at : ∀ t ∈ Icc a b, ContinuousAt N' t := fun t ht =>
    hN'c.continuousAt (isOpen_Ioo.mem_nhds (hIab t ht))
  have hx0U : ∀ t ∈ Icc a b, x (0, t) ∈ M.U := fun t ht => by
    rw [hU]; exact e.map_source (hbox 0 h0η t (hIab t ht)).1
  -- the base reading is the chart geodesic
  have hγe : ∀ t ∈ Ioo l r, γ t ∈ e.source := fun t ht => by
    rw [← hF0 t ht]; exact (hbox 0 h0η t ht).1
  have hGgeo : M.IsGeodesic (fun t => e (γ t)) (Ioo l r) :=
    hγ.chart S he isOpen_Ioo isPreconnected_Ioo ⟨a, by linarith, by linarith⟩ hlrI hγe
  have hx0 : ∀ t ∈ Ioo l r, x (0, t) = e (γ t) := fun t ht => by
    show e (F 0 t) = e (γ t); rw [hF0 t ht]
  have hu0 : ∀ t ∈ Ioo l r, u (0, t) = deriv (fun r' => e (γ r')) t := fun t ht => by
    show deriv (fun r' => e (F 0 r')) t = deriv (fun r' => e (γ r')) t
    have hev : (fun r' => e (F 0 r')) =ᶠ[𝓝 t] fun r' => e (γ r') :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun r hr => by
        show e (F 0 r) = e (γ r); rw [hF0 r hr]
    exact hev.deriv_eq
  -- the algebra `C = −2ν′`
  have halg : ∀ t ∈ Icc a b, fderiv ℝ M.g (x (0, t)) (N t) (u (0, t)) (u (0, t)) +
      2 * M.g (x (0, t)) (u (0, t)) (N' t) = -2 * ν' t := by
    intro t ht
    have htI := hIab t ht
    rw [hx0 t htI, hu0 t htI]
    set G := fun r => e (γ r) with hGdef
    set T := deriv G with hTdef
    have hGU : G t ∈ M.U := hGgeo.mem_U t htI
    have hlamd : HasDerivAt (fun r => M.g (G r) (L r) (T r))
        (fderiv ℝ M.g (G t) (T t) (L t) (T t) + M.g (G t) (L' t) (T t) +
          M.g (G t) (L t) (-M.Γ (G t) (T t) (T t))) t := by
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        ((M.contDiffAt_g hGU).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
          (hGgeo.hasDerivAt t htI)
      have h := (hg.clm_apply (hνL t htI).2).clm_apply (hGgeo.hasDerivAt_deriv t htI)
      exact h.congr_deriv (by simp only [add_apply]; abel)
    have hlam0 : fderiv ℝ M.g (G t) (T t) (L t) (T t) + M.g (G t) (L' t) (T t) +
        M.g (G t) (L t) (-M.Γ (G t) (T t) (T t)) = 0 := by
      have hw : HasDerivWithinAt (fun r => M.g (G r) (L r) (T r)) 0 (Icc a b) t :=
        (hasDerivWithinAt_const t (Icc a b) (-1 : ℝ)).congr (fun r hr => hn r hr) (hn t ht)
      exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hlamd.hasDerivWithinAt hw
    have hlamt : M.g (G t) (L t) (T t) = -1 := hn t ht
    have hc := correction_algebra M (T := T t) (L := L t) (L' := L' t) hGU (ν t) (ν' t)
    rw [hlam0, hlamt] at hc
    simp only [map_smul, map_add, _root_.smul_apply, _root_.add_apply, smul_eq_mul] at hc
    simp only [hNdef, hN'def, map_smul, map_add, _root_.smul_apply, smul_eq_mul]
    rw [M.symm hGU (T t) (L t), M.symm hGU (T t) (L' t)]
    linarith
  -- chart formulas
  have hdens : ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo l r,
      famDensity S F s t = M.g (x (s, t)) (u (s, t)) (u (s, t)) := by
    intro s hs t ht
    obtain ⟨hsrc, hd, -, -⟩ := hbox s hs t ht
    have hcont : ContinuousAt (F s) t := by
      have hc : ContinuousAt (fun r => e (F s r)) t := hd.continuousAt
      have hsy : ContinuousAt (fun r => e.symm (e (F s r))) t :=
        ContinuousAt.comp (g := e.symm) (f := fun r => e (F s r)) (x := t)
          (e.continuousAt_symm (e.map_source hsrc)) hc
      refine hsy.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ r in 𝓝 t, F s r ∈ e.source :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun r hr => (hbox s hs r hr).1
      filter_upwards [hev] with r hr
      exact (e.left_inv hr).symm
    have hcd := curveDiffAt_of_chart hcont he hsrc hd.differentiableAt
    show S.gA (F s) (vel (F s)) (vel (F s)) t = _
    rw [S.gA_vel_chart hcd he hsrc, hd.deriv]
    rfl
  set W := (Ioo (-η) η ×ˢ Ioo l r) ∩ (fun p : ℝ × ℝ => x p + p.1 ^ 2 • N p.2) ⁻¹' e.target with hWdef
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => x p + p.1 ^ 2 • N p.2) (Ioo (-η) η ×ˢ Ioo l r) :=
      hxc.add ((continuousOn_fst.pow 2).smul (hNc.comp continuousOn_snd fun p hp => hp.2))
    exact hc.isOpen_inter_preimage hBo e.open_target
  have hW0 : ∀ t ∈ Icc a b, ((0 : ℝ), t) ∈ W := fun t ht =>
    ⟨⟨h0η, hIab t ht⟩, by simpa [hU] using hx0U t ht⟩
  obtain ⟨δW, hδW, hWbox⟩ := box_Icc hWo hW0
  -- the corrected slice in the chart
  have hcorr_chart : ∀ s t, (s, t) ∈ W →
      HasDerivAt (fun r => e (chartCorr e F ν L s r)) (u (s, t) + s ^ 2 • N' t) t ∧
      ContinuousAt (chartCorr e F ν L s) t ∧ chartCorr e F ν L s t ∈ e.source ∧
      e (chartCorr e F ν L s t) = x (s, t) + s ^ 2 • N t ∧
      (∀ᶠ r in 𝓝 t, (s, r) ∈ W) := by
    intro s t hW
    have hev : ∀ᶠ r in 𝓝 t, (s, r) ∈ W :=
      (Continuous.prodMk continuous_const continuous_id).continuousAt.preimage_mem_nhds
        (hWo.mem_nhds hW)
    have hloc : (fun r => e (chartCorr e F ν L s r)) =ᶠ[𝓝 t] fun r => x (s, r) + s ^ 2 • N r := by
      filter_upwards [hev] with r hr
      have hr2 : e (F s r) + (s ^ 2 * ν r) • L r ∈ e.target := by rw [mul_smul]; exact hr.2
      show e (e.symm (e (F s r) + (s ^ 2 * ν r) • L r)) = _
      rw [e.right_inv hr2, mul_smul]; rfl
    have hd : HasDerivAt (fun r => x (s, r) + s ^ 2 • N r) (u (s, t) + s ^ 2 • N' t) t :=
      (hbox s hW.1.1 t hW.1.2).2.1.add ((hNd t hW.1.2).const_smul (s ^ 2))
    have hT : e (F s t) + (s ^ 2 * ν t) • L t ∈ e.target := by
      rw [mul_smul]; exact hW.2
    refine ⟨hd.congr_of_eventuallyEq hloc, ?_, e.map_target hT, ?_, hev⟩
    · have hc : ContinuousAt (fun r => e (F s r) + (s ^ 2 * ν r) • L r) t := by
        have := hd.continuousAt
        refine this.congr_of_eventuallyEq ?_
        filter_upwards with r
        show e (F s r) + (s ^ 2 * ν r) • L r = x (s, r) + s ^ 2 • N r
        rw [mul_smul]; rfl
      exact ContinuousAt.comp (g := e.symm) (f := fun r => e (F s r) + (s ^ 2 * ν r) • L r) (x := t)
        (e.continuousAt_symm hT) hc
    · show e (e.symm (e (F s t) + (s ^ 2 * ν t) • L t)) = _
      rw [e.right_inv hT, mul_smul]; rfl
  have hdens' : ∀ s t, (s, t) ∈ W → famDensity S (chartCorr e F ν L) s t =
      M.g (x (s, t) + s ^ 2 • N t) (u (s, t) + s ^ 2 • N' t) (u (s, t) + s ^ 2 • N' t) := by
    intro s t hW
    obtain ⟨hd, hc, hsrc, heq, -⟩ := hcorr_chart s t hW
    have hcd := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
    show S.gA (chartCorr e F ν L s) (vel (chartCorr e F ν L s)) (vel (chartCorr e F ν L s)) t = _
    rw [S.gA_vel_chart hcd he hsrc, hd.deriv, heq]
  -- (a)
  have hTay := unif_taylor (D := fun s t => famDensity S F s t) (D₁ := D₁) (D₂ := D₂) hη hla hbr
    (fun s hs t ht => ⟨(hbox s hs t ht).2.2.1, (hbox s hs t ht).2.2.2⟩) hD₂c
  have hCor := unif_corr M (x := x) (u := u) (N := N) (N' := N') hxat huat
    (fun t ht => hNc.continuousAt (isOpen_Ioo.mem_nhds (hIab t ht))) hN'at hx0U
  have hA : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b,
      |famDensity S (chartCorr e F ν L) s t - s ^ 2 / 2 * (D₂ 0 t - 4 * ν' t)| ≤ ε * s ^ 2 := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hTay (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := hCor (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) (min δW (η / 2)), lt_min (lt_min hδ₁ hδ₂) (lt_min hδW (by linarith)),
      fun s hs t ht => ?_⟩
    have hs1 : s ∈ Icc (-δ₁) δ₁ := abs_le.1 (hs.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs2 : s ∈ Icc (-δ₂) δ₂ := abs_le.1 (hs.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hsW : s ∈ Icc (-δW) δW := abs_le.1 (hs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsη : s ∈ Ioo (-η) η := abs_lt.1 (lt_of_lt_of_le hs ((min_le_right _ _).trans
      ((min_le_right _ _).trans (by linarith))))
    have hW := hWbox s hsW t ht
    have e1 := h1 s hs1 t ht
    have e2 := h2 s hs2 t ht
    rw [hD0 t ht, hD10 t ht, hdens s hsη t (hIab t ht)] at e1
    rw [halg t ht] at e2
    rw [hdens' s t hW]
    calc _ = |(M.g (x (s, t) + s ^ 2 • N t) (u (s, t) + s ^ 2 • N' t) (u (s, t) + s ^ 2 • N' t) -
          M.g (x (s, t)) (u (s, t)) (u (s, t)) - s ^ 2 * (-2 * ν' t)) +
          (M.g (x (s, t)) (u (s, t)) (u (s, t)) - 0 - s * 0 - s ^ 2 / 2 * D₂ 0 t)| := by ring_nf
      _ ≤ ε / 2 * s ^ 2 + ε / 2 * s ^ 2 := (abs_add_le _ _).trans (add_le_add e2 e1)
      _ = ε * s ^ 2 := by ring
  refine ⟨hA, fun hneg hfut => ?_⟩
  -- (b) a uniform negative bound of the coefficient
  have hqc : ContinuousOn (fun t => D₂ 0 t - 4 * ν' t) (Icc a b) := by
    have h1 : ContinuousOn (fun t => D₂ 0 t) (Icc a b) :=
      hD₂c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨h0η, hIab t ht⟩
    have h2 : ContinuousOn ν' (Icc a b) := hν'c.mono fun t ht => hIab t ht
    exact h1.sub (continuousOn_const.mul h2)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hqc
  set κ := -(D₂ 0 t₀ - 4 * ν' t₀) with hκdef
  have hκ : 0 < κ := by have := hneg t₀ ht₀; linarith
  have hle : ∀ t ∈ Icc a b, D₂ 0 t - 4 * ν' t ≤ -κ := fun t ht => by
    have := hmax ht; simp only [hκdef, neg_neg]; exact this
  obtain ⟨δA, hδA, hAδ⟩ := hA (κ / 4) (by linarith)
  -- the start pairing
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have haI := hIab a ha
  set P : ℝ → ℝ := fun s => M.g (x (s, a) + s ^ 2 • N a) (S.timeField e he (x (s, a) + s ^ 2 • N a))
    (u (s, a) + s ^ 2 • N' a) with hPdef
  have hPc : ContinuousAt P 0 := by
    have hl : ContinuousAt (fun s : ℝ => ((s, a) : ℝ × ℝ)) 0 :=
      (Continuous.prodMk continuous_id continuous_const).continuousAt
    have hxs : ContinuousAt (fun s : ℝ => x (s, a) + s ^ 2 • N a) 0 :=
      (ContinuousAt.comp (g := x) (f := fun s : ℝ => ((s, a) : ℝ × ℝ)) (x := 0) (hxat a ha) hl).add
        (by fun_prop)
    have hus : ContinuousAt (fun s : ℝ => u (s, a) + s ^ 2 • N' a) 0 :=
      (ContinuousAt.comp (g := u) (f := fun s : ℝ => ((s, a) : ℝ × ℝ)) (x := 0) (huat a ha) hl).add
        (by fun_prop)
    have hx00 : x (0, a) + (0 : ℝ) ^ 2 • N a = x (0, a) := by simp
    have hgc : ContinuousAt M.g (x (0, a) + (0 : ℝ) ^ 2 • N a) := by
      rw [hx00]; exact (M.contDiffAt_g (hx0U a ha)).continuousAt
    have hTc : ContinuousAt (S.timeField e he) (x (0, a) + (0 : ℝ) ^ 2 • N a) := by
      rw [hx00]
      exact (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hU ▸ hx0U a ha))
    have h1 := ContinuousAt.comp (g := M.g) (f := fun s : ℝ => x (s, a) + s ^ 2 • N a) (x := 0) hgc hxs
    have h2 := ContinuousAt.comp (g := S.timeField e he) (f := fun s : ℝ => x (s, a) + s ^ 2 • N a)
      (x := 0) hTc hxs
    exact (h1.clm_apply h2).clm_apply hus
  have hP0 : P 0 < 0 := by
    have hγa : γ a ∈ e.source := hγe a haI
    have hcd : CurveDiffAt (E := E) γ a := hγ.curveDiffAt S (hlrI haI)
    have hnull : (S.met (γ a)).g (chartAt E (γ a) (γ a)) (vel γ a) (vel γ a) ≤ 0 := by
      have h := hD0 a ha
      have hFγ : F 0 =ᶠ[𝓝 a] γ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds haI)
        fun r hr => hF0 r hr
      have : famDensity S F 0 a = S.gA γ (vel γ) (vel γ) a := gA_vel_congr S hFγ
      rw [this] at h; exact h.le
    have hv0 : vel (E := E) γ a ≠ 0 := by
      intro h0
      have h' := hfut
      unfold LorentzSpacetimeC2.IsFutureVecC2 at h'
      rw [h0] at h'
      simp at h'
    have h := (S.isFutureVecC2_iff_chart hnull hv0 he hγa).1 hfut
    have htr : trD (chartAt E (γ a)) e (γ a) (vel γ a) = u (0, a) := by
      rw [hu0 a haI]
      show _ = deriv (fun r => e (γ r)) a
      rw [deriv_chart hcd he hγa]; rfl
    rw [htr] at h
    show M.g (x (0, a) + (0 : ℝ) ^ 2 • N a) (S.timeField e he (x (0, a) + (0 : ℝ) ^ 2 • N a))
      (u (0, a) + (0 : ℝ) ^ 2 • N' a) < 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
    rw [hx0 a haI]
    exact h
  obtain ⟨δP, hδP, hPδ⟩ := Metric.eventually_nhds_iff.1 (hPc.eventually (gt_mem_nhds hP0))
  refine ⟨min (min δA δP) (min δW (η / 2)), lt_min (lt_min hδA hδP) (lt_min hδW (by linarith)),
    fun s hs0 hs => ?_⟩
  have hsA : |s| < δA := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
  have hsP : dist s 0 < δP := by
    rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
  have hsW : s ∈ Icc (-δW) δW := abs_le.1 (hs.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs2 : 0 < s ^ 2 := by positivity
  set c := chartCorr e F ν L s with hcdef
  have hneg' : ∀ t ∈ Icc a b, famDensity S (chartCorr e F ν L) s t < 0 := fun t ht => by
    have h := hAδ s hsA t ht
    have h2 := hle t ht
    have hb := (abs_le.1 h).2
    nlinarith
  -- `C¹` of the corrected slice on `[a,b]`
  have hc1 : ∀ t ∈ Icc a b, C1CurveAt (E := E) c t := by
    intro t ht
    obtain ⟨-, hc, hsrc, -, hev⟩ := hcorr_chart s t (hWbox s hsW t ht)
    have hW' : {r | (s, r) ∈ W} ∈ 𝓝 t := hev
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW'
    have hsub : ∀ r ∈ Ioo (t - ρ) (t + ρ), (s, r) ∈ W := fun r hr => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have hd : ∀ r ∈ Ioo (t - ρ) (t + ρ), HasDerivAt (fun r => e (c r)) (u (s, r) + s ^ 2 • N' r) r :=
      fun r hr => (hcorr_chart s r (hsub r hr)).1
    have hcont : ContinuousOn (fun r => u (s, r) + s ^ 2 • N' r) (Ioo (t - ρ) (t + ρ)) := by
      have h1 : ContinuousOn (fun r => u (s, r)) (Ioo (t - ρ) (t + ρ)) :=
        huc.comp (continuousOn_const.prodMk continuousOn_id) fun r hr => (hsub r hr).1
      have h2 : ContinuousOn N' (Ioo (t - ρ) (t + ρ)) := hN'c.mono fun r hr => (hsub r hr).1.2
      exact h1.add (continuousOn_const.smul h2)
    exact c1CurveAt_of_chart he hc hsrc
      (c1_of_hasDerivAt_Ioo ⟨by linarith, by linarith⟩ hd hcont)
  -- future at the start
  have hfa : S.IsFutureVecC2 (c a) (vel c a) := by
    obtain ⟨hd, hc, hsrc, heq, -⟩ := hcorr_chart s a (hWbox s hsW a ha)
    have hcd : CurveDiffAt (E := E) c a := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
    have hneg0 := hneg' a ha
    have hv : (S.met (c a)).g (chartAt E (c a) (c a)) (vel c a) (vel c a) ≤ 0 := hneg0.le
    have hv0 : vel (E := E) c a ≠ 0 := by
      intro h0
      have : (S.met (c a)).g (chartAt E (c a) (c a)) (vel c a) (vel c a) = 0 := by rw [h0]; simp
      have h' : famDensity S (chartCorr e F ν L) s a = 0 := this
      linarith
    rw [S.isFutureVecC2_iff_chart hv hv0 he hsrc]
    have htr : trD (chartAt E (c a)) e (c a) (vel c a) = u (s, a) + s ^ 2 • N' a := by
      rw [← hd.deriv, deriv_chart hcd he hsrc]; rfl
    rw [htr, heq]
    exact hPδ hsP
  -- propagation (SG-37 G18 on the shifted slice)
  have hshift : S.IsFutureTimelikeC1On (fun r => c (a + r)) 0 (b - a) := by
    refine SG37Spec.chordTimelikeOfDensity S (fun r => c (a + r)) (b - a) (by linarith)
      (fun r hr => c1_shift (hc1 (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)) ?_ ?_
    · intro r hr
      have h := hneg' (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      show (S.met (c (a + r))).g (chartAt E (c (a + r)) (c (a + r))) (vel (fun r => c (a + r)) r)
        (vel (fun r => c (a + r)) r) < 0
      rw [vel_shift]; exact h
    · show S.IsFutureVecC2 (c (a + 0)) (vel (fun r => c (a + r)) 0)
      rw [vel_shift, add_zero]; exact hfa
  exact ⟨hab, ftl_shift S hshift⟩

end SG40Spec

end SingularityLab.Geometry
