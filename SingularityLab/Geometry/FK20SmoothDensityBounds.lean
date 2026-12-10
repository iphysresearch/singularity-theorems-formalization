-- Promoted FK analytic candidate; kernel acceptance is recorded separately.
import SingularityLab.Geometry.FK20SmoothDensityConstruction
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Group.Bounded

/-!
Production proof layer. Actual compact blow-up proof of all needed uniform bounds.
Every smooth family here is an explicit polynomial times the existing
smooth step. No regularity of a geodesic flow is asserted or used.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.FK20Beta.Smooth
open Set Filter Topology MeasureTheory MatrixODE

noncomputable def partialJet (H : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => H
  | k + 1 => fun p => fderiv ℝ (partialJet H k) p (0, 1)

theorem partialJet_contDiff {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (partialJet H k) := by
  induction k with
  | zero => exact hH
  | succ k ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialJet_slice {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) H) (k : ℕ) (e s : ℝ) :
    partialJet H k (e, s) = iteratedDeriv k (fun t => H (e, t)) s := by
  induction k generalizing s with
  | zero => simp only [partialJet, iteratedDeriv_zero]
  | succ k ih =>
    have hi : (fun t : ℝ => partialJet H k (e, t)) =
        iteratedDeriv k (fun t => H (e, t)) := funext fun t => ih t
    have hd := (((partialJet_contDiff hH k).differentiable (by simp)) (e, s)).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_const s e).prodMk (hasDerivAt_id s))
    rw [iteratedDeriv_succ, ← hi]
    exact hd.deriv.symm

noncomputable def leftModel (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (m - 1) * (1 - p.1 * p.2) ^ (m - 1) * tidalBoundedStep p.2

theorem leftModel_contDiff (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (leftModel m) := by
  unfold leftModel
  exact (((contDiff_snd.pow _).mul
    ((contDiff_const.sub (contDiff_fst.mul contDiff_snd)).pow _))).mul
    (tidalBoundedStep_contDiff.comp contDiff_snd)

theorem leftModel_jet_bound (m k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ e ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (0 : ℝ) 1,
        |partialJet (leftModel m) k (e, s)| ≤ B := by
  have hK : IsCompact (Icc (0 : ℝ) (1 / 8) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (partialJet_contDiff (leftModel_contDiff m) k).continuous.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun e he s hs => ?_⟩
  have hbound : |partialJet (leftModel m) k (e,s)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (e,s) ⟨he,hs⟩
  exact hbound.trans (le_max_left _ _)

private theorem density_left_germ (m n : ℕ) {t : ℝ}
    (ht : t < 1 - epsilon n) :
    density m n =ᶠ[𝓝 t]
      fun x => weight m x * tidalBoundedStep (x / epsilon n) := by
  filter_upwards [gt_mem_nhds ht] with x hx
  have hR : 1 ≤ (1 - x) / epsilon n :=
    (le_div_iff₀ (epsilon_pos n)).2 (by linarith)
  simp [density, tidalBoundedStep_one_of_one_le hR]

private theorem left_rescale_function (m n : ℕ) :
    (fun x => weight m x * tidalBoundedStep (x / epsilon n)) =
      fun x => epsilon n ^ (m - 1) * leftModel m (epsilon n, x / epsilon n) := by
  funext x
  have hx : epsilon n * (x / epsilon n) = x := by
    field_simp [(epsilon_pos n).ne']
  have hp := congrArg (fun r : ℝ => r ^ (m - 1)) hx
  simp only [mul_pow] at hp
  unfold weight leftModel
  rw [hx]
  calc
    x ^ (m - 1) * (1 - x) ^ (m - 1) * tidalBoundedStep (x / epsilon n) =
      (epsilon n ^ (m - 1) * (x / epsilon n) ^ (m - 1)) *
        (1 - x) ^ (m - 1) * tidalBoundedStep (x / epsilon n) := by rw [hp]
    _ = _ := by ring

theorem density_left_jet_rescale (m n k : ℕ) (hk : k ≤ m - 1)
    {t : ℝ} (ht : t ≤ epsilon n) :
    iteratedDeriv k (density m n) t =
      epsilon n ^ ((m - 1) - k) *
        partialJet (leftModel m) k (epsilon n, t / epsilon n) := by
  have ht' : t < 1 - epsilon n := by linarith [epsilon_le n]
  rw [(density_left_germ m n ht').iteratedDeriv_eq k, left_rescale_function m n,
    iteratedDeriv_const_mul_field]
  let h : ℝ → ℝ := fun s => leftModel m (epsilon n, s)
  have hh : ContDiff ℝ k h :=
    ((leftModel_contDiff m).comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.2 le_top)
  have hs := affine_iteratedDeriv hh (epsilon n)⁻¹ 0
  have hs' :
      iteratedDeriv k (fun x => h (x / epsilon n)) t =
        ((epsilon n)⁻¹) ^ k * iteratedDeriv k h (t / epsilon n) := by
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using
      congrArg (fun f : ℝ → ℝ => f t) hs
  rw [hs']
  rw [← partialJet_slice (leftModel_contDiff m) k (epsilon n) (t / epsilon n)]
  rw [pow_sub₀ (epsilon n) (epsilon_pos n).ne' hk, inv_pow]
  ring

theorem density_symmetry (m n : ℕ) :
    density m n = fun t => density m n (1 - t) := by
  funext t
  unfold density weight
  have h : 1 - (1 - t) = t := by ring
  rw [h]
  ring

theorem density_jet_abs_reflection (m n k : ℕ) (t : ℝ) :
    |iteratedDeriv k (density m n) t| =
      |iteratedDeriv k (density m n) (1 - t)| := by
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv k f t) (density_symmetry m n)
  rw [iteratedDeriv_comp_const_sub k (density m n) 1] at h
  rw [h]
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem density_middle_germ (m n : ℕ) {t : ℝ}
    (hL : epsilon n < t) (hR : t < 1 - epsilon n) :
    density m n =ᶠ[𝓝 t] weight m := by
  filter_upwards [lt_mem_nhds hL, gt_mem_nhds hR] with x hxL hxR
  have h1 : 1 ≤ x / epsilon n :=
    (le_div_iff₀ (epsilon_pos n)).2 (by simpa only [one_mul] using hxL.le)
  have h2 : 1 ≤ (1 - x) / epsilon n :=
    (le_div_iff₀ (epsilon_pos n)).2 (by linarith)
  simp [density, tidalBoundedStep_one_of_one_le h1, tidalBoundedStep_one_of_one_le h2]

/-- The core all-m estimate. Compactness of the EXPLICIT blown-up smooth
family supplies constants; no desired uniform-bound field is assumed. -/
theorem density_jet_uniform_bound (m k : ℕ) (hk : k ≤ m - 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv k (density m n) t| ≤ B := by
  obtain ⟨BL, hBL1, hBL⟩ := leftModel_jet_bound m k
  obtain ⟨CW, hCW⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    ((weight_contDiff m).continuous_iteratedDeriv k (WithTop.coe_le_coe.2 le_top)).continuousOn
  let B := max BL CW
  have leftBound : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (epsilon n),
      |iteratedDeriv k (density m n) t| ≤ BL := by
    intro n t ht
    rw [density_left_jet_rescale m n k hk ht.2, abs_mul,
      abs_of_nonneg (pow_nonneg (epsilon_pos n).le _)]
    have harg : t / epsilon n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 (epsilon_pos n).le,
        (div_le_one (epsilon_pos n)).2 ht.2⟩
    have hmodel := hBL (epsilon n) ⟨(epsilon_pos n).le, epsilon_le n⟩
      (t / epsilon n) harg
    have hpow : epsilon n ^ ((m - 1) - k) ≤ 1 :=
      pow_le_one₀ (epsilon_pos n).le (by linarith [epsilon_le n])
    calc
      _ ≤ 1 * |partialJet (leftModel m) k (epsilon n, t / epsilon n)| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = |partialJet (leftModel m) k (epsilon n, t / epsilon n)| := one_mul _
      _ ≤ BL := hmodel
  refine ⟨B, hBL1.trans (le_max_left _ _), fun n t ht => ?_⟩
  by_cases hL : t ≤ epsilon n
  · exact (leftBound n t ⟨ht.1, hL⟩).trans (le_max_left _ _)
  by_cases hR : 1 - t ≤ epsilon n
  · rw [density_jet_abs_reflection m n k t]
    exact (leftBound n (1 - t) ⟨by linarith [ht.2], hR⟩).trans (le_max_left _ _)
  · have hg := density_middle_germ m n (lt_of_not_ge hL)
      (by linarith [lt_of_not_ge hR])
    rw [hg.iteratedDeriv_eq k]
    have hbound : |iteratedDeriv k (weight m) t| ≤ CW := by
      simpa only [Real.norm_eq_abs] using hCW t ht
    exact hbound.trans (le_max_right _ _)

/-- On every strict interior point, all orders become exactly the actual
unperturbed weight jet, because both step factors are locally one. -/
theorem density_jet_eventually_eq (m k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (fun n : ℕ => iteratedDeriv k (density m n) t) =ᶠ[atTop]
      fun _ => iteratedDeriv k (weight m) t := by
  have hL : ∀ᶠ n : ℕ in atTop, epsilon n < t :=
    epsilon_tendsto_zero.eventually (gt_mem_nhds ht.1)
  have hR : ∀ᶠ n : ℕ in atTop, epsilon n < 1 - t :=
    epsilon_tendsto_zero.eventually (gt_mem_nhds (sub_pos.mpr ht.2))
  filter_upwards [hL, hR] with n hnL hnR
  exact (density_middle_germ m n hnL (by linarith)).iteratedDeriv_eq k

end SingularityLab.FK20Beta.Smooth
