import SingularityLab.Geometry.BrinkmannWaveMetric
import SingularityLab.Geometry.PlaneWaveCurvature

/-! Actual metric derivatives and the constructed Levi-Civita connection.
There is no assumption specifying a connection or a curvature tensor. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open ContinuousLinearMap Set
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

noncomputable def anisotropicMetric (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) : LorentzMetric E4 :=
  metric (height K) (height_contDiff hK)
noncomputable def Hu (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  deriv (fun u => K u 0 0) (z 0) * z 2 ^ 2 +
    (deriv (fun u => K u 0 1) (z 0) + deriv (fun u => K u 1 0) (z 0)) * z 2 * z 3 +
    deriv (fun u => K u 1 1) (z 0) * z 3 ^ 2
noncomputable def Hx (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  2 * K (z 0) 0 0 * z 2 + (K (z 0) 0 1 + K (z 0) 1 0) * z 3
noncomputable def Hy (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  (K (z 0) 0 1 + K (z 0) 1 0) * z 2 + 2 * K (z 0) 1 1 * z 3
noncomputable def dH (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z w : E4) : ℝ :=
  Hu K z * w 0 + Hx K z * w 2 + Hy K z * w 3

theorem height_hasDerivAt_line
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z w : E4) :
    HasDerivAt (fun s : ℝ => height K (z + s • w)) (dH K z w) 0 := by
  have hd (i j : Fin 2) := PlaneWave.hasDerivAt_comp_affine
    ((hK i j).differentiable (by simp)) (z 0) (w 0)
  have hx := PlaneWave.hasDerivAt_affine (z 2) (w 2)
  have hy := PlaneWave.hasDerivAt_affine (z 3) (w 3)
  have h := ((hd 0 0).mul (hx.pow 2)).add
    ((((hd 0 1).add (hd 1 0)).mul hx).mul hy) |>.add ((hd 1 1).mul (hy.pow 2))
  unfold height
  simp only [PlaneWave.line_apply]
  convert h using 1 <;> first | rfl | (simp [dH, Hu, Hx, Hy] <;> ring)

theorem fderiv_g_apply
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z w V W : E4) :
    fderiv ℝ (g (height K)) z w V W = -(dH K z w * (V 0 * W 0)) := by
  have hd : fderiv ℝ (g (height K)) z w = -(dH K z w • PlaneWave.cf 0 0) := by
    refine PlaneWave.fderiv_eq_of_line
      ((contDiff_g (height_contDiff hK)).differentiable (by simp) z) ?_
    exact ((height_hasDerivAt_line hK z w).smul_const (PlaneWave.cf 0 0)).const_sub PlaneWave.g0
  rw [hd]
  rfl

noncomputable def Gam (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z a b : E4) : E4 :=
  ![0, (Hu K z * a 0 * b 0 + Hx K z * (a 0 * b 2 + a 2 * b 0) +
      Hy K z * (a 0 * b 3 + a 3 * b 0)) / 2,
    Hx K z * a 0 * b 0 / 2, Hy K z * a 0 * b 0 / 2]

theorem g_Γ_eq (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b w : E4) :
    g (height K) z ((anisotropicMetric K hK).Γ z a b) w =
      (1 / 2) * (-(dH K z a * (b 0 * w 0)) - dH K z b * (a 0 * w 0) +
        dH K z w * (a 0 * b 0)) := by
  have h := (anisotropicMetric K hK).g_Γ (mem_univ z) a b w
  change g (height K) z ((anisotropicMetric K hK).Γ z a b) w = _ at h
  change g (height K) z ((anisotropicMetric K hK).Γ z a b) w = _
  change g (height K) z ((anisotropicMetric K hK).Γ z a b) w =
    (1 / 2) * (fderiv ℝ (g (height K)) z a b w +
      fderiv ℝ (g (height K)) z b a w - fderiv ℝ (g (height K)) z w a b) at h
  rw [fderiv_g_apply hK, fderiv_g_apply hK, fderiv_g_apply hK] at h
  rw [h]
  ring

theorem Γ_apply_zero (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b : E4) :
    (anisotropicMetric K hK).Γ z a b 0 = 0 := by
  have h := g_Γ_eq hK z a b (ev 1)
  simp [g_apply, dH, ev] at h
  linarith

theorem Γ_eq (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b : E4) :
    (anisotropicMetric K hK).Γ z a b = Gam K z a b := by
  have h0 := Γ_apply_zero hK z a b
  have h1 := g_Γ_eq hK z a b (ev 0)
  have h2 := g_Γ_eq hK z a b (ev 2)
  have h3 := g_Γ_eq hK z a b (ev 3)
  simp [g_apply, dH, ev, h0] at h1 h2 h3
  ext i
  fin_cases i
  · simpa [Gam] using h0
  · change (anisotropicMetric K hK).Γ z a b 1 =
      (Hu K z * a 0 * b 0 + Hx K z * (a 0 * b 2 + a 2 * b 0) +
        Hy K z * (a 0 * b 3 + a 3 * b 0)) / 2
    linear_combination -h1
  · change (anisotropicMetric K hK).Γ z a b 2 = Hx K z * a 0 * b 0 / 2
    linear_combination h2
  · change (anisotropicMetric K hK).Γ z a b 3 = Hy K z * a 0 * b 0 / 2
    linear_combination h3

theorem Γ_ev_one (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a : E4) :
    (anisotropicMetric K hK).Γ z a (ev 1) = 0 := by
  rw [Γ_eq hK]
  ext i
  fin_cases i <;> simp [Gam, ev]

theorem Γ_axis (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    {z : E4} (h2 : z 2 = 0) (h3 : z 3 = 0) : (anisotropicMetric K hK).Γ z = 0 := by
  ext a b i
  rw [Γ_eq hK]
  fin_cases i <;> simp [Gam, Hu, Hx, Hy, h2, h3]

end SingularityLab.Geometry.BrinkmannWave
