import SingularityLab.Geometry.BrinkmannWaveConnection

/-! Actual screen curvature and Ricci, computed from the constructed metric.
Only the transverse connection components require differentiation. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open ContinuousLinearMap Set
open Minkowski (E4 ev)
variable {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}

noncomputable def dHx (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z a : E4) : ℝ :=
  2 * deriv (fun u => K u 0 0) (z 0) * a 0 * z 2 + 2 * K (z 0) 0 0 * a 2 +
    (deriv (fun u => K u 0 1) (z 0) + deriv (fun u => K u 1 0) (z 0)) * a 0 * z 3 +
    (K (z 0) 0 1 + K (z 0) 1 0) * a 3
noncomputable def dHy (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z a : E4) : ℝ :=
  (deriv (fun u => K u 0 1) (z 0) + deriv (fun u => K u 1 0) (z 0)) * a 0 * z 2 +
    (K (z 0) 0 1 + K (z 0) 1 0) * a 2 +
    2 * deriv (fun u => K u 1 1) (z 0) * a 0 * z 3 + 2 * K (z 0) 1 1 * a 3

theorem Hx_hasDerivAt_line
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a : E4) :
    HasDerivAt (fun s : ℝ => Hx K (z + s • a)) (dHx K z a) 0 := by
  have hd (i j : Fin 2) := PlaneWave.hasDerivAt_comp_affine
    ((hK i j).differentiable (by simp)) (z 0) (a 0)
  have hx := PlaneWave.hasDerivAt_affine (z 2) (a 2)
  have hy := PlaneWave.hasDerivAt_affine (z 3) (a 3)
  have h := (((hd 0 0).const_mul 2).mul hx).add (((hd 0 1).add (hd 1 0)).mul hy)
  unfold Hx
  simp only [PlaneWave.line_apply]
  convert h using 1 <;> first | rfl | (simp [dHx] <;> ring)
theorem Hy_hasDerivAt_line
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a : E4) :
    HasDerivAt (fun s : ℝ => Hy K (z + s • a)) (dHy K z a) 0 := by
  have hd (i j : Fin 2) := PlaneWave.hasDerivAt_comp_affine
    ((hK i j).differentiable (by simp)) (z 0) (a 0)
  have hx := PlaneWave.hasDerivAt_affine (z 2) (a 2)
  have hy := PlaneWave.hasDerivAt_affine (z 3) (a 3)
  have h := (((hd 0 1).add (hd 1 0)).mul hx).add (((hd 1 1).const_mul 2).mul hy)
  unfold Hy
  simp only [PlaneWave.line_apply]
  convert h using 1 <;> first | rfl | (simp [dHy] <;> ring)

/-- A coordinate derivative of the ACTUAL constructed connection, from a
computed line derivative, using differentiability of that connection. -/
theorem fderiv_Γ_coord_of_line
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (z a b c : E4) (i : Fin 4) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => (anisotropicMetric K hK).Γ (z + s • a) b c i) D 0) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a b c i = D := by
  have hΓ := (anisotropicMetric K hK).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ b c a]
  have hd : DifferentiableAt ℝ (fun y => (anisotropicMetric K hK).Γ y b c) z :=
    (hΓ.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  exact ((hasDerivAt_pi.mp (hasDerivAt_line hd a)) i).unique hD

theorem fderiv_Γ_zero_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a b c 0 = 0 := by
  apply fderiv_Γ_coord_of_line hK
  simpa only [Γ_apply_zero hK] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
theorem fderiv_Γ_two_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a b c 2 = dHx K z a * b 0 * c 0 / 2 := by
  apply fderiv_Γ_coord_of_line hK
  convert (((Hx_hasDerivAt_line hK z a).mul_const (b 0)).mul_const (c 0)).div_const 2 using 1 <;>
    first | rfl | (funext s; rw [Γ_eq hK]; rfl)
theorem fderiv_Γ_three_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a b c 3 = dHy K z a * b 0 * c 0 / 2 := by
  apply fderiv_Γ_coord_of_line hK
  convert (((Hy_hasDerivAt_line hK z a).mul_const (b 0)).mul_const (c 0)).div_const 2 using 1 <;>
    first | rfl | (funext s; rw [Γ_eq hK]; rfl)

theorem Γ_ev_one_left
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z c : E4) :
    (anisotropicMetric K hK).Γ z (ev 1) c = 0 := by
  rw [(anisotropicMetric K hK).Γ_symm (mem_univ z), Γ_ev_one hK]

theorem fderiv_Γ_slot_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a c : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a (ev 1) c = 0 := by
  have hΓ := (anisotropicMetric K hK).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ (ev 1) c a]
  have he : (fun y => (anisotropicMetric K hK).Γ y (ev 1) c) = fun _ => (0 : E4) :=
    funext fun y => Γ_ev_one_left hK y c
  rw [he]
  simp

theorem fderiv_Γ_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z b c : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z (ev 1) b c = 0 := by
  have hΓ := (anisotropicMetric K hK).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ b c (ev 1)]
  have hd : DifferentiableAt ℝ (fun y => (anisotropicMetric K hK).Γ y b c) z :=
    (hΓ.clm_apply (differentiableAt_const b)).clm_apply (differentiableAt_const c)
  apply PlaneWave.fderiv_eq_of_line hd
  have he : (fun s : ℝ => (anisotropicMetric K hK).Γ (z + s • ev 1) b c) =
      fun _ => Gam K z b c := by
    funext s
    rw [Γ_eq hK]
    ext i
    fin_cases i <;> simp [Gam, Hu, Hx, Hy, PlaneWave.line_apply, ev]
  rw [he]
  exact hasDerivAt_const _ _

theorem riem_zero_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    (anisotropicMetric K hK).riem z a b c 0 = 0 := by
  simp [LorentzMetric.riem, fderiv_Γ_zero_coord hK, Γ_apply_zero hK]
theorem riem_ev_one_left
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z b c : E4) :
    (anisotropicMetric K hK).riem z (ev 1) b c = 0 := by
  simp [LorentzMetric.riem, fderiv_Γ_ev_one hK, fderiv_Γ_slot_ev_one hK,
    Γ_ev_one_left hK]

theorem riem_two_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    (anisotropicMetric K hK).riem z a b c 2 =
      (dHx K z a * b 0 * c 0 - dHx K z b * a 0 * c 0) / 2 := by
  simp only [LorentzMetric.riem, Pi.sub_apply, Pi.add_apply,
    fderiv_Γ_two_coord hK, Γ_eq hK, Gam]
  simp
  ring
theorem riem_three_coord
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b c : E4) :
    (anisotropicMetric K hK).riem z a b c 3 =
      (dHy K z a * b 0 * c 0 - dHy K z b * a 0 * c 0) / 2 := by
  simp only [LorentzMetric.riem, Pi.sub_apply, Pi.add_apply,
    fderiv_Γ_three_coord hK, Γ_eq hK, Gam]
  simp
  ring

/-- Full Ricci contraction, from the actual trace of the constructed Riemann. -/
theorem ricci_eq
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z V W : E4) :
    (anisotropicMetric K hK).ricci z V W = (K (z 0)).trace * V 0 * W 0 := by
  rw [LorentzMetric.ricci, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 4))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, Fin.sum_univ_four, LorentzMetric.riemOp_apply]
  simp only [Fin.sum_univ_two]
  change (anisotropicMetric K hK).riem z (ev 0) V W 0 +
    (anisotropicMetric K hK).riem z (ev 1) V W 1 +
    (anisotropicMetric K hK).riem z (ev 2) V W 2 +
    (anisotropicMetric K hK).riem z (ev 3) V W 3 =
      (K (z 0) 0 0 + K (z 0) 1 1) * V 0 * W 0
  rw [riem_zero_coord hK, riem_ev_one_left hK, riem_two_coord hK, riem_three_coord hK]
  simp [dHx, dHy, ev]
  ring

theorem fderiv_Γ_last_ev_one
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b : E4) :
    fderiv ℝ (anisotropicMetric K hK).Γ z a b (ev 1) = 0 := by
  have hΓ := (anisotropicMetric K hK).differentiableAt_Γ (mem_univ z)
  rw [← fderiv_apply₂ hΓ b (ev 1) a]
  have he : (fun y => (anisotropicMetric K hK).Γ y b (ev 1)) = fun _ => (0 : E4) :=
    funext fun y => Γ_ev_one hK y b
  rw [he]
  simp

/-- The ACTUAL curvature annihilates the parallel null v-direction. -/
theorem riem_ev_one_right
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z a b : E4) :
    (anisotropicMetric K hK).riem z a b (ev 1) = 0 := by
  simp [LorentzMetric.riem, fderiv_Γ_last_ev_one hK, Γ_ev_one hK]

def screenVector (i : Fin 2) : E4 := ev ⟨i.val + 2, by omega⟩
noncomputable def screenCurvature (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z : E4) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => g (height K) z (screenVector i)
      ((anisotropicMetric K hK).riem z (screenVector j) (ev 0) (ev 0))

/-- For arbitrary real K the actual transverse curvature is Sym K.
At x=y=0 the u-direction is null and these are its orthonormal screens. -/
theorem screenCurvature_eq_symm
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) (z : E4) :
    screenCurvature K hK z = fun i j => (K (z 0) i j + K (z 0) j i) / 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [screenCurvature, screenVector, g_apply, riem_two_coord hK, riem_three_coord hK,
      dHx, dHy, ev] <;> ring

theorem screenCurvature_eq_of_symm
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j))
    (hS : ∀ t, (K t).transpose = K t) (z : E4) : screenCurvature K hK z = K (z 0) := by
  rw [screenCurvature_eq_symm hK]
  ext i j
  have he := congrFun (congrFun (hS (z 0)) i) j
  change K (z 0) j i = K (z 0) i j at he
  change (K (z 0) i j + K (z 0) j i) / 2 = K (z 0) i j
  rw [he]
  ring

end SingularityLab.Geometry.BrinkmannWave
