import SingularityLab.Geometry.PlaneWaveMetric
import SingularityLab.MatrixODE.RotatingFinitePulse

/-!
An ACTUAL smooth Lorentz metric, with no curvature, Jacobi or endpoint
fields. The Brinkmann height is arbitrary in the first construction.
The anisotropic specialization is the actual quadratic x^T K(u) x.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.BrinkmannWave
open ContinuousLinearMap Set
open Minkowski (E4 ev)

noncomputable def g (H : E4 → ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  PlaneWave.g0 - H z • PlaneWave.cf 0 0
noncomputable def tau (H : E4 → ℝ) (z : E4) : E4 :=
  ev 0 + ((1 - H z) / 2) • ev 1

theorem g_apply (H : E4 → ℝ) (z V W : E4) :
    g H z V W = -H z * V 0 * W 0 - V 0 * W 1 - V 1 * W 0 + V 2 * W 2 + V 3 * W 3 := by
  simp only [g, PlaneWave.g0, sub_apply, add_apply, neg_apply, smul_apply,
    PlaneWave.cf_apply, smul_eq_mul]
  ring

/-- Pointwise comparison is only algebraic; no derivatives of this surrogate
profile are used to claim a curvature formula. -/
theorem g_eq_reference (H : E4 → ℝ) (z : E4) :
    g H z = PlaneWave.g (fun _ => 2 * H z) ![0, 0, 1, 0] := by
  simp [g, PlaneWave.g, PlaneWave.H]

theorem isLorentzian_g (H : E4 → ℝ) (z : E4) : IsLorentzian (g H z) := by
  rw [g_eq_reference]
  exact PlaneWave.isLorentzian_g _ _

theorem g_tau_tau (H : E4 → ℝ) (z : E4) : g H z (tau H z) (tau H z) = -1 := by
  rw [g_apply]
  simp [tau, ev]
  ring

theorem contDiff_g {H : E4 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (g H) :=
  contDiff_const.sub (hH.smul contDiff_const)
theorem contDiff_tau {H : E4 → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (tau H) :=
  contDiff_const.add (((contDiff_const.sub hH).div_const 2).smul contDiff_const)

noncomputable def metric (H : E4 → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) : LorentzMetric E4 where
  U := univ
  isOpen_U := isOpen_univ
  g := g H
  smooth := (contDiff_g hH).contDiffOn
  lorentz := fun z _ => isLorentzian_g H z
noncomputable def spacetime (H : E4 → ℝ) (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    LorentzSpacetime E4 E4 :=
  (metric H hH).globalSpacetime rfl (tau H) (contDiff_tau hH).continuous fun z => by
    change g H z (tau H z) (tau H z) < 0
    rw [g_tau_tau]
    norm_num

/-- The two transverse coordinates, in the fixed global chart (u,v,x,y). -/
def transverse (z : E4) : Fin 2 → ℝ := ![z 2, z 3]
noncomputable def height (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) : ℝ :=
  K (z 0) 0 0 * z 2 ^ 2 + (K (z 0) 0 1 + K (z 0) 1 0) * z 2 * z 3 +
    K (z 0) 1 1 * z 3 ^ 2

theorem height_eq_quad (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    height K z = dotProduct (transverse z) (Matrix.mulVec (K (z 0)) (transverse z)) := by
  simp [height, transverse, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem height_contDiff {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (height K) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 0) := contDiff_apply ℝ ℝ 0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 2) := contDiff_apply ℝ ℝ 2
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => z 3) := contDiff_apply ℝ ℝ 3
  unfold height
  exact (((hK 0 0).comp h0).mul (h2.pow 2)).add
    (((((hK 0 1).comp h0).add ((hK 1 0).comp h0)).mul h2).mul h3) |>.add
      (((hK 1 1).comp h0).mul (h3.pow 2))

noncomputable def anisotropicSpacetime (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hK : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun u => K u i j)) : LorentzSpacetime E4 E4 :=
  spacetime (height K) (height_contDiff hK)

/-- A concrete actual metric for the proved finite pulse. Its actual
connection/curvature and affine curves must still be computed separately. -/
noncomputable def rotatingPulseSpacetime : LorentzSpacetime E4 E4 :=
  anisotropicSpacetime (MatrixODE.rotatingPulseK (200 * Real.pi))
    (MatrixODE.rotatingPulseK_contDiff (200 * Real.pi))

end SingularityLab.Geometry.BrinkmannWave
