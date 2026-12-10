import SingularityLab.Geometry.RadialWarpControlProfile

/-! Concrete smooth matrix controls. These functions are computed from a warp
and the prescribed pulse; none of their fields asserts a geometric conclusion. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlProfile
open MatrixODE Matrix

noncomputable def aRatio (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv (deriv a) t / a t
noncomputable def bRatio (a : ℝ → ℝ) (t : ℝ) : ℝ := (1 + deriv a t ^ 2) / a t ^ 2
noncomputable def cTrace (a : ℝ → ℝ) (t : ℝ) : ℝ := bRatio a t - aRatio a t
noncomputable def etaTrace (a : ℝ → ℝ) (t : ℝ) : ℝ := -2 * aRatio a t - bRatio a t
noncomputable def spatialTrace (a : ℝ → ℝ) (t : ℝ) : ℝ := aRatio a t + 2 * bRatio a t
noncomputable def youngD (a : ℝ → ℝ) (t : ℝ) : ℝ := etaTrace a t + spatialTrace a t ^ 2 + 1

noncomputable def qStar (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  a t ^ 2 • targetK (nullAffineClock a ha hlower t) -
    (cTrace a t / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
noncomputable def lStar (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(cTrace a t ^ 2 + cTrace a t + 2 + 2 * youngD a t ^ 2 / controlP a ha hlower t) / 2) •
    (1 : Matrix (Fin 2) (Fin 2) ℝ)

noncomputable def blend (t : ℝ) : ℝ := tidalBoundedStep ((256 * t ^ 2 - 4) / 5)
noncomputable def qControl (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  blend t • qStar a ha hlower t
noncomputable def lControl (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  blend t • lStar a ha hlower t

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

include hlower in
private theorem a_ne_zero (t : ℝ) : a t ≠ 0 :=
  (lt_of_lt_of_le zero_lt_one (hlower t)).ne'

include ha hlower in
theorem aRatio_contDiff : ContDiff ℝ (⊤ : ℕ∞) (aRatio a) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp ha).2).2.div ha
    (a_ne_zero hlower)
include ha hlower in
theorem bRatio_contDiff : ContDiff ℝ (⊤ : ℕ∞) (bRatio a) :=
  (contDiff_const.add ((contDiff_infty_iff_deriv.mp ha).2.pow 2)).div (ha.pow 2)
    (fun t => pow_ne_zero 2 (a_ne_zero hlower t))
include ha hlower in
theorem cTrace_contDiff : ContDiff ℝ (⊤ : ℕ∞) (cTrace a) :=
  (bRatio_contDiff ha hlower).sub (aRatio_contDiff ha hlower)
include ha hlower in
theorem etaTrace_contDiff : ContDiff ℝ (⊤ : ℕ∞) (etaTrace a) :=
  (contDiff_const.mul (aRatio_contDiff ha hlower)).sub (bRatio_contDiff ha hlower)
include ha hlower in
theorem spatialTrace_contDiff : ContDiff ℝ (⊤ : ℕ∞) (spatialTrace a) :=
  (aRatio_contDiff ha hlower).add (contDiff_const.mul (bRatio_contDiff ha hlower))
include ha hlower in
theorem youngD_contDiff : ContDiff ℝ (⊤ : ℕ∞) (youngD a) :=
  ((etaTrace_contDiff ha hlower).add ((spatialTrace_contDiff ha hlower).pow 2)).add contDiff_const

theorem controlP_contDiff : ContDiff ℝ (⊤ : ℕ∞) (controlP a ha hlower) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (fun t => (targetK (nullAffineClock a ha hlower t)).trace) := by
    convert (targetK_forwardClock_contDiff ha hlower 0 0).add
      (targetK_forwardClock_contDiff ha hlower 1 1) using 1
    funext t
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  exact (ha.pow 2).neg.mul ht

theorem qStar_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => qStar a ha hlower t i j) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t => a t ^ 2 * targetK (nullAffineClock a ha hlower t) i j -
    (cTrace a t / 2) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  exact ((ha.pow 2).mul (targetK_forwardClock_contDiff ha hlower i j)).sub
    (((cTrace_contDiff ha hlower).div_const 2).mul contDiff_const)

theorem lStar_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => lStar a ha hlower t i j) := by
  have hc := cTrace_contDiff ha hlower
  have hd := youngD_contDiff ha hlower
  have hp := controlP_contDiff ha hlower
  have hdiv : ContDiff ℝ (⊤ : ℕ∞)
      (fun t => 2 * youngD a t ^ 2 / controlP a ha hlower t) :=
    (contDiff_const.mul (hd.pow 2)).div hp
    (fun t => (controlP_pos ha hlower t).ne')
  exact (((((hc.pow 2).add hc).add contDiff_const).add hdiv).neg.div_const 2).mul contDiff_const

theorem qStar_trace (t : ℝ) :
    (qStar a ha hlower t).trace = -controlP a ha hlower t - cTrace a t := by
  simp [qStar, controlP, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

theorem lStar_trace (t : ℝ) :
    (lStar a ha hlower t).trace =
      -(cTrace a t ^ 2 + cTrace a t + 2 + 2 * youngD a t ^ 2 / controlP a ha hlower t) := by
  simp [lStar, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

theorem qStar_symm (t : ℝ) : (qStar a ha hlower t).transpose = qStar a ha hlower t := by
  simp only [qStar, Matrix.transpose_sub, Matrix.transpose_smul, targetK_symm, Matrix.transpose_one]
theorem lStar_symm (t : ℝ) : (lStar a ha hlower t).transpose = lStar a ha hlower t := by
  simp only [lStar, Matrix.transpose_smul, Matrix.transpose_one]

theorem blend_contDiff : ContDiff ℝ (⊤ : ℕ∞) blend :=
  tidalBoundedStep_contDiff.comp (by fun_prop)
theorem blend_bounds (t : ℝ) : 0 ≤ blend t ∧ blend t ≤ 1 := tidalBoundedStep_bounds _
theorem blend_zero {t : ℝ} (ht : t ^ 2 ≤ 1 / 64) : blend t = 0 := by
  apply tidalBoundedStep_zero_of_nonpos
  linarith
theorem blend_one {t : ℝ} (ht : 9 / 256 ≤ t ^ 2) : blend t = 1 := by
  apply tidalBoundedStep_one_of_one_le
  linarith

theorem qControl_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => qControl a ha hlower t i j) :=
  blend_contDiff.mul (qStar_contDiff ha hlower i j)
theorem lControl_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => lControl a ha hlower t i j) :=
  blend_contDiff.mul (lStar_contDiff ha hlower i j)

end SingularityLab.Geometry.RadialWarp.ControlProfile
