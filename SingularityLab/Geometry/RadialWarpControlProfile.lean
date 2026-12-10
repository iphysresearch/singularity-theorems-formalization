import SingularityLab.Geometry.RadialWarpNullClocks
import SingularityLab.MatrixODE.RotatingFinitePulse

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set

/-- The actual forward clock density is smooth; no inverse is involved. -/
theorem nullClockDensity_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiff ℝ (⊤ : ℕ∞) (nullClockDensity a) := contDiff_const.mul ha

theorem nullAffineClock_hasDerivAt {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (t : ℝ) :
    HasDerivAt (nullAffineClock a ha hlower : ℝ → ℝ) (nullClockDensity a t) t :=
  BounceWindow.integralClock_hasDerivAt (nullClockDensity_continuous ha) t

theorem nullAffineClock_contDiff {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) :
    ContDiff ℝ (⊤ : ℕ∞) (nullAffineClock a ha hlower : ℝ → ℝ) := by
  apply contDiff_infty_iff_deriv.mpr
  have hd : deriv (nullAffineClock a ha hlower : ℝ → ℝ) = nullClockDensity a :=
    funext fun t => (nullAffineClock_hasDerivAt ha hlower t).deriv
  exact ⟨fun t => (nullAffineClock_hasDerivAt ha hlower t).differentiableAt,
    by rw [hd]; exact nullClockDensity_contDiff ha⟩

namespace ControlProfile
open MatrixODE Matrix

noncomputable def pulseLength : ℝ := 200 * Real.pi
noncomputable def r0 (s : ℝ) : ℝ := 1 / (100 * (1 + s ^ 2) ^ 2)
noncomputable def targetK (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotatingPulseK pulseLength (s - 10) - r0 s • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem r0_denominator_pos (s : ℝ) : 0 < (100 : ℝ) * (1 + s ^ 2) ^ 2 := by
  have hb : 0 < 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  exact mul_pos (by norm_num) (sq_pos_of_pos hb)

theorem r0_pos (s : ℝ) : 0 < r0 s :=
  one_div_pos.mpr (r0_denominator_pos s)

theorem r0_le_one_div_hundred (s : ℝ) : r0 s ≤ 1 / 100 := by
  have hd : (100 : ℝ) ≤ 100 * (1 + s ^ 2) ^ 2 := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  unfold r0
  apply (div_le_div_iff₀ (r0_denominator_pos s) (by norm_num : (0 : ℝ) < 100)).2
  simpa only [one_mul] using hd

theorem r0_contDiff : ContDiff ℝ (⊤ : ℕ∞) r0 := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => 100 * (1 + s ^ 2) ^ 2) := by
    fun_prop
  unfold r0
  exact contDiff_const.div hd (fun s => (r0_denominator_pos s).ne')

theorem targetK_contDiff (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => targetK s i j) := by
  have hpulse := (rotatingPulseK_contDiff pulseLength i j).comp
    (contDiff_id.sub (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (10 : ℝ))))
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun s => rotatingPulseK pulseLength (s - 10) i j - r0 s * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  exact hpulse.sub (r0_contDiff.mul contDiff_const)

theorem targetK_symm (s : ℝ) : (targetK s).transpose = targetK s := by
  unfold targetK
  rw [Matrix.transpose_sub, rotatingPulseK_symm, Matrix.transpose_smul, Matrix.transpose_one]

theorem targetK_trace (s : ℝ) :
    (targetK s).trace = (rotatingPulseK pulseLength (s - 10)).trace - 2 * r0 s := by
  simp [targetK, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] <;> ring

theorem targetK_trace_neg (s : ℝ) : (targetK s).trace < 0 := by
  rw [targetK_trace]
  have hp := rotatingPulse_trace_nonpos pulseLength (s - 10)
  have hr := r0_pos s
  linarith

theorem targetK_forwardClock_contDiff {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => targetK (nullAffineClock a ha hlower t) i j) :=
  (targetK_contDiff i j).comp (nullAffineClock_contDiff ha hlower)

/-- Actual positive trace-control function; no curvature field is supplied. -/
noncomputable def controlP (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : ℝ :=
  -(a t) ^ 2 * (targetK (nullAffineClock a ha hlower t)).trace

theorem controlP_pos {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hlower : ∀ t, 1 ≤ a t) (t : ℝ) : 0 < controlP a ha hlower t := by
  have hap : 0 < a t := lt_of_lt_of_le zero_lt_one (hlower t)
  have ht := targetK_trace_neg (nullAffineClock a ha hlower t)
  have hp := mul_pos (sq_pos_of_pos hap) (neg_pos.mpr ht)
  unfold controlP
  nlinarith

end ControlProfile
end SingularityLab.Geometry.RadialWarp
