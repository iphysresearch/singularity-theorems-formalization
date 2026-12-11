import SingularityLab.Geometry.RadialWarpRestrictedNullFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.MatrixODE
open Set Filter Topology Matrix

/-- A genuine zero germ is used for A', not merely A(t)=0. -/
theorem rotatingPulseK_zero_left {L t : ℝ} (ht : t < -3) : rotatingPulseK L t = 0 := by
  have hAgerm : rotatingPulseA L =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact rotatingPulseA_zero_outside (Or.inl hu.le)
  have ha : rotatingPulseA L t = 0 := hAgerm.self_of_nhds
  have hap : deriv (rotatingPulseA L) t = 0 := by simpa using hAgerm.deriv_eq
  have hbp : deriv (rotatingPulseB L) t = 0 := by
    rw [rotatingPulseB_deriv]
    change rotatingPulseA L t * deriv (rotatingPulseAngle L) t = 0
    rw [ha, zero_mul]
  simp [rotatingPulseK, tidalPartitionProfile, ha, hap, hbp]
end SingularityLab.MatrixODE

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Filter Topology Matrix MatrixODE ControlProfile

noncomputable def canonicalBlend (s : ℝ) : ℝ :=
  blend (nullTime collarWarp collarWarp_contDiff warpLower s)
noncomputable def canonicalBackground (s : ℝ) : ℝ :=
  nullPointTidalScalar collarWarp (nullTime collarWarp collarWarp_contDiff warpLower s)
noncomputable def canonicalEffectiveR (s : ℝ) : ℝ :=
  canonicalBlend s * r0 s - (1 - canonicalBlend s) * canonicalBackground s

/-- The cutoff transition occurs well before the translated pulse support. -/
theorem canonicalPulse_zero_of_blend_ne_one {s : ℝ} (hz : canonicalBlend s ≠ 1) :
    rotatingPulseK pulseLength (s - 10) = 0 := by
  let τ := nullTime collarWarp collarWarp_contDiff warpLower s
  have hz' : blend τ ≠ 1 := hz
  have hsq : τ^2 < 9 / 256 := by
    by_contra hn
    exact hz' (blend_one (le_of_not_gt hn))
  have ht : τ < (1/2 : ℝ) := by nlinarith [sq_nonneg (τ - 1/2)]
  have hc := affineClock_strictMono ht
  have hh : affineClock (1/2) ≤ 1 := by
    simpa using affineClock_le_twice (t := 1/2) (by norm_num)
  change affineClock (affineClock.symm s) < affineClock (1/2) at hc
  rw [affineClock.apply_symm_apply] at hc
  apply rotatingPulseK_zero_left
  linarith

/-- Compute the full actual blend, including its inner collar interval. -/
theorem nullLine_tidalA_blended (s : ℝ) :
    spacetime.toC2.tidalA nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
      ((1 - canonicalBlend s) * canonicalBackground s) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + canonicalBlend s • targetK s := by
  have hp := controlledMetric_tidal collarWarp_contDiff warpLower
    (nullTime collarWarp collarWarp_contDiff warpLower s)
    (nullAngle collarWarp collarWarp_contDiff warpLower s)
  rw [Tube.metric_tidal] at hp
  change _ = ((1-canonicalBlend s)*canonicalBackground s) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      canonicalBlend s • targetK (affineClock (affineClock.symm s)) at hp
  rw [affineClock.apply_symm_apply] at hp
  calc
    spacetime.toC2.tidalA nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
        nullPointTidalScalar collarWarp (nullTime collarWarp collarWarp_contDiff warpLower s) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (2 * collarWarp (nullTime collarWarp collarWarp_contDiff warpLower s)^2)⁻¹ •
            (Q (nullTime collarWarp collarWarp_contDiff warpLower s) +
              (Q (nullTime collarWarp collarWarp_contDiff warpLower s)).transpose) :=
      Tube.c2_completeNull_tidalA collarWarp_contDiff warpLower Q_contDiff L_contDiff s
    _ = _ := hp

/-- P is the actual predetermined finite pulse; the global actual K is evaluated. -/
theorem nullLine_tidalA_global (s : ℝ) :
    spacetime.toC2.tidalA nullLine (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
      rotatingPulseK pulseLength (s - 10) - canonicalEffectiveR s •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hP : canonicalBlend s • rotatingPulseK pulseLength (s - 10) =
      rotatingPulseK pulseLength (s - 10) := by
    by_cases hz : canonicalBlend s = 1
    · simp [hz]
    · rw [canonicalPulse_zero_of_blend_ne_one hz, smul_zero]
  rw [nullLine_tidalA_blended]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hP
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  simp only [targetK, canonicalEffectiveR, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  linear_combination hij

/-- Positivity comes from r0 on the exterior and actual same-line Ricci on the collar. -/
theorem canonicalEffectiveR_pos (s : ℝ) : 0 < canonicalEffectiveR s := by
  by_cases hz : canonicalBlend s = 1
  · simpa [canonicalEffectiveR, hz] using r0_pos s
  · have hP := canonicalPulse_zero_of_blend_ne_one hz
    have hn : (spacetime.toC2.tidalA nullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower) s).trace < 0 := by
      rw [spacetime.toC2.tidalA_trace_null nullLine_nullFrame
        (by simpa using Minkowski.finrank_E4) (mem_univ s)]
      rw [spacetime.toC2_ricA nullLine s]
      exact nullLine_ricA_neg s
    rw [nullLine_tidalA_global, hP] at hn
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hn
    linarith

/-- Same actual new Good carrier, via the already proved actual tidal dictionary. -/
theorem negativeRegionNullLine_tidalA_global (s : ℝ) :
    negativeRegionSpacetime.toC2.tidalA negativeRegionNullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) s =
      rotatingPulseK pulseLength (s - 10) - canonicalEffectiveR s •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  (restrictedNullLine_c2_tidalA good isOpen_good subset_rfl nullCircleCoords_mem_good
    (nullScreenField collarWarp collarWarp_contDiff warpLower) s).trans (nullLine_tidalA_global s)

end SingularityLab.Geometry.RadialWarp.ControlledTube
