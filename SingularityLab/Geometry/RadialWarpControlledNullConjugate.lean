import SingularityLab.Geometry.RadialWarpControlledNullWindow
import SingularityLab.Geometry.RadialWarpTargetMatrixCertificate
import SingularityLab.Geometry.C2TidalSixCriterion

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Matrix MatrixODE ControlProfile

theorem nullLine_sixMatrix_eq_target :
    tidalSixMatrix (spacetime.toC2.tidalA nullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower))
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) =
      tidalSixMatrix targetK (tidalUnitRampCutoff pulseLength)
        9 (pulseLength+11) (2*(pulseLength+2)) := by
  have hab : (9:ℝ) ≤ pulseLength+11 := by unfold pulseLength; nlinarith [Real.pi_pos]
  unfold tidalSixMatrix finiteTidalMatrix
  ext i j
  apply intervalIntegral.integral_congr
  intro s hs
  have hm : s ∈ Icc 9 (pulseLength+11) := by rwa [uIcc_of_le hab] at hs
  dsimp only
  exact congrArg (fun K : Matrix (Fin 2) (Fin 2) ℝ => tidalPair K
    (tidalSixBasis (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) i s)
    (tidalSixBasis (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) j s)
    (tidalSixBasisPrime (tidalUnitRampCutoff pulseLength) (deriv (tidalUnitRampCutoff pulseLength))
      9 (pulseLength+11) (2*(pulseLength+2)) i s)
    (tidalSixBasisPrime (tidalUnitRampCutoff pulseLength) (deriv (tidalUnitRampCutoff pulseLength))
      9 (pulseLength+11) (2*(pulseLength+2)) j s)) (nullLine_tidalA_eq_target hm.1)

/-- The actual same complete null line has a pair in the fixed finite window. -/
theorem nullLine_conjugate_target_window :
    ∃ t ∈ Ioc (9:ℝ) (pulseLength+11), spacetime.toC2.IsConjugateAlong nullLine univ 9 t := by
  refine LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
    (S := spacetime.toC2) Minkowski.finrank_E4 nullLine_nullFrame
    (a := (9:ℝ)) (b := pulseLength+11)
    (by unfold pulseLength; nlinarith [Real.pi_pos]) (subset_univ _)
    (tidalUnitRampCutoff_contDiff pulseLength) (tidalUnitRampCutoff_zero pulseLength)
    (tidalUnitRampCutoff_one pulseLength) (2*(pulseLength+2)) ?_
  refine ⟨rotatingSixCoefficients, ?_⟩
  rw [nullLine_sixMatrix_eq_target]
  exact targetSixMatrix_negative

end SingularityLab.Geometry.RadialWarp.ControlledTube
