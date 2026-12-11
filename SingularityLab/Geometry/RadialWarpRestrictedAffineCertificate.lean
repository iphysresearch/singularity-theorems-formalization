import SingularityLab.Geometry.RadialWarpRestrictedNullFrame
import SingularityLab.Geometry.C2SixAffineInvariant
import SingularityLab.Geometry.C2CausalSmoothBridge
import SingularityLab.Geometry.C2AffineCausal

/-! A no-provider consumer: the already specified actual restricted null line,
its actual maximal future reflection, a reflected negative six matrix, and new
actual conjugacy. This single-line certificate makes no global N assertion. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Matrix MatrixODE ControlProfile SG40Spec LorentzSpacetimeC2

/-- Same actual restricted spacetime and specified line; all witnesses are proved. -/
theorem negativeRegionNullLine_affine_reflection_certificate :
    (revC2 negativeRegionSpacetime.toC2).IsMaximalSpacetimeGeodesic
      (fun s => negativeRegionNullLine (-s)) univ ∧
    (∀ s, (revC2 negativeRegionSpacetime.toC2).C2ConeAt
      (negativeRegionNullLine (-s)) (vel (fun r => negativeRegionNullLine (-r)) s)) ∧
    (∃ c, c ⬝ᵥ (tidalSixMatrix
      ((revC2 negativeRegionSpacetime.toC2).tidalA (fun s => negativeRegionNullLine (-s))
        (fun i s => nullScreenField collarWarp collarWarp_contDiff warpLower i (-s)))
      (fun u => tidalUnitRampCutoff pulseLength (1-u)) (-(pulseLength+11)) (-9)
      (2*(pulseLength+2)) *ᵥ c) < 0) ∧
    ∃ t ∈ Ioc (-(pulseLength+11)) (-9),
      (revC2 negativeRegionSpacetime.toC2).IsConjugateAlong
        (fun s => negativeRegionNullLine (-s)) univ (-(pulseLength+11)) t := by
  have hmax : negativeRegionSpacetime.toC2.IsMaximalSpacetimeGeodesic negativeRegionNullLine univ :=
    ⟨negativeRegionNullLine_c2_nullFrame.geod, fun _ _ _ _ _ => subset_univ _⟩
  have hc : ∀ s ∈ (univ : Set ℝ), negativeRegionSpacetime.toC2.C2ConeAt
      (negativeRegionNullLine s) (vel negativeRegionNullLine s) := by
    intro s _
    exact (negativeRegionSpacetime.toC2_causalVelocity_iff negativeRegionNullLine s).mpr
      (negativeRegionNullLine_test.2.1 s)
  have hfuture := maximalFuture_comp_affine_neg_revC2 hmax hc
    (show (-1:ℝ) < 0 by norm_num) 0
  have hab : -(pulseLength+11) < (-9:ℝ) := by
    unfold pulseLength
    nlinarith [Real.pi_pos]
  have hold : ∃ c, c ⬝ᵥ (tidalSixMatrix
      (negativeRegionSpacetime.toC2.tidalA negativeRegionNullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower))
      (tidalUnitRampCutoff pulseLength) ((-1:ℝ)*(-9)+0)
      ((-1:ℝ)*(-(pulseLength+11))+0) (2*(pulseLength+2)) *ᵥ c) < 0 := by
    simpa only [neg_one_mul, neg_neg, add_zero] using
      (show ∃ c, c ⬝ᵥ (tidalSixMatrix
        (negativeRegionSpacetime.toC2.tidalA negativeRegionNullLine
          (nullScreenField collarWarp collarWarp_contDiff warpLower))
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11) (2*(pulseLength+2)) *ᵥ c) < 0 from
        ⟨rotatingSixCoefficients, negativeRegionNullLine_sixMatrix_negative⟩)
  have hn := (tidalSixMatrix_affine_neg_negative_iff negativeRegionNullLine_c2_nullFrame.revC2
    (tidalUnitRampCutoff_contDiff pulseLength) (show (-1:ℝ) < 0 by norm_num)
    hab 0 (2*(pulseLength+2)) (subset_univ _)).mpr hold
  have hp := c2_null_pair_of_tidalSixMatrix_neg_after_affine_neg Minkowski.finrank_E4
    negativeRegionNullLine_c2_nullFrame (tidalUnitRampCutoff_contDiff pulseLength)
    (tidalUnitRampCutoff_zero pulseLength) (tidalUnitRampCutoff_one pulseLength)
    (show (-1:ℝ) < 0 by norm_num) hab 0 (2*(pulseLength+2)) (subset_univ _) hold
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [neg_one_mul, add_zero, preimage_univ] using hfuture.1
  · simpa only [neg_one_mul, add_zero, preimage_univ, mem_univ, forall_const] using hfuture.2
  · simpa only [neg_one_mul, add_zero] using hn
  · simpa only [neg_one_mul, add_zero, preimage_univ] using hp

end SingularityLab.Geometry.RadialWarp.ControlledTube
