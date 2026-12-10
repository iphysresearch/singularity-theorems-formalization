import SingularityLab.Geometry.RadialWarpControlledRestriction
import SingularityLab.Geometry.RadialWarpTubeChronology
import SingularityLab.Geometry.RadialWarpNullCoframes
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-! Actual parent compact-annulus causal speed and covariant cosmic-Hessian bounds, with all constants derived from the metric. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.CosmicCoverage
open Set Metric Filter Topology ContinuousLinearMap
open Minkowski (E4)

/-- A compact annulus in the ACTUAL full parent, not the nonclosed gated carrier. -/
def annulus (l u : ℝ) : Set E4 :=
  {z | Real.exp (2*l) ≤ radiusSquare z ∧ radiusSquare z ≤ Real.exp (2*u)}

theorem annulus_subset_domain (l u : ℝ) : annulus l u ⊆ RadialWarp.domain := by
  intro z hz
  exact (Real.exp_pos (2*l)).trans_le hz.1

theorem radiusSquare_coord_sq_le (z : E4) (i : Fin 4) : (z i)^2 ≤ radiusSquare z := by
  exact Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => sq_nonneg (z j))
    (Finset.mem_univ i)

theorem isClosed_annulus (l u : ℝ) : IsClosed (annulus l u) :=
  (isClosed_le continuous_const radiusSquare_contDiff.continuous).inter
    (isClosed_le radiusSquare_contDiff.continuous continuous_const)

theorem annulus_norm_le {l u : ℝ} {z : E4} (hz : z ∈ annulus l u) :
    ‖z‖ ≤ 1+Real.exp (2*u) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1+Real.exp (2*u))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (Tube.abs_le_one_add_square (z i)).trans
    (by linarith [radiusSquare_coord_sq_le z i, hz.2])

theorem isCompact_annulus (l u : ℝ) : IsCompact (annulus l u) := by
  apply (isCompact_closedBall (0 : E4) (1+Real.exp (2*u))).of_isClosed_subset
    (isClosed_annulus l u)
  intro z hz
  simpa only [mem_closedBall, dist_zero_right] using annulus_norm_le hz

theorem exp_twice_cosmicTime {z : E4} (hz : z ∈ RadialWarp.domain) :
    Real.exp (2*cosmicTime z) = radiusSquare z := by
  rw [cosmicTime, show 2*(Real.log (radiusSquare z)/2) = Real.log (radiusSquare z) by ring,
    Real.exp_log hz]

theorem mem_annulus_of_time_mem {l u : ℝ} {z : E4} (hz : z ∈ RadialWarp.domain)
    (ht : cosmicTime z ∈ Icc l u) : z ∈ annulus l u := by
  constructor
  · rw [← exp_twice_cosmicTime hz]
    exact Real.exp_le_exp.mpr (by linarith [ht.1])
  · rw [← exp_twice_cosmicTime hz]
    exact Real.exp_le_exp.mpr (by linarith [ht.2])

/-- The actual parent future cone. Nonzero is explicit; no test-family existence is assumed. -/
def futureCausal (z v : E4) : Prop :=
  v ≠ 0 ∧ metric.g z v v ≤ 0 ∧ metric.g z (timeVector z) v < 0

/-- This actual covector positivity uses the PROVED quantitative double-null-update
future_iff, not only the fact that timeVector is timelike. -/
theorem futureCausal_radial_pos {z v : E4} (hz : z ∈ RadialWarp.domain)
    (hv : futureCausal z v) : 0 < radialU z v :=
  (Tube.metricField_future_iff collarWarp collarWarp_pos Q L hz hv.1 hv.2.1).mp hv.2.2

/-- Closed future inequality is intentional: actual timelike-perp positivity excludes zero. -/
def normalizedFuture (l u : ℝ) : Set (E4 × E4) :=
  (annulus l u ×ˢ sphere (0 : E4) 1) ∩
    {q | metric.g q.1 q.2 q.2 ≤ 0 ∧ metric.g q.1 (timeVector q.1) q.2 ≤ 0}

theorem normalizedFuture_causal {l u : ℝ} {q : E4 × E4}
    (hq : q ∈ normalizedFuture l u) : futureCausal q.1 q.2 := by
  have hz := annulus_subset_domain l u hq.1.1
  have hn : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1.2
  have hv : q.2 ≠ 0 := ne_zero_of_norm_ne_zero (by rw [hn]; exact one_ne_zero)
  refine ⟨hv, hq.2.1, lt_of_le_of_ne hq.2.2 ?_⟩
  intro heq
  have hp := (metric.lorentz q.1 hz).pos_of_perp_timelike
    (Tube.metricField_time_timelike collarWarp collarWarp_pos Q L hz) heq hv
  exact (not_lt_of_ge hq.2.1) hp

theorem normalizedFuture_radial_pos {l u : ℝ} {q : E4 × E4}
    (hq : q ∈ normalizedFuture l u) : 0 < radialU q.1 q.2 :=
  futureCausal_radial_pos (annulus_subset_domain l u hq.1.1) (normalizedFuture_causal hq)

theorem isCompact_normalizedFuture (l u : ℝ) : IsCompact (normalizedFuture l u) := by
  let K : Set (E4 × E4) := annulus l u ×ˢ sphere (0 : E4) 1
  have hK : IsCompact K := (isCompact_annulus l u).prod (isCompact_sphere _ _)
  have hg : ContinuousOn (fun q : E4 × E4 => metric.g q.1) K :=
    metric.smooth.continuousOn.comp continuousOn_fst
      (fun q hq => annulus_subset_domain l u hq.1)
  have hgg : ContinuousOn (fun q : E4 × E4 => metric.g q.1 q.2 q.2) K :=
    (hg.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have hgt : ContinuousOn (fun q : E4 × E4 => metric.g q.1 (timeVector q.1) q.2) K :=
    (hg.clm_apply continuousOn_fst).clm_apply continuousOn_snd
  have hc1 := hgg.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
  have hc2 := hgt.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
  have hc : IsClosed (normalizedFuture l u) := by
    convert hc1.inter hc2 using 1
    ext q
    simp only [normalizedFuture, K, mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq]
    tauto
  exact hK.of_isClosed_subset hc (fun _ hq => hq.1)

theorem continuousOn_radial_joint (l u : ℝ) :
    ContinuousOn (fun q : E4 × E4 => radialU q.1 q.2) (normalizedFuture l u) := by
  have hr : ContinuousOn (fun q : E4 × E4 => radialUForm q.1) (normalizedFuture l u) :=
    radialUForm_contDiffOn.continuousOn.comp continuousOn_fst
      (fun q hq => annulus_subset_domain l u hq.1.1)
  simpa only [radialUForm_apply] using hr.clm_apply continuousOn_snd

/-- A positive uniform minimum of ACTUAL dt on ACTUAL normalized future directions. -/
theorem annulus_radial_unit_lower (l u : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ normalizedFuture l u, δ ≤ radialU q.1 q.2 :=
  (isCompact_normalizedFuture l u).exists_forall_le'
    (continuousOn_radial_joint l u) (fun _ hq => normalizedFuture_radial_pos hq)

theorem radial_smul (z v : E4) (c : ℝ) : radialU z (c • v) = c*radialU z v := by
  rw [← radialUForm_apply, map_smul, smul_eq_mul, radialUForm_apply]

/-- Actual full-parent annulus cone inequality, obtained from the compact minimum. -/
theorem annulus_speed_le (l u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ annulus l u, ∀ v : E4,
      futureCausal z v → ‖v‖ ≤ C*radialU z v := by
  obtain ⟨δ, hδ, hmin⟩ := annulus_radial_unit_lower l u
  refine ⟨δ⁻¹, inv_pos.mpr hδ, fun z hz v hv => ?_⟩
  let c : ℝ := ‖v‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hv.1)
  have hn : c • v ∈ sphere (0 : E4) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv.1)
  have hcausal : metric.g z (c • v) (c • v) ≤ 0 := by
    change metric.toC2.g z (c • v) (c • v) ≤ 0
    rw [metric.toC2.g_smul_smul_actual]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hv.2.1
  have hfuture : metric.g z (timeVector z) (c • v) ≤ 0 := by
    rw [map_smul, smul_eq_mul]
    exact (mul_neg_of_pos_of_neg hc hv.2.2).le
  have hh := hmin (z, c • v) ⟨⟨hz, hn⟩, hcausal, hfuture⟩
  rw [radial_smul] at hh
  have hdiv : δ ≤ radialU z v / ‖v‖ := by simpa only [c, div_eq_mul_inv, mul_comm] using hh
  have hm : δ*‖v‖ ≤ radialU z v := (le_div_iff₀ (norm_pos_iff.mpr hv.1)).mp hdiv
  rw [show δ⁻¹*radialU z v = radialU z v/δ by ring]
  apply (le_div_iff₀ hδ).mpr
  linarith

/-- Literal Frechet Hessian of the ACTUAL d(cosmicTime), represented by radialUForm. -/
noncomputable def cosmicHessian (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  fderiv ℝ radialUForm z

/-- Literal covariant Hessian evaluated on v,v using the ACTUAL parent Christoffel map. -/
noncomputable def cosmicAcceleration (z v : E4) : ℝ :=
  cosmicHessian z v v-radialUForm z (metric.Γ z v v)

/-- A true WHOLE neighborhood equality, before differentiating the covector field. -/
theorem radialUForm_fderiv_germ {z : E4} (hz : z ∈ RadialWarp.domain) :
    radialUForm =ᶠ[𝓝 z] (fderiv ℝ cosmicTime) := by
  filter_upwards [RadialWarp.isOpen_domain.mem_nhds hz] with w hw
  exact radialUForm_eq_fderiv_cosmicTime hw

theorem cosmicHessian_eq_second_fderiv {z : E4} (hz : z ∈ RadialWarp.domain) :
    cosmicHessian z = fderiv ℝ (fderiv ℝ cosmicTime) z :=
  (radialUForm_fderiv_germ hz).fderiv_eq

theorem cosmicAcceleration_eq_covariantHessian {z : E4} (hz : z ∈ RadialWarp.domain) (v : E4) :
    cosmicAcceleration z v = fderiv ℝ (fderiv ℝ cosmicTime) z v v-
      fderiv ℝ cosmicTime z (metric.Γ z v v) := by
  rw [cosmicAcceleration, cosmicHessian_eq_second_fderiv hz, radialUForm_eq_fderiv_cosmicTime hz]

theorem continuousOn_cosmicHessian : ContinuousOn cosmicHessian RadialWarp.domain :=
  radialUForm_contDiffOn.continuousOn_fderiv_of_isOpen RadialWarp.isOpen_domain (by simp)

theorem continuousOn_parentGamma : ContinuousOn metric.Γ RadialWarp.domain :=
  metric.toC2.contDiffOn_Γ.continuousOn

/-- All coefficient bounds are THEOREMS from the same ACTUAL parent compact annulus. -/
theorem annulus_coefficient_bounds (l u : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ annulus l u,
      ‖metric.Γ z‖ ≤ B ∧ ‖cosmicHessian z‖ ≤ B ∧ ‖radialUForm z‖ ≤ B := by
  have hK := isCompact_annulus l u
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_parentGamma.mono (annulus_subset_domain l u))
  obtain ⟨H, hH⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_cosmicHessian.mono (annulus_subset_domain l u))
  obtain ⟨F, hF⟩ := hK.exists_bound_of_continuousOn
    (radialUForm_contDiffOn.continuousOn.mono (annulus_subset_domain l u))
  refine ⟨1+|G|+|H|+|F|, by positivity, fun z hz => ?_⟩
  exact ⟨by linarith [hG z hz, le_abs_self G, abs_nonneg H, abs_nonneg F],
    by linarith [hH z hz, le_abs_self H, abs_nonneg G, abs_nonneg F],
    by linarith [hF z hz, le_abs_self F, abs_nonneg G, abs_nonneg H]⟩

theorem bilinear_diag_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E4 →L[ℝ] E4 →L[ℝ] F) (v : E4) : ‖L v v‖ ≤ ‖L‖*‖v‖^2 := by
  calc
    _ ≤ ‖L v‖*‖v‖ := (L v).le_opNorm v
    _ ≤ (‖L‖*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

theorem cosmicAcceleration_norm_bound (z v : E4) :
    |cosmicAcceleration z v| ≤
      (‖cosmicHessian z‖+‖radialUForm z‖*‖metric.Γ z‖)*‖v‖^2 := by
  calc
    _ ≤ |cosmicHessian z v v|+|radialUForm z (metric.Γ z v v)| := by
      simpa only [cosmicAcceleration, sub_eq_add_neg, abs_neg] using
        abs_add_le (cosmicHessian z v v) (-(radialUForm z (metric.Γ z v v)))
    _ ≤ ‖cosmicHessian z‖*‖v‖^2+‖radialUForm z‖*‖metric.Γ z v v‖ := by
      exact add_le_add (by simpa only [Real.norm_eq_abs] using bilinear_diag_norm_le (cosmicHessian z) v)
        (by simpa only [Real.norm_eq_abs] using (radialUForm z).le_opNorm (metric.Γ z v v))
    _ ≤ ‖cosmicHessian z‖*‖v‖^2+‖radialUForm z‖*(‖metric.Γ z‖*‖v‖^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (bilinear_diag_norm_le (metric.Γ z) v) (norm_nonneg (radialUForm z)))
    _ = _ := by ring

/-- The exact quadratic cosmic-acceleration estimate needed by the real log comparison.
Every constant is derived above. This is NOT an external gate/control hypothesis. -/
theorem annulus_cosmicAcceleration_bound (l u : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ annulus l u, ∀ v : E4,
      futureCausal z v → |cosmicAcceleration z v| ≤ C*(radialU z v)^2 := by
  obtain ⟨B, hB, hcoef⟩ := annulus_coefficient_bounds l u
  obtain ⟨A, hA, hspeed⟩ := annulus_speed_le l u
  refine ⟨(B+B^2)*A^2+1, by positivity, fun z hz v hv => ?_⟩
  have hnorm := hspeed z hz v hv
  have hsq : ‖v‖^2 ≤ A^2*(radialU z v)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
    nlinarith
  have hco := hcoef z hz
  have hprod : ‖radialUForm z‖*‖metric.Γ z‖ ≤ B^2 := by
    have hh := mul_le_mul hco.2.2 hco.1 (norm_nonneg _) hB.le
    nlinarith
  calc
    _ ≤ (‖cosmicHessian z‖+‖radialUForm z‖*‖metric.Γ z‖)*‖v‖^2 :=
      cosmicAcceleration_norm_bound z v
    _ ≤ (B+B^2)*‖v‖^2 := mul_le_mul_of_nonneg_right (add_le_add hco.2.1 hprod) (sq_nonneg _)
    _ ≤ (B+B^2)*(A^2*(radialU z v)^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ ((B+B^2)*A^2+1)*(radialU z v)^2 := by nlinarith [sq_nonneg (radialU z v)]

end SingularityLab.Geometry.RadialWarp.ControlledTube.CosmicCoverage
