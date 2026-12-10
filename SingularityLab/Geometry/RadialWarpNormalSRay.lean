import SingularityLab.Geometry.RadialWarpNormalShape
import SingularityLab.Geometry.RadialWarpFutureNormal
import SingularityLab.Geometry.RadialWarpNullRicciTail
import SingularityLab.Geometry.RadialWarpTubeChronology
import SingularityLab.Geometry.StrongCausal

/-!
NOT COMPILED. A full proof candidate, not a checked theorem.

The first two imports are INTENDED PROMOTION NAMES for the two sealed
notes-only candidates SG_TIDAL_D2_NORMAL_SHAPE_20261126.lean.txt and
SG_TIDAL_D2_FUTURE_NORMAL_20261126.lean.txt. Root may choose different names.
Every result below has a proof term; no postulate or proof placeholder occurs.
Only root may elaborate/promote these notes.

The final maximizing statement quantifies over the project's actual finite
piecewise C1 causal curves in the SAME Gate spacetime and from ANY point of
the SAME whole S3. No competitor is confined to a smaller D(S).
The radial curve is legal on I=(-eta,infinity), not asserted maximal on I.
The previously drafted actual maximal extension retains its true domain D.

The original FG remarks concern complete S-rays in ambient M. A separately
invented D(S)-restricted variant requires its own domain audit. This draft
does not replace M by D(S). A consumer using continuous causal curves with
a different length convention still needs the precise curve-class/length
dictionary, not merely equality of endpoint chronological relations.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section

namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Set Filter Topology ContinuousLinearMap MeasureTheory
open Minkowski (E4)
open MatrixODE ControlProfile

/-! Exact quadratic forms, before making any causal inference. -/

private def rayQuad (K : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  ((K 0 0 * x * x + K 0 1 * x * y) + K 1 0 * y * x) + K 1 1 * y * y

private theorem rayQuad_sub (K J : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    rayQuad (K - J) x y = rayQuad K x y - rayQuad J x y := by
  simp only [rayQuad, Matrix.sub_apply]
  ring

private theorem rayQuad_smul (c : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    rayQuad (c • K) x y = c * rayQuad K x y := by
  simp only [rayQuad, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rayQuad_one (x y : ℝ) :
    rayQuad (1 : Matrix (Fin 2) (Fin 2) ℝ) x y = x ^ 2 + y ^ 2 := by
  simp [rayQuad, Matrix.one_apply]
  ring

private theorem rayQuad_zero (x y : ℝ) :
    rayQuad (0 : Matrix (Fin 2) (Fin 2) ℝ) x y = 0 := by
  simp [rayQuad]

private theorem ray_rotatingD_bound (s x y : ℝ) :
    rayQuad (rotatingD s) x y ≤ x ^ 2 + y ^ 2 := by
  have hid : x ^ 2 + y ^ 2 - rayQuad (rotatingD s) x y =
      2 * (-Real.sin s * x + Real.cos s * y) ^ 2 := by
    simp only [rayQuad, rotatingD, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -(2 * x ^ 2) * Real.sin_sq_add_cos_sq s
  nlinarith [sq_nonneg (-Real.sin s * x + Real.cos s * y)]

private theorem ray_rotatingK_bound (s x y : ℝ) :
    rayQuad (rotatingK s) x y ≤ (4 / 5 : ℝ) * (x ^ 2 + y ^ 2) := by
  rw [rotatingK, rayQuad_sub, rayQuad_smul, rayQuad_one]
  linarith [ray_rotatingD_bound s x y]

private theorem ray_pulse_bound (L s x y : ℝ) :
    rayQuad (rotatingPulseK L s) x y ≤
      (4 / 5 : ℝ) * (x ^ 2 + y ^ 2) := by
  have hpart := rotatingPulse_partition L s
  have hn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hα : rotatingPulseA L s ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (rotatingPulseB L s)]
  have hK := mul_le_mul_of_nonneg_left (ray_rotatingK_bound s x y)
    (sq_nonneg (rotatingPulseA L s))
  have hder : 0 ≤ (deriv (rotatingPulseA L) s ^ 2 +
      deriv (rotatingPulseB L) s ^ 2) * (x ^ 2 + y ^ 2) :=
    mul_nonneg (by positivity) hn
  have hrest := mul_nonneg
    (show 0 ≤ 1 - rotatingPulseA L s ^ 2 by linarith) hn
  unfold rotatingPulseK tidalPartitionProfile
  rw [rayQuad_sub, rayQuad_smul, rayQuad_smul, rayQuad_one]
  nlinarith

private theorem ray_pulse_zero_left {L s : ℝ} (hs : s < -3) :
    rotatingPulseK L s = 0 := by
  have hgerm : rotatingPulseAngle L =ᶠ[𝓝 s] fun _ => Real.pi / 2 := by
    filter_upwards [gt_mem_nhds hs] with u hu
    have hzero : tidalRampCutoff (L + 4) (u + 2) = 0 :=
      tidalRampCutoff_zero_left (by linarith)
    simp [rotatingPulseAngle, hzero]
  have hangle : rotatingPulseAngle L s = Real.pi / 2 := hgerm.self_of_nhds
  have hdangle : deriv (rotatingPulseAngle L) s = 0 := by
    rw [hgerm.deriv_eq]
    simp
  simp [rotatingPulseK, tidalPartitionProfile, rotatingPulseA_deriv,
    rotatingPulseB_deriv, rotatingPulseA, hangle, hdangle]

private theorem ray_target_bound (s x y : ℝ) :
    rayQuad (targetK s) x y ≤ (4 / 5 : ℝ) * (x ^ 2 + y ^ 2) := by
  rw [targetK, rayQuad_sub, rayQuad_smul, rayQuad_one]
  have hR := mul_nonneg (r0_pos s).le
    (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
  linarith [ray_pulse_bound pulseLength (s - 10) x y]

/-! The early collar lies strictly before the pulse in the ACTUAL affine clock. -/

private theorem ray_clock_half_bound :
    nullAffineClock collarWarp collarWarp_contDiff
      (fun t => (collarWarp_bounds t).1) (1 / 2) ≤ 1 := by
  rw [nullAffineClock_apply]
  unfold BounceWindow.integralClock
  have hden : ∀ t, nullClockDensity collarWarp t ≤ 2 := by
    intro t
    have hs := mul_le_mul_of_nonneg_left (collarWarp_bounds t).2
      (Real.sqrt_nonneg 2)
    unfold nullClockDensity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hi := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((nullClockDensity_continuous collarWarp_contDiff).intervalIntegrable 0 (1 / 2))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 (1 / 2))
    (fun t _ => hden t)
  have he : (∫ _ : ℝ in (0 : ℝ)..(1 / 2), (2 : ℝ)) = 1 := by norm_num
  rwa [he] at hi

private theorem ray_clock_early {t : ℝ} (ht : t ≤ 1 / 2) :
    nullAffineClock collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t ≤ 1 := by
  have hm : StrictMono
      (nullAffineClock collarWarp collarWarp_contDiff
        (fun s => (collarWarp_bounds s).1) : ℝ → ℝ) :=
    strictMono_of_hasDerivAt_pos
      (nullAffineClock_hasDerivAt collarWarp_contDiff
        (fun s => (collarWarp_bounds s).1))
      (nullClockDensity_pos (fun s => (collarWarp_bounds s).1))
  exact (hm.monotone ht).trans ray_clock_half_bound

/-! Q <= (3/5)(-L) is verified for the prescribed matrices, not supplied. -/

private theorem ray_star_dominance (t x y : ℝ) :
    rayQuad (lStar collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t) x y ≤ 0 ∧
    rayQuad (qStar collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t) x y ≤
      (3 / 5 : ℝ) * (-rayQuad (lStar collarWarp collarWarp_contDiff
        (fun s => (collarWarp_bounds s).1) t) x y) := by
  let P := controlP collarWarp collarWarp_contDiff
    (fun s => (collarWarp_bounds s).1) t
  let c := cTrace collarWarp t
  let D := youngD collarWarp t
  let l := -(c ^ 2 + c + 2 + 2 * D ^ 2 / P) / 2
  have hP : 0 < P := controlP_pos collarWarp_contDiff
    (fun s => (collarWarp_bounds s).1) t
  have hlform :
      rayQuad (lStar collarWarp collarWarp_contDiff
        (fun s => (collarWarp_bounds s).1) t) x y = l * (x ^ 2 + y ^ 2) := by
    unfold lStar
    rw [rayQuad_smul, rayQuad_one]
  have hn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  by_cases ht : t ≤ 1 / 2
  · let k := nullAffineClock collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t
    let R := collarWarp t ^ 2 * r0 k
    have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) (r0_pos _).le
    have hpulse : rotatingPulseK pulseLength (k - 10) = 0 :=
      ray_pulse_zero_left (by have := ray_clock_early ht; dsimp only [k]; linarith)
    have hqform :
        rayQuad (qStar collarWarp collarWarp_contDiff
          (fun s => (collarWarp_bounds s).1) t) x y =
          (-R - c / 2) * (x ^ 2 + y ^ 2) := by
      simp only [qStar, rayQuad_sub, rayQuad_smul, rayQuad_one]
      change collarWarp t ^ 2 * rayQuad (targetK k) x y -
        c / 2 * (x ^ 2 + y ^ 2) = _
      rw [targetK, hpulse, rayQuad_sub, rayQuad_zero, rayQuad_smul, rayQuad_one]
      dsimp only [R]
      ring
    have hd := unitSliceNormal_nonPulse_dominance R c D P hR hP
    change l ≤ 0 ∧ -R - c / 2 ≤ (3 / 5 : ℝ) * (-l) at hd
    rw [hlform, hqform]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hd.1 hn, by
      have hm := mul_le_mul_of_nonneg_right hd.2 hn
      nlinarith⟩
  · have hj := collarWarp_tail_jets (lt_of_not_ge ht)
    have hc : c = 1 := by
      dsimp only [c]
      simp [cTrace, bRatio, aRatio, hj.1, hj.2.1, hj.2.2]
    have hD : D = 4 := by
      dsimp only [D]
      norm_num [youngD, etaTrace, spatialTrace, aRatio, bRatio,
        hj.1, hj.2.1, hj.2.2]
    have hl : l ≤ -2 := by
      have hnon : 0 ≤ (16 : ℝ) / P := div_nonneg (by norm_num) hP.le
      dsimp only [l]
      rw [hc, hD]
      calc
        _ = -2 - 16 / P := by ring
        _ ≤ -2 := by linarith
    have hq :
        rayQuad (qStar collarWarp collarWarp_contDiff
          (fun s => (collarWarp_bounds s).1) t) x y ≤
          (3 / 10 : ℝ) * (x ^ 2 + y ^ 2) := by
      rw [qStar, rayQuad_sub, rayQuad_smul, rayQuad_smul, rayQuad_one, hj.1]
      change 1 ^ 2 * rayQuad (targetK _) x y - c / 2 * (x ^ 2 + y ^ 2) ≤ _
      rw [hc]
      linarith [ray_target_bound
        (nullAffineClock collarWarp collarWarp_contDiff
          (fun s => (collarWarp_bounds s).1) t) x y]
    rw [hlform]
    refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hn, ?_⟩
    have hlN := mul_le_mul_of_nonneg_right hl hn
    nlinarith

theorem normalRay_controls_dominance (t x y : ℝ) :
    rayQuad (L t) x y ≤ 0 ∧
      rayQuad (Q t) x y ≤ (3 / 5 : ℝ) * (-rayQuad (L t) x y) := by
  have hd := ray_star_dominance t x y
  have hb := (blend_bounds t).1
  change rayQuad (blend t • lStar collarWarp collarWarp_contDiff
    (fun s => (collarWarp_bounds s).1) t) x y ≤ 0 ∧
    rayQuad (blend t • qStar collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t) x y ≤
    (3 / 5 : ℝ) * (-rayQuad (blend t • lStar collarWarp collarWarp_contDiff
      (fun s => (collarWarp_bounds s).1) t) x y)
  simp only [rayQuad_smul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hb hd.1, by
    have hm := mul_le_mul_of_nonneg_left hd.2 hb
    nlinarith⟩

private theorem ray_amplitude_as_quad (a : ℝ → ℝ)
    (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (z : E4) :
    quadraticAmplitude a K z =
      spatialCoefficient a z * rayQuad (K (cosmicTime z)) (z 2) (z 3) := by
  simp only [quadraticAmplitude, transverseQuadraticTerm, transverseCoefficient,
    transverseCoordinate_zero_apply, transverseCoordinate_one_apply, rayQuad]
  ring

theorem normalRay_actual_amplitude_dominance {z : E4} (hz : z ∈ RadialWarp.domain) :
    Tube.cutoff collarWarp Q L z * quadraticAmplitude collarWarp L z ≤ 0 ∧
    Tube.cutoff collarWarp Q L z * quadraticAmplitude collarWarp Q z ≤
      (3 / 5 : ℝ) *
        (-(Tube.cutoff collarWarp Q L z * quadraticAmplitude collarWarp L z)) := by
  have hd := normalRay_controls_dominance (cosmicTime z) (z 2) (z 3)
  have hs : 0 ≤ spatialCoefficient collarWarp z :=
    div_nonneg (sq_nonneg _) hz.le
  have hχ := (Tube.cutoff_bounds collarWarp Q L z).1
  rw [ray_amplitude_as_quad, ray_amplitude_as_quad]
  have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχ hs) hd.1
  have h2 := mul_le_mul_of_nonneg_left hd.2 (mul_nonneg hχ hs)
  constructor <;> nlinarith

/-! The old bound |A+B| is insufficient. Here the separate sum is proved. -/

theorem normalRay_cutoff_individual_abs_bound
    (a : ℝ → ℝ) (J K : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {z : E4} (hz : z ∈ RadialWarp.domain) :
    |Tube.cutoff a J K z * quadraticAmplitude a J z| +
      |Tube.cutoff a J K z * quadraticAmplitude a K z| ≤ 2 / 25 := by
  by_cases hc : Tube.cutoff a J K z = 0
  · norm_num [hc]
  have hχ := Tube.cutoff_bounds a J K z
  have hratio := Tube.cutoff_ne_zero_ratio_lt a J K hc
  have hs := Tube.absEnergy_nonneg J K (cosmicTime z)
  have hx := sq_nonneg (a (cosmicTime z))
  calc
    _ = Tube.cutoff a J K z *
        (|quadraticAmplitude a J z| + |quadraticAmplitude a K z|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hχ.1]
      ring
    _ ≤ |quadraticAmplitude a J z| + |quadraticAmplitude a K z| := by
      nlinarith [abs_nonneg (quadraticAmplitude a J z),
        abs_nonneg (quadraticAmplitude a K z)]
    _ ≤ a (cosmicTime z) ^ 2 * Tube.ratio z *
        Tube.absEnergy J K (cosmicTime z) := by
      have h := add_le_add (Tube.quadraticAmplitude_abs_le a J hz)
        (Tube.quadraticAmplitude_abs_le a K hz)
      simpa only [Tube.absEnergy, mul_add] using h
    _ ≤ a (cosmicTime z) ^ 2 * Tube.rhoSquare a J K z *
        Tube.absEnergy J K (cosmicTime z) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio.le hx) hs
    _ ≤ a (cosmicTime z) ^ 2 * Tube.rhoSquare a J K z *
        (8 + Tube.energy J K (cosmicTime z)) :=
      mul_le_mul_of_nonneg_left (Tube.absEnergy_le J K (cosmicTime z))
        (mul_nonneg hx (Tube.rhoSquare_pos a J K z).le)
    _ ≤ 2 / 25 := Tube.rho_weight_bound a J K z

/-! Actual full-domain metric bound; then restriction leaves the form unchanged. -/

private theorem ray_background_clock_bound (a : ℝ → ℝ)
    (hp : ∀ t, 0 < a t) {z : E4} (hz : z ∈ RadialWarp.domain) (V : E4) :
    -(radialU z V) ^ 2 ≤ g a z V V := by
  let W := V - radialU z V • timeVector z
  have hperp : g a z (timeVector z) W = 0 := by
    dsimp only [W]
    simp only [map_sub, map_smul, g_radial_left a z hz V,
      g_time_time a z hz, radialU, smul_eq_mul]
    ring
  have hW : 0 ≤ g a z W W := by
    by_cases hzero : W = 0
    · simp [hzero]
    · exact (g_pos_of_perp_radial a z hz (hp _) W hperp hzero).le
  have hid : g a z W W = g a z V V + radialU z V ^ 2 := by
    dsimp only [W]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      g_time_time a z hz]
    rw [g_symm a z V (timeVector z), g_radial_left a z hz V]
    unfold radialU
    ring
  linarith

theorem normalRay_actual_metric_clock_bound
    {z : E4} (hz : z ∈ RadialWarp.domain) (V : E4) :
    -(radialU z V) ^ 2 ≤ metric.g z V V := by
  change -(radialU z V) ^ 2 ≤ Tube.metricField collarWarp Q L z V V
  by_cases hW : z ∈ angularDomain
  · let b0 := g collarWarp z
    let T := timeVector z
    let S := angularSpaceVector collarWarp z
    let A := Tube.cutoff collarWarp Q L z * quadraticAmplitude collarWarp Q z
    let B := Tube.cutoff collarWarp Q L z * quadraticAmplitude collarWarp L z
    let u := DoubleNullUpdate.timeCoordinate b0 T V
    let v := DoubleNullUpdate.spaceCoordinate b0 S V
    let W := DoubleNullUpdate.residual b0 T S V
    have hu : u = radialU z V := by
      dsimp only [u, DoubleNullUpdate.timeCoordinate, b0, T]
      rw [g_radial_left collarWarp z hz V]
      simp only [neg_neg, radialU]
    have hTT : b0 T T = -1 := g_time_time collarWarp z hz
    have hSS : b0 S S = 1 :=
      angularSpaceVector_unit collarWarp hW (collarWarp_pos _).ne'
    have hTS : b0 T S = 0 := angularSpaceVector_perp_time collarWarp hz
    have hres : b0 W W = b0 V V + u ^ 2 - v ^ 2 :=
      DoubleNullUpdate.residual_norm (g_symm collarWarp z) hTT hSS hTS V
    have hr : 0 ≤ b0 W W :=
      DoubleNullUpdate.residual_nonneg
        (isLorentzian_g collarWarp z hz (collarWarp_pos _)) hTT hTS V
    have hdom := normalRay_actual_amplitude_dominance hz
    have hamp := normalRay_cutoff_individual_abs_bound collarWarp Q L hz
    have hd := unitSliceNormal_doubleNull_clock_bound A B u v (b0 W W)
      hdom.1 hdom.2 hamp hr
    rw [Tube.metricField_eq_updated collarWarp Q L hW (collarWarp_pos _).ne',
      DoubleNullUpdate.updated_apply]
    change -(radialU z V) ^ 2 ≤ b0 V V -
      A / 2 * (u + v) * (u + v) - B / 2 * (u - v) * (u - v)
    rw [← hu]
    nlinarith [hres]
  · rw [Tube.metricField_eq_g_of_not_angular collarWarp Q L hz hW]
    exact ray_background_clock_bound collarWarp collarWarp_pos hz V

namespace Gate
attribute [local instance] gateCarrier_nonempty

theorem normalRay_gate_metric_clock_bound (ε : ℝ) (x : GateCarrier ε) (V : E4) :
    -(radialU (x : E4) V) ^ 2 ≤ (gateMetric ε).g (x : E4) V V := by
  change -(radialU (x : E4) V) ^ 2 ≤ metric.g (x : E4) V V
  exact normalRay_actual_metric_clock_bound (carrierSet_subset_good ε x.property).1 V

/-! Length of each actual C1 causal piece. -/

theorem normalRay_gate_piece_length_bound
    (ε : ℝ) {σ : ℝ → GateCarrier ε} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece (gateSpacetime ε).CCone σ a b) :
    (gateSpacetime ε).properTime σ a b ≤
      cosmicTime (σ b : E4) - cosmicTime (σ a : E4) := by
  let S := gateSpacetime ε
  let c : ℝ → E4 := fun s => (σ s : E4)
  let U : ℝ → ℝ := fun t => radialU (c t) (deriv c t)
  have hcoord : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 c t := by
    intro t ht
    have hc := (h.c1 t ht).2
    have heq : (fun s => chartAt E4 (σ t) (σ s)) = c := by
      funext s
      exact OpenMetric.chartAt_apply _ _ _
    rwa [heq] at hc
  have hd : ∀ t ∈ Icc a b, HasDerivAt c (deriv c t) t :=
    fun t ht => ((hcoord t ht).differentiableAt (by norm_num)).hasDerivAt
  have hdomain : ∀ t, c t ∈ RadialWarp.domain :=
    fun t => (carrierSet_subset_good ε (σ t).property).1
  have hdc : ∀ t ∈ Icc a b, HasDerivAt (fun s => cosmicTime (c s)) (U t) t :=
    fun t ht => cosmicTime_hasDerivAt_comp (hd t ht) (hdomain t)
  have hUc : ContinuousOn U (Icc a b) := by
    intro t ht
    have hc := (hcoord t ht).continuousAt
    have hder : ContinuousAt (deriv c) t :=
      ((hcoord t ht).continuousAt_fderiv (by norm_num)).clm_apply
        (continuousAt_const (y := (1 : ℝ)))
    have hnum : ContinuousAt (fun s => edot (c s) (deriv c s)) t := by
      have hdot : Continuous (fun z : E4 × E4 => edot z.1 z.2) := by
        unfold edot
        fun_prop
      exact hdot.continuousAt.comp (hc.prodMk hder)
    have hden := radiusSquare_contDiff.continuous.continuousAt.comp hc
    exact (hnum.div hden (ne_of_gt (hdomain t))).continuousWithinAt
  have hU : IntervalIntegrable U volume a b :=
    hUc.intervalIntegrable_of_Icc h.lt.le
  have hpt : ∀ t ∈ Icc a b, S.ptInt σ t ≤ U t := by
    intro t ht
    have hc := h.cone t ht
    have hvel : vel (E := E4) σ t = deriv c t := rfl
    have hcausal : metric.g (c t) (deriv c t) (deriv c t) ≤ 0 := by
      have hca := hc.2.1
      change (gateMetric ε).g (σ t : E4)
        (vel (E := E4) σ t) (vel (E := E4) σ t) ≤ 0 at hca
      exact hca
    have hf : 0 < U t := by
      apply (Tube.metricField_future_iff collarWarp collarWarp_pos Q L
        (hdomain t) (by simpa only [hvel] using hc.1) hcausal).mp
      exact hc.2.2
    have hg := normalRay_gate_metric_clock_bound ε (σ t) (deriv c t)
    change -(U t) ^ 2 ≤ S.gA σ (vel σ) (vel σ) t at hg
    change Real.sqrt (-S.gA σ (vel σ) (vel σ) t) ≤ U t
    apply (Real.sqrt_le_left hf.le).2
    linarith
  calc
    S.properTime σ a b = ∫ t in a..b, S.ptInt σ t := rfl
    _ ≤ ∫ t in a..b, U t :=
      intervalIntegral.integral_mono_on h.lt.le
        ((h.continuousOn_ptInt S).intervalIntegrable_of_Icc h.lt.le) hU hpt
    _ = cosmicTime (c b) - cosmicTime (c a) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hU
      intro t ht
      rw [uIcc_of_le h.lt.le] at ht
      exact hdc t ht

theorem normalRay_gate_causal_length_bound
    (ε : ℝ) {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hc : (gateSpacetime ε).IsCausalCurve c a b) :
    (gateSpacetime ε).properTime c a b ≤
      cosmicTime (c b : E4) - cosmicTime (c a : E4) := by
  induction hc with
  | @piece a b σ hσ heq =>
    rw [(gateSpacetime ε).properTime_congr hσ.lt.le heq,
      heq (left_mem_Icc.mpr hσ.lt.le), heq (right_mem_Icc.mpr hσ.lt.le)]
    exact normalRay_gate_piece_length_bound ε hσ
  | @trans a b d h1 h2 ih1 ih2 =>
    rw [(gateSpacetime ε).pw_properTime_add h1 h2]
    linarith

/-! The already constructed same-gate normal attains the bound at every time. -/

theorem positiveNormalHalf_clock (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ positiveNormalDomain) :
    cosmicTime (positiveNormalHalf ε hε s : E4) = s := by
  change cosmicTime (positiveNormalStored s) = s
  rw [positiveNormalStored_eq hs, positiveNormalRaw_cosmicTime]

theorem positiveNormalHalf_properTime (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) :
    (gateSpacetime ε).properTime (positiveNormalHalf ε hε) 0 s = s := by
  have hsub : Icc (0 : ℝ) s ⊆ positiveNormalDomain := by
    intro t ht
    change -normalEta < t
    linarith [normalEta_pos, ht.1]
  rw [(positiveNormalHalf_geodesic ε hε).properTime_eq
    (gateSpacetime ε) hs hsub,
    positiveNormalHalf_unit ε hε positiveNormalDomain_zero]
  simp

theorem positiveNormalHalf_segment_causal (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 < s) :
    (gateSpacetime ε).IsCausalCurve (positiveNormalHalf ε hε) 0 s := by
  have hsub : Icc (0 : ℝ) s ⊆ positiveNormalDomain := by
    intro t ht
    change -normalEta < t
    linarith [normalEta_pos, ht.1]
  exact (positiveNormalHalf_geodesic ε hε).isCausalCurve (gateSpacetime ε) hs
    hsub (fun t ht => (positiveNormalHalf_tCone ε hε (hsub ht)).cCone (gateSpacetime ε))

/-- Literal global maximizing property for the standard finite PW causal
competitor class: competitors may start ANYWHERE on the whole actual S3.
This is stronger than maximizing only among curves from the chosen basepoint. -/
theorem positiveNormalHalf_S_ray_maximizes
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s)
    {c : ℝ → GateCarrier ε} {a b : ℝ}
    (hc : (gateSpacetime ε).IsCausalCurve c a b)
    (hstart : c a ∈ (gateEmbeddedUnitSlice ε).carrier)
    (hend : c b = positiveNormalHalf ε hε s) :
    (gateSpacetime ε).properTime c a b ≤
      (gateSpacetime ε).properTime (positiveNormalHalf ε hε) 0 s := by
  have hzero : cosmicTime (c a : E4) = 0 := by
    change radiusSquare (c a : E4) = 1 at hstart
    simp [cosmicTime, hstart]
  have hI : s ∈ positiveNormalDomain := by
    change -normalEta < s
    linarith [normalEta_pos]
  have hbound := normalRay_gate_causal_length_bound ε hc
  rw [hend, positiveNormalHalf_clock ε hε hI, hzero, sub_zero] at hbound
  rw [positiveNormalHalf_properTime ε hε hs]
  exact hbound

/-- The usual distance-from-S supremum is attained and equals proper time.
This is expressed through the EXISTING actual CausLen relation, including
its reflexive zero-length case; no new abstract distance witness is supplied. -/
theorem positiveNormalHalf_S_distance (ε : ℝ) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) :
    sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
      (gateSpacetime ε).CausLen x (positiveNormalHalf ε hε s) l} = s := by
  let A : Set ℝ := {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice ε).carrier,
    (gateSpacetime ε).CausLen x (positiveNormalHalf ε hε s) l}
  have hbound : ∀ l ∈ A, l ≤ s := by
    intro l hl
    obtain ⟨x, hx, hconn⟩ := hl
    rcases hconn with ⟨_, rfl⟩ | ⟨c, a, b, hc, hca, hcb, hlen⟩
    · exact hs
    · have hstart : c a ∈ (gateEmbeddedUnitSlice ε).carrier := by
        rw [hca]
        exact hx
      have hb := positiveNormalHalf_S_ray_maximizes ε hε hs hc hstart hcb
      rw [hlen, positiveNormalHalf_properTime ε hε hs] at hb
      exact hb
  have hmem : s ∈ A := by
    rcases eq_or_lt_of_le hs with heq | hpos
    · subst s
      exact ⟨positiveNormalHalf ε hε 0, positiveNormalHalf_initial_mem ε hε,
        LorentzSpacetime.CausLen.refl _⟩
    · exact ⟨positiveNormalHalf ε hε 0, positiveNormalHalf_initial_mem ε hε,
        Or.inr ⟨positiveNormalHalf ε hε, 0, s,
          positiveNormalHalf_segment_causal ε hε hpos, rfl, rfl,
          positiveNormalHalf_properTime ε hε hs⟩⟩
  change sSup A = s
  exact le_antisymm (csSup_le ⟨s, hmem⟩ hbound)
    (le_csSup ⟨s, hbound⟩ hmem)

/-- Same S3, same G2 Gate, all future parameter times legal, actual radial
unit normal, genuine geodesic, and the full maximizing assertion above.
This package is a conjunction of proved properties, not a supplied witness. -/
theorem g2_positiveNormalHalf_future_complete_S_ray :
    let ε := G2Strict.radius
    let γ := positiveNormalHalf ε G2Strict.radius_pos
    (gateSpacetime ε).IsSpacetimeGeodesic γ positiveNormalDomain ∧
    γ 0 ∈ (gateEmbeddedUnitSlice ε).carrier ∧
    (∀ s ≥ 0, s ∈ positiveNormalDomain ∧
      (gateSpacetime ε).gA γ (vel γ) (vel γ) s = -1 ∧
      (gateSpacetime ε).TCone (γ s) (vel γ s)) ∧
    (∀ s ≥ 0, ∀ (c : ℝ → GateCarrier ε) (a b : ℝ),
      (gateSpacetime ε).IsCausalCurve c a b →
      c a ∈ (gateEmbeddedUnitSlice ε).carrier →
      c b = γ s →
      (gateSpacetime ε).properTime c a b ≤
        (gateSpacetime ε).properTime γ 0 s) := by
  dsimp only
  refine ⟨positiveNormalHalf_geodesic _ _, positiveNormalHalf_initial_mem _ _, ?_, ?_⟩
  · intro s hs
    have hI : s ∈ positiveNormalDomain := by
      change -normalEta < s
      linarith [normalEta_pos]
    exact ⟨hI, positiveNormalHalf_unit _ _ hI, positiveNormalHalf_tCone _ _ hI⟩
  · intro s hs c a b hc hstart hend
    exact positiveNormalHalf_S_ray_maximizes _ _ hs hc hstart hend

/-- The SAME actual maximal G/D inherits the complete future S-ray property.
No identification of its left endpoint, or D with the real line, is made. -/
theorem positiveNormalHalf_actual_maximal_S_ray (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : ℝ → GateCarrier ε) (D : Set ℝ),
      (gateSpacetime ε).toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧
      EqOn (positiveNormalHalf ε hε) G positiveNormalDomain ∧
      G 0 ∈ (gateEmbeddedUnitSlice ε).carrier ∧
      (∀ s ≥ 0, s ∈ D ∧
        (gateSpacetime ε).gA G (vel G) (vel G) s = -1 ∧
        (gateSpacetime ε).properTime G 0 s = s) ∧
      (∀ s ≥ 0, ∀ (c : ℝ → GateCarrier ε) (a b : ℝ),
        (gateSpacetime ε).IsCausalCurve c a b →
        c a ∈ (gateEmbeddedUnitSlice ε).carrier →
        c b = G s →
        (gateSpacetime ε).properTime c a b ≤
          (gateSpacetime ε).properTime G 0 s) ∧
      (∀ s ∈ D, (gateSpacetime ε).toC2.C2ConeAt
        (G s) (vel (E := E4) G s)) ∧
      (∀ V : E4, edot (G 0 : E4) V = 0 →
        ((gateSpacetime ε).met (G 0)).g (chartAt E4 (G 0) (G 0))
          (vel (E := E4) G 0) V = 0) := by
  obtain ⟨G, D, hmax, hsub, heq, hfutureD, hcausal⟩ :=
    positiveNormalHalf_actual_maximal ε hε
  have hI : ∀ s : ℝ, 0 ≤ s → s ∈ positiveNormalDomain := by
    intro s hs
    change -normalEta < s
    linarith [normalEta_pos]
  have hvel : ∀ s ∈ positiveNormalDomain,
      vel (E := E4) (positiveNormalHalf ε hε) s = vel G s := by
    intro s hs
    exact vel_congr (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs) heq)
  have hlen : ∀ s ≥ 0, (gateSpacetime ε).properTime G 0 s = s := by
    intro s hs
    rw [(gateSpacetime ε).properTime_congr hs
      (fun t ht => (heq (hI t ht.1)).symm),
      positiveNormalHalf_properTime ε hε hs]
  refine ⟨G, D, hmax, hsub, heq, ?_, ?_, ?_, hcausal, ?_⟩
  · rw [← heq positiveNormalDomain_zero]
    exact positiveNormalHalf_initial_mem ε hε
  · intro s hs
    refine ⟨hfutureD s hs, ?_, hlen s hs⟩
    change ((gateSpacetime ε).met (G s)).g (chartAt E4 (G s) (G s))
      (vel (E := E4) G s) (vel (E := E4) G s) = -1
    rw [← heq (hI s hs), ← hvel s (hI s hs)]
    exact positiveNormalHalf_unit ε hε (hI s hs)
  · intro s hs c a b hc hstart hend
    have hend' : c b = positiveNormalHalf ε hε s :=
      hend.trans (heq (hI s hs)).symm
    have hbound := positiveNormalHalf_S_ray_maximizes ε hε hs hc hstart hend'
    rw [positiveNormalHalf_properTime ε hε hs] at hbound
    rw [hlen s hs]
    exact hbound
  · intro V hV
    have hV' : edot (positiveNormalHalf ε hε 0 : E4) V = 0 := by
      rwa [heq positiveNormalDomain_zero]
    rw [← heq positiveNormalDomain_zero, ← hvel 0 positiveNormalDomain_zero]
    exact positiveNormalHalf_initial_normal ε hε V hV'

theorem g2_positiveNormalHalf_actual_maximal_S_ray :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧
      EqOn (positiveNormalHalf G2Strict.radius G2Strict.radius_pos) G positiveNormalDomain ∧
      G 0 ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier ∧
      (∀ s ≥ 0, s ∈ D ∧
        G2Strict.spacetime.gA G (vel G) (vel G) s = -1 ∧
        G2Strict.spacetime.properTime G 0 s = s) ∧
      (∀ s ≥ 0, ∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ),
        G2Strict.spacetime.IsCausalCurve c a b →
        c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier →
        c b = G s →
        G2Strict.spacetime.properTime c a b ≤
          G2Strict.spacetime.properTime G 0 s) ∧
      (∀ s ∈ D, G2Strict.spacetime.toC2.C2ConeAt
        (G s) (vel (E := E4) G s)) ∧
      (∀ V : E4, edot (G 0 : E4) V = 0 →
        (G2Strict.spacetime.met (G 0)).g (chartAt E4 (G 0) (G 0))
          (vel (E := E4) G 0) V = 0) :=
  positiveNormalHalf_actual_maximal_S_ray G2Strict.radius G2Strict.radius_pos

end Gate
end SingularityLab.Geometry.RadialWarp.ControlledTube
