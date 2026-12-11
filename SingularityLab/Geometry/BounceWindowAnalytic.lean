import SingularityLab.Geometry.CosmicFlrwMetric

/-!
# A concrete round-bounce window metric and analytic candidate decisions

The displayed metric is an actual smooth Lorentz metric on its explicit open coordinate domain.
The scalar curvature-contraction formulas below are candidate formulas: equality with the Ricci
tensor constructed from this metric, conserved momentum for its geodesics, and the spacetime
restriction bridge are separate obligations.  No general-B witness is asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot sdot_self_nonneg sp sp_apply)
open PlaneWave (cf cf_apply)

noncomputable def windowTime : ℝ := 1 / 10
noncomputable def capHeight : ℝ := 99 / 1000
def chosenMomentum : ℝ := 16

/-- The spatial square is the sum of three coordinate squares, not the ambient function norm. -/
def spatialSquare (z : E4) : ℝ := sdot z z

theorem spatialSquare_nonneg (z : E4) : 0 ≤ spatialSquare z := sdot_self_nonneg z

/-- A height coordinate of the round spatial metric in stereographic coordinates. -/
noncomputable def spatialHeight (z : E4) : ℝ := 2 * z 1 / (1 + spatialSquare z)

/-- The explicit window domain: only strict spatial caps remain on the two indicated slices. -/
def windowDomain : Set E4 :=
  {z | (z 0 ≠ -windowTime ∨ spatialHeight z < -capHeight) ∧
    (z 0 ≠ windowTime ∨ capHeight < spatialHeight z)}

theorem contDiff_spatialHeight : ContDiff ℝ (⊤ : ℕ∞) spatialHeight := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => 2 * z 1) := by fun_prop
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => 1 + spatialSquare z) := by
    unfold spatialSquare sdot
    fun_prop
  exact hn.div hd (fun z => ne_of_gt (by linarith [spatialSquare_nonneg z]))

theorem isOpen_windowDomain : IsOpen windowDomain := by
  exact ((isOpen_ne_fun (continuous_apply 0) continuous_const).union
    (isOpen_lt contDiff_spatialHeight.continuous continuous_const)).inter
      ((isOpen_ne_fun (continuous_apply 0) continuous_const).union
        (isOpen_lt continuous_const contDiff_spatialHeight.continuous))

/-- The positive spatial coefficient of `-dt² + 4(1+t²)/(1+|x|²)² dx²`. -/
noncomputable def spatialCoefficient (z : E4) : ℝ :=
  4 * (1 + z 0 ^ 2) / (1 + spatialSquare z) ^ 2

theorem spatialCoefficient_pos (z : E4) : 0 < spatialCoefficient z := by
  have hd : 0 < 1 + spatialSquare z := by linarith [spatialSquare_nonneg z]
  unfold spatialCoefficient
  positivity

/-- The actual bilinear metric field of the candidate. -/
noncomputable def g (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  -cf 0 0 + spatialCoefficient z • sp

theorem g_apply (z V W : E4) :
    g z V W = -(V 0 * W 0) + spatialCoefficient z * sdot V W := by
  simp only [g, add_apply, neg_apply, smul_apply, cf_apply, sp_apply, smul_eq_mul]

theorem g_symm (z : E4) : IsSymmForm (g z) := by
  intro V W
  rw [g_apply, g_apply]
  simp only [sdot]
  ring

theorem isLorentzian_g (z : E4) : IsLorentzian (g z) := by
  refine ⟨g_symm z, ev 0, ?_, fun w hw hw0 => ?_⟩
  · rw [g_apply]
    simp [ev, sdot]
  · rw [g_apply] at hw ⊢
    have h0 : w 0 = 0 := by simpa [ev, sdot] using hw
    have hpos : 0 < sdot w w := by
      rcases (sdot_self_nonneg w).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hw0
        simp only [sdot] at h
        have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        have h3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
        ext i
        fin_cases i <;> simp [h0, h1, h2, h3]
    rw [h0]
    simpa using mul_pos (spatialCoefficient_pos z) hpos

theorem contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => 4 * (1 + z 0 ^ 2)) := by fun_prop
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z : E4 => (1 + spatialSquare z) ^ 2) := by
    unfold spatialSquare sdot
    fun_prop
  have hc : ContDiff ℝ (⊤ : ℕ∞) spatialCoefficient :=
    hn.div hd (fun z => pow_ne_zero 2 (ne_of_gt (by linarith [spatialSquare_nonneg z])))
  exact contDiff_const.add (hc.smul contDiff_const)

/-- A concrete smooth Lorentz metric, with connection and Ricci constructed by the library.
No proposed curvature formula is a structure field. -/
noncomputable def metric : LorentzMetric E4 where
  U := windowDomain
  isOpen_U := isOpen_windowDomain
  g := g
  smooth := contDiff_g.contDiffOn
  lorentz := fun z _ => isLorentzian_g z

theorem g_time_time (z : E4) : metric.g z (ev 0) (ev 0) = -1 := by
  change g z (ev 0) (ev 0) = -1
  rw [g_apply]
  simp [ev, sdot]

/-- Proposed unit-timelike Ricci contraction after the geodesic/momentum bridge is proved. -/
noncomputable def rTL (p t : ℝ) : ℝ :=
  -3 / (1 + t ^ 2) ^ 2 + 4 * p ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3

/-- Proposed null Ricci contraction for conserved null momentum `q`. -/
noncomputable def rNull (q t : ℝ) : ℝ := 4 * q ^ 2 * t ^ 2 / (1 + t ^ 2) ^ 3

/-- Proposed proper-affine density `ds/dt` for a unit-timelike momentum `p`. -/
noncomputable def timelikeAffineDensity (p t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) / Real.sqrt (1 + t ^ 2 + p ^ 2)

/-- Proposed null affine density `dλ/dt` for positive conserved null momentum. -/
noncomputable def nullAffineDensity (q t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2) / q

/-- Spatial round-metric speed per cosmic time in the candidate momentum equations. -/
noncomputable def candidateSpeed (p t : ℝ) : ℝ :=
  p / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + p ^ 2))

theorem rTL_at_zero (p : ℝ) : rTL p 0 = -3 := by norm_num [rTL]

theorem rNull_nonneg (q t : ℝ) : 0 ≤ rNull q t := by
  unfold rNull
  positivity

private theorem speedDenominator_pos (p t : ℝ) :
    0 < Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + p ^ 2) := by
  apply mul_pos <;> apply Real.sqrt_pos.mpr <;> positivity

private theorem speedDenominator_sq (p t : ℝ) :
    (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + p ^ 2)) ^ 2 =
      (1 + t ^ 2) * (1 + t ^ 2 + p ^ 2) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- Decisive low-momentum gate: throughout the whole real cosmic-time axis, the spatial
speed of any candidate unit-timelike line with `0≤p≤4` is below the fixed window slope. -/
theorem candidateSpeed_le_window_slope {p : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 4) (t : ℝ) :
    candidateSpeed p t ≤ (49 : ℝ) / 50 := by
  have hden := speedDenominator_pos p t
  have hsq := speedDenominator_sq p t
  have hp2 : p ^ 2 ≤ 16 := by nlinarith
  have hprod : 1 + p ^ 2 ≤ (1 + t ^ 2) * (1 + t ^ 2 + p ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg p)]
  unfold candidateSpeed
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem candidateSpeed_le_one {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    candidateSpeed p t ≤ 1 := by
  have hden := speedDenominator_pos p t
  have hsq := speedDenominator_sq p t
  have hprod : p ^ 2 ≤ (1 + t ^ 2) * (1 + t ^ 2 + p ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg p)]
  unfold candidateSpeed
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem continuous_candidateSpeed (p : ℝ) : Continuous (candidateSpeed p) := by
  have hA : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2)) := by fun_prop
  have hB : Continuous (fun t : ℝ => Real.sqrt (1 + t ^ 2 + p ^ 2)) := by fun_prop
  exact continuous_const.div (hA.mul hB) (fun t => ne_of_gt (speedDenominator_pos p t))

/-- The proposed positive timelike witness momentum crosses each cap with a rational margin. -/
theorem candidateSpeed16_lower {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ windowTime) :
    (124 : ℝ) / 125 ≤ candidateSpeed 16 t := by
  have ht2 : t ^ 2 ≤ (1 : ℝ) / 100 := by norm_num [windowTime] at htT; nlinarith
  have ht4 := mul_self_le_mul_self (sq_nonneg t) ht2
  have hden := speedDenominator_pos 16 t
  have hsq := speedDenominator_sq 16 t
  have hsqupper : (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + 16 ^ 2)) ^ 2 <
      ((403 : ℝ) / 25) ^ 2 := by
    rw [hsq]
    nlinarith
  have hupper : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2 + 16 ^ 2) <
      (403 : ℝ) / 25 := (sq_lt_sq₀ hden.le (by norm_num)).mp hsqupper
  unfold candidateSpeed
  apply (le_div_iff₀ hden).mpr
  nlinarith

/-- Candidate angle as an actual scalar integral, before its geodesic realization is proved. -/
noncomputable def candidateAngle (p t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, candidateSpeed p u

theorem candidateAngle16_bounds :
    (62 : ℝ) / 625 ≤ candidateAngle 16 windowTime ∧
      candidateAngle 16 windowTime ≤ (1 : ℝ) / 10 := by
  have hT : (0 : ℝ) ≤ windowTime := by norm_num [windowTime]
  have hInt : IntervalIntegrable (candidateSpeed 16) MeasureTheory.volume 0 windowTime :=
    (continuous_candidateSpeed 16).intervalIntegrable 0 windowTime
  constructor
  · calc
      (62 : ℝ) / 625 = ∫ _u in (0 : ℝ)..windowTime, (124 : ℝ) / 125 := by
        norm_num [windowTime]
      _ ≤ candidateAngle 16 windowTime :=
        intervalIntegral.integral_mono_on hT intervalIntegrable_const hInt
          (fun _u hu => candidateSpeed16_lower hu.1 hu.2)
  · calc
      candidateAngle 16 windowTime ≤ ∫ _u in (0 : ℝ)..windowTime, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT hInt intervalIntegrable_const
          (fun u _ => candidateSpeed_le_one (by norm_num) u)
      _ = (1 : ℝ) / 10 := by norm_num [windowTime]

theorem candidateAngle16_crosses_positive_cap :
    capHeight < Real.sin (candidateAngle 16 windowTime) := by
  obtain ⟨hlo, hhi⟩ := candidateAngle16_bounds
  have hzero : 0 ≤ candidateAngle 16 windowTime := by linarith
  have hcube := pow_le_pow_left₀ hzero hhi 3
  have hsin := Real.sin_ge_sub_cube hzero
  norm_num [capHeight] at *
  linarith

/-- A clock whose actual derivative is at least one attains every real clock value. -/
theorem clock_surjective_of_deriv_ge_one {τ τ' : ℝ → ℝ}
    (hτ : ∀ s : ℝ, HasDerivAt τ (τ' s) s) (hτ' : ∀ s : ℝ, 1 ≤ τ' s) :
    Function.Surjective τ := by
  have hd : Differentiable ℝ τ := fun s => (hτ s).differentiableAt
  have hgrowth : ∀ {a b : ℝ}, a ≤ b → b - a ≤ τ b - τ a := by
    intro a b hab
    have h := mul_sub_le_image_sub_of_le_deriv hd
      (fun s => by rw [(hτ s).deriv]; exact hτ' s) hab
    linarith
  intro y
  let a := min 0 (y - τ 0 - 1)
  let b := max 0 (y - τ 0 + 1)
  have ha : a ≤ 0 := min_le_left _ _
  have ha' : a ≤ y - τ 0 - 1 := min_le_right _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hb' : y - τ 0 + 1 ≤ b := le_max_right _ _
  have hleft : τ a ≤ y := by linarith [hgrowth ha]
  have hright : y ≤ τ b := by linarith [hgrowth hb]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (ha.trans hb) hd.continuous.continuousOn
    ⟨hleft, hright⟩
  exact ⟨s, hs⟩

/-- The two actual derivative bounds and the two strict window inequalities exclude every
low-momentum trace.  This is an analytic statement about functions; the metric/geodesic bridge
must still prove these derivative equations for actual complete timelike geodesics. -/
theorem no_low_momentum_two_window_trace {p : ℝ} (hp : 0 ≤ p) (hp4 : p ≤ 4)
    {Q Q' τ τ' : ℝ → ℝ}
    (hQ : ∀ s : ℝ, HasDerivAt Q (Q' s) s)
    (hτ : ∀ s : ℝ, HasDerivAt τ (τ' s) s) (hτ' : ∀ s : ℝ, 1 ≤ τ' s)
    (hbound : ∀ s : ℝ, Q' s ≤ candidateSpeed p (τ s) * τ' s)
    (hminus : ∀ s : ℝ, τ s = -windowTime → Q s < -capHeight)
    (hplus : ∀ s : ℝ, τ s = windowTime → capHeight < Q s) : False := by
  have hslope : ∀ s : ℝ, Q' s ≤ (49 : ℝ) / 50 * τ' s := by
    intro s
    exact (hbound s).trans (mul_le_mul_of_nonneg_right
      (candidateSpeed_le_window_slope hp hp4 (τ s)) (by linarith [hτ' s]))
  have hF : ∀ s : ℝ, HasDerivAt (fun u => Q u - (49 : ℝ) / 50 * τ u)
      (Q' s - (49 : ℝ) / 50 * τ' s) s :=
    fun s => (hQ s).sub ((hτ s).const_mul _)
  have hanti : Antitone (fun u => Q u - (49 : ℝ) / 50 * τ u) :=
    antitone_of_deriv_nonpos (fun s => (hF s).differentiableAt)
      (fun s => by rw [(hF s).deriv]; linarith [hslope s])
  obtain ⟨a, ha⟩ := clock_surjective_of_deriv_ge_one hτ hτ' (-windowTime)
  obtain ⟨b, hb⟩ := clock_surjective_of_deriv_ge_one hτ hτ' windowTime
  have hmono : StrictMono τ := strictMono_of_hasDerivAt_pos hτ (fun s => by linarith [hτ' s])
  have hab : a ≤ b := hmono.le_iff_le.mp (by rw [ha, hb]; norm_num [windowTime])
  have h := hanti hab
  change Q b - (49 : ℝ) / 50 * τ b ≤ Q a - (49 : ℝ) / 50 * τ a at h
  rw [ha, hb] at h
  have hm := hminus a ha
  have hp' := hplus b hb
  norm_num [windowTime, capHeight] at h hm hp'
  linarith

end SingularityLab.Geometry.BounceWindow
