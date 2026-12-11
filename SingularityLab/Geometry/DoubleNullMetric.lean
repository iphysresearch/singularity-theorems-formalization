import SingularityLab.Geometry.Lorentz
import SingularityLab.Geometry.CoframeSquareJets

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.DoubleNullUpdate
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def plus (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S : E) : E →L[ℝ] ℝ :=
  (Real.sqrt 2)⁻¹ • (-b0 T + b0 S)
noncomputable def minus (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S : E) : E →L[ℝ] ℝ :=
  (Real.sqrt 2)⁻¹ • (-b0 T - b0 S)
noncomputable def updated (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S : E) (A B : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  b0 - A • coframeSquare (plus b0 T S) - B • coframeSquare (minus b0 T S)
noncomputable def timeCoordinate (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T V : E) : ℝ := -b0 T V
noncomputable def spaceCoordinate (b0 : E →L[ℝ] E →L[ℝ] ℝ) (S V : E) : ℝ := b0 S V
noncomputable def residual (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S V : E) : E :=
  V - timeCoordinate b0 T V • T - spaceCoordinate b0 S V • S
noncomputable def positiveRemainder (b0 : E →L[ℝ] E →L[ℝ] ℝ)
    (T S : E) (A B : ℝ) (V : E) : ℝ :=
  b0 (residual b0 T S V) (residual b0 T S V) +
    (1 + (A + B) / 2) * timeCoordinate b0 T V ^ 2 +
    (1 - (A + B) / 2) * spaceCoordinate b0 S V ^ 2

private theorem inv_sqrt_two_pair :
    (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
  calc
    _ = ((Real.sqrt 2 : ℝ) * Real.sqrt 2)⁻¹ := by rw [mul_inv]
    _ = (2 : ℝ)⁻¹ := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
    _ = 1 / 2 := by norm_num

theorem plus_apply (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S V : E) :
    plus b0 T S V = (Real.sqrt 2)⁻¹ *
      (timeCoordinate b0 T V + spaceCoordinate b0 S V) := by
  simp [plus, timeCoordinate, spaceCoordinate, smul_eq_mul] <;> ring
theorem minus_apply (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S V : E) :
    minus b0 T S V = (Real.sqrt 2)⁻¹ *
      (timeCoordinate b0 T V - spaceCoordinate b0 S V) := by
  simp [minus, timeCoordinate, spaceCoordinate, smul_eq_mul] <;> ring

theorem plus_pair (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S V W : E) :
    plus b0 T S V * plus b0 T S W =
      (1 / 2 : ℝ) * (timeCoordinate b0 T V + spaceCoordinate b0 S V) *
        (timeCoordinate b0 T W + spaceCoordinate b0 S W) := by
  rw [plus_apply, plus_apply]
  calc
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        ((timeCoordinate b0 T V + spaceCoordinate b0 S V) *
          (timeCoordinate b0 T W + spaceCoordinate b0 S W)) := by ring
    _ = _ := by rw [inv_sqrt_two_pair]; ring

theorem minus_pair (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S V W : E) :
    minus b0 T S V * minus b0 T S W =
      (1 / 2 : ℝ) * (timeCoordinate b0 T V - spaceCoordinate b0 S V) *
        (timeCoordinate b0 T W - spaceCoordinate b0 S W) := by
  rw [minus_apply, minus_apply]
  calc
    _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        ((timeCoordinate b0 T V - spaceCoordinate b0 S V) *
          (timeCoordinate b0 T W - spaceCoordinate b0 S W)) := by ring
    _ = _ := by rw [inv_sqrt_two_pair]; ring

theorem updated_apply (b0 : E →L[ℝ] E →L[ℝ] ℝ) (T S : E) (A B : ℝ) (V W : E) :
    updated b0 T S A B V W = b0 V W -
      (A / 2) * (timeCoordinate b0 T V + spaceCoordinate b0 S V) *
        (timeCoordinate b0 T W + spaceCoordinate b0 S W) -
      (B / 2) * (timeCoordinate b0 T V - spaceCoordinate b0 S V) *
        (timeCoordinate b0 T W - spaceCoordinate b0 S W) := by
  simp only [updated, sub_apply, smul_apply, smul_eq_mul, coframeSquare_apply]
  rw [plus_pair, minus_pair]
  ring

variable {b0 : E →L[ℝ] E →L[ℝ] ℝ} {T S : E} {A B : ℝ}

theorem residual_perp_time (hTT : b0 T T = -1) (hTS : b0 T S = 0) (V : E) :
    b0 T (residual b0 T S V) = 0 := by
  simp [residual, timeCoordinate, spaceCoordinate, map_sub, map_smul, hTT, hTS, smul_eq_mul]

theorem residual_perp_space (hsym : IsSymmForm b0) (hSS : b0 S S = 1)
    (hTS : b0 T S = 0) (V : E) : b0 S (residual b0 T S V) = 0 := by
  have hST : b0 S T = 0 := by rw [hsym S T, hTS]
  simp [residual, timeCoordinate, spaceCoordinate, map_sub, map_smul, hSS, hST, smul_eq_mul]

theorem residual_decomposition (V : E) :
    V = timeCoordinate b0 T V • T + spaceCoordinate b0 S V • S + residual b0 T S V := by
  unfold residual
  abel

theorem residual_norm (hsym : IsSymmForm b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0) (V : E) :
    b0 (residual b0 T S V) (residual b0 T S V) =
      b0 V V + timeCoordinate b0 T V ^ 2 - spaceCoordinate b0 S V ^ 2 := by
  have hST : b0 S T = 0 := by rw [hsym S T, hTS]
  simp only [residual, timeCoordinate, spaceCoordinate, map_sub, map_smul,
    sub_apply, smul_apply, smul_eq_mul, hTT, hSS, hTS, hST]
  rw [hsym V T, hsym V S]
  ring

theorem residual_nonneg (hb0 : IsLorentzian b0) (hTT : b0 T T = -1)
    (hTS : b0 T S = 0) (V : E) :
    0 ≤ b0 (residual b0 T S V) (residual b0 T S V) := by
  by_cases hW : residual b0 T S V = 0
  · simp [hW]
  · exact (hb0.pos_of_perp_timelike (by rw [hTT]; norm_num)
      (residual_perp_time hTT hTS V) hW).le

/-- P positivity is proved from the actual Lorentz form and numerical amplitude bounds. -/
theorem positiveRemainder_pos (hb0 : IsLorentzian b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0)
    (hlo : -2 < A + B) (hhi : A + B < 2) {V : E} (hV : V ≠ 0) :
    0 < positiveRemainder b0 T S A B V := by
  have hc : 0 < 1 + (A + B) / 2 := by linarith
  have hd : 0 < 1 - (A + B) / 2 := by linarith
  have hW := residual_nonneg hb0 hTT hTS V
  by_cases hu : timeCoordinate b0 T V = 0
  · by_cases he : spaceCoordinate b0 S V = 0
    · have hWV : residual b0 T S V = V := by simp [residual, hu, he]
      have hW0 : residual b0 T S V ≠ 0 := by rwa [hWV]
      have hp := hb0.pos_of_perp_timelike (by rw [hTT]; norm_num)
        (residual_perp_time hTT hTS V) hW0
      simpa [positiveRemainder, hu, he] using hp
    · have hepos := mul_pos hd (sq_pos_of_ne_zero he)
      have hunonneg := mul_nonneg hc.le (sq_nonneg (timeCoordinate b0 T V))
      unfold positiveRemainder
      linarith
  · have hupos := mul_pos hc (sq_pos_of_ne_zero hu)
    have henonneg := mul_nonneg hd.le (sq_nonneg (spaceCoordinate b0 S V))
    unfold positiveRemainder
    linarith

theorem updated_time_apply (hsym : IsSymmForm b0) (hTT : b0 T T = -1)
    (hTS : b0 T S = 0) (V : E) :
    updated b0 T S A B T V =
      -(1 + (A + B) / 2) * timeCoordinate b0 T V -
        ((A - B) / 2) * spaceCoordinate b0 S V := by
  have hST : b0 S T = 0 := by rw [hsym S T, hTS]
  rw [updated_apply]
  simp only [timeCoordinate, spaceCoordinate, hTT, hST]
  ring

theorem updated_time_self (hsym : IsSymmForm b0) (hTT : b0 T T = -1)
    (hTS : b0 T S = 0) : updated b0 T S A B T T = -(1 + (A + B) / 2) := by
  have hST : b0 S T = 0 := by rw [hsym S T, hTS]
  rw [updated_time_apply hsym hTT hTS]
  simp [timeCoordinate, spaceCoordinate, hTT, hST]

/-- Actual bilinear identity: no new metric or causal conclusion is an input. -/
theorem self_eq_positiveRemainder (hsym : IsSymmForm b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0) (V : E) :
    updated b0 T S A B V V = positiveRemainder b0 T S A B V +
      2 * timeCoordinate b0 T V * updated b0 T S A B T V := by
  rw [updated_apply, positiveRemainder, residual_norm hsym hTT hSS hTS,
    updated_time_apply hsym hTT hTS]
  ring

theorem updated_symm (hsym : IsSymmForm b0) : IsSymmForm (updated b0 T S A B) := by
  intro V W
  rw [updated_apply, updated_apply, hsym V W]
  ring

/-- Construct the actual Lorentz witness T from the positive remainder. -/
theorem isLorentzian (hb0 : IsLorentzian b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0)
    (hlo : -2 < A + B) (hhi : A + B < 2) : IsLorentzian (updated b0 T S A B) := by
  refine ⟨updated_symm hb0.1, T, ?_, ?_⟩
  · rw [updated_time_self hb0.1 hTT hTS]
    linarith
  · intro V hperp hV
    have hp := positiveRemainder_pos hb0 hTT hSS hTS hlo hhi hV
    have hid := self_eq_positiveRemainder (A := A) (B := B) hb0.1 hTT hSS hTS V
    simp only [hperp, mul_zero, add_zero] at hid
    rw [hid]
    exact hp

theorem causal_time_product_neg (hb0 : IsLorentzian b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0)
    (hlo : -2 < A + B) (hhi : A + B < 2) {V : E} (hV : V ≠ 0)
    (hcausal : updated b0 T S A B V V ≤ 0) :
    timeCoordinate b0 T V * updated b0 T S A B T V < 0 := by
  have hp := positiveRemainder_pos hb0 hTT hSS hTS hlo hhi hV
  have hid := self_eq_positiveRemainder (A := A) (B := B) hb0.1 hTT hSS hTS V
  nlinarith

/-- Actual future iff positive old time covector, on each nonzero updated-causal vector. -/
theorem future_iff_time_pos (hb0 : IsLorentzian b0) (hTT : b0 T T = -1)
    (hSS : b0 S S = 1) (hTS : b0 T S = 0)
    (hlo : -2 < A + B) (hhi : A + B < 2) {V : E} (hV : V ≠ 0)
    (hcausal : updated b0 T S A B V V ≤ 0) :
    updated b0 T S A B T V < 0 ↔ 0 < -b0 T V := by
  have hp := causal_time_product_neg hb0 hTT hSS hTS hlo hhi hV hcausal
  change _ ↔ 0 < timeCoordinate b0 T V
  constructor
  · intro hfuture
    by_contra htime
    have htime' : timeCoordinate b0 T V ≤ 0 := le_of_not_gt htime
    have hn := mul_nonneg_of_nonpos_of_nonpos htime' hfuture.le
    exact (not_lt_of_ge hn) hp
  · intro htime
    by_contra hfuture
    have hfuture' : 0 ≤ updated b0 T S A B T V := le_of_not_gt hfuture
    have hn := mul_nonneg htime.le hfuture'
    exact (not_lt_of_ge hn) hp

end SingularityLab.Geometry.DoubleNullUpdate
