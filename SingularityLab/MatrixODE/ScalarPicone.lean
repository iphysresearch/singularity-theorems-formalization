import SingularityLab.MatrixODE.IndexForm

/-!
An actual scalar Picone identity and finite-interval coercivity from a
positive supersolution. Derivatives are genuine HasDerivAt statements;
the residual inequality is explicit and contains no focusing conclusion.
-/
set_option autoImplicit false

namespace SingularityLab.MatrixODE
open Set MeasureTheory intervalIntegral

noncomputable def scalarPiconeFlux (u p f : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t / u t * (f t) ^ 2

noncomputable def scalarPiconeFluxPrime (u p q f v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (q t * u t - p t * p t) / (u t) ^ 2 * (f t) ^ 2 +
    p t / u t * (2 * f t * v t)

theorem scalarPiconeFlux_hasDerivAt {u p q f v : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (p t) t) (hp : HasDerivAt p (q t) t)
    (hf : HasDerivAt f (v t) t) (hne : u t ≠ 0) :
    HasDerivAt (scalarPiconeFlux u p f) (scalarPiconeFluxPrime u p q f v t) t := by
  unfold scalarPiconeFlux scalarPiconeFluxPrime
  convert (hp.div hu hne).mul (hf.pow 2) using 1 <;>
    first | rfl | (simp <;> ring)

theorem scalarPicone_identity (u p q f v k : ℝ) (hu : u ≠ 0) :
    (q * u - p * p) / u ^ 2 * f ^ 2 + p / u * (2 * f * v) =
      (v ^ 2 - k * f ^ 2) - (v - p / u * f) ^ 2 - ((-q - k * u) / u) * f ^ 2 := by
  field_simp
  <;> ring

/-- Endpoint-zero tests obey the explicit residual lower bound. -/
theorem scalar_index_coercive {u p q k f v : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (p t) t) (hp : ∀ t, HasDerivAt p (q t) t)
    (hf : ∀ t, HasDerivAt f (v t) t)
    (hupos : ∀ t, 0 < u t) (hq : Continuous q) (hk : Continuous k) (hv : Continuous v)
    {a b κ : ℝ} (hab : a ≤ b) (hfa : f a = 0) (hfb : f b = 0)
    (hres : ∀ t ∈ Icc a b, κ ≤ (-q t - k t * u t) / u t) :
    κ * (∫ t in a..b, (f t) ^ 2) ≤ ∫ t in a..b, (v t) ^ 2 - k t * (f t) ^ 2 := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hne : ∀ t, u t ≠ 0 := fun t => (hupos t).ne'
  have hne2 : ∀ t, (u t) ^ 2 ≠ 0 := fun t => pow_ne_zero 2 (hne t)
  have hgc : Continuous (scalarPiconeFluxPrime u p q f v) := by
    unfold scalarPiconeFluxPrime
    fun_prop
  have hgi : IntervalIntegrable (scalarPiconeFluxPrime u p q f v) volume a b :=
    hgc.intervalIntegrable a b
  have hzero : (∫ t in a..b, scalarPiconeFluxPrime u p q f v t) = 0 := by
    have heq := integral_eq_sub_of_hasDerivAt
      (fun t _ => scalarPiconeFlux_hasDerivAt (hu t) (hp t) (hf t) (hne t)) hgi
    simpa [scalarPiconeFlux, hfa, hfb] using heq
  have hid : ∀ t ∈ Icc a b, scalarPiconeFluxPrime u p q f v t ≤
      (v t) ^ 2 - k t * (f t) ^ 2 - κ * (f t) ^ 2 := by
    intro t ht
    unfold scalarPiconeFluxPrime
    rw [scalarPicone_identity (u t) (p t) (q t) (f t) (v t) (k t) (hne t)]
    have hm := mul_le_mul_of_nonneg_right (hres t ht) (sq_nonneg (f t))
    calc
      _ ≤ (v t) ^ 2 - k t * (f t) ^ 2 -
          ((-q t - k t * u t) / u t) * (f t) ^ 2 :=
        sub_le_sub_right (sub_le_self _ (sq_nonneg _)) _
      _ ≤ _ := sub_le_sub_left hm _
  have hi : IntervalIntegrable (fun t => (v t) ^ 2 - k t * (f t) ^ 2) volume a b :=
    (by fun_prop : Continuous (fun t => (v t) ^ 2 - k t * (f t) ^ 2)).intervalIntegrable a b
  have hj : IntervalIntegrable (fun t => κ * (f t) ^ 2) volume a b :=
    (by fun_prop : Continuous (fun t => κ * (f t) ^ 2)).intervalIntegrable a b
  have hbound := intervalIntegral.integral_mono_on hab hgi (hi.sub hj) hid
  rw [hzero, intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul] at hbound
  linarith

end SingularityLab.MatrixODE
