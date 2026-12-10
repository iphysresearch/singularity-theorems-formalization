import SingularityLab.MatrixODE.AverageIntegralLimit
import SingularityLab.MatrixODE.TidalSixAffinePositive
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false
noncomputable section
namespace SingularityLab.MatrixODE.PositiveScaleDensity
open Set MeasureTheory Matrix

noncomputable def density (r : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  fun s => c^2*r (c*s)

theorem density_integrable {r : ℝ → ℝ} (hr : Integrable r)
    {c : ℝ} (hc : c≠0) : Integrable (density r c) :=
  (hr.comp_mul_left' hc).const_mul (c^2)

theorem density_total (r : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    (∫ s : ℝ, density r c s)=c*(∫ s : ℝ,r s) := by
  unfold density
  rw [integral_const_mul,Measure.integral_comp_mul_left]
  simp only [abs_of_pos (inv_pos.mpr hc),smul_eq_mul]
  field_simp [hc.ne']

theorem density_total_neg {r : ℝ → ℝ} (hr : (∫ s : ℝ,r s)<0)
    {c : ℝ} (hc : 0<c) : (∫ s : ℝ,density r c s)<0 := by
  rw [density_total r hc]
  exact mul_neg_of_pos_of_neg hc hr

theorem density_plateauAverage {r : ℝ → ℝ} (hr : PlateauAverageNonneg r)
    {c : ℝ} (hc : c≠0) : PlateauAverageNonneg (density r c) := by
  change PlateauAverageNonneg (fun s => c^2*r (c*s))
  simpa only [add_zero] using hr.comp_affine hc 0

/-- ALL starts and BOTH directions are retained by the old exact affine iff. -/
theorem density_twoSidedHalfAverage_iff (r : ℝ → ℝ) {c : ℝ} (hc : c≠0) :
    TwoSidedHalfPlateauAverage (density r c) ↔ TwoSidedHalfPlateauAverage r := by
  change TwoSidedHalfPlateauAverage (fun s => c^2*r (c*s)) ↔ TwoSidedHalfPlateauAverage r
  simpa only [add_zero] using twoSidedHalfPlateauAverage_comp_affine_iff r hc 0

theorem density_sixMatrix (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    {c a b : ℝ} (hc : 0<c) (hab : a<b) (ω : ℝ) :
    tidalSixMatrix (fun s => c^2 • K (c*s)) χ (a/c) (b/c) ω =
      c • tidalSixMatrix K χ a b ω := by
  have hnew : a/c<b/c := (div_lt_div_iff_of_pos_right hc).2 hab
  have hh := tidalSixMatrix_comp_affine_pos K χ hc hnew 0 ω
  have ha : c*(a/c)+0=a := by field_simp [hc.ne'] <;> ring
  have hb : c*(b/c)+0=b := by field_simp [hc.ne'] <;> ring
  rw [ha,hb] at hh
  simpa only [add_zero] using hh

theorem density_sixQuadratic (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    {c a b : ℝ} (hc : 0<c) (hab : a<b) (ω : ℝ) (v : TidalSix → ℝ) :
    v ⬝ᵥ (tidalSixMatrix (fun s => c^2 • K (c*s)) χ (a/c) (b/c) ω *ᵥ v) =
      c*(v ⬝ᵥ (tidalSixMatrix K χ a b ω *ᵥ v)) := by
  rw [density_sixMatrix K χ hc hab ω]
  simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem density_sixQuadratic_neg (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (χ : ℝ → ℝ)
    {c a b : ℝ} (hc : 0<c) (hab : a<b) (ω : ℝ) (v : TidalSix → ℝ)
    (hneg : v ⬝ᵥ (tidalSixMatrix K χ a b ω *ᵥ v)<0) :
    v ⬝ᵥ (tidalSixMatrix (fun s => c^2 • K (c*s)) χ (a/c) (b/c) ω *ᵥ v)<0 := by
  rw [density_sixQuadratic K χ hc hab ω v]
  exact mul_neg_of_pos_of_neg hc hneg

end SingularityLab.MatrixODE.PositiveScaleDensity
