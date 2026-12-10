/-
Actual radial S³ warp metric on the punctured coordinate domain R>0.
R is the explicit sum of coordinate squares in the existing E4 norm.
Only a real C-infinity positive warp is assumed; curvature and global
causal hypotheses are separate obligations, not fields of this metric.
-/
import SingularityLab.Geometry.PlaneWaveMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open PlaneWave (cf cf_apply)

/-- Explicit Euclidean coordinate product; not the square of the existing Pi norm. -/
def edot (V W : E4) : ℝ := ∑ i : Fin 4, V i * W i
def radiusSquare (z : E4) : ℝ := ∑ i : Fin 4, z i ^ 2
def domain : Set E4 := {z | 0 < radiusSquare z}
noncomputable def cosmicTime (z : E4) : ℝ := Real.log (radiusSquare z) / 2

theorem edot_self (V : E4) : edot V V = radiusSquare V := by
  simp [edot, radiusSquare, pow_two]
theorem edot_symm (V W : E4) : edot V W = edot W V := by
  unfold edot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem radiusSquare_nonneg (z : E4) : 0 ≤ radiusSquare z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem radiusSquare_eq_zero_iff (z : E4) : radiusSquare z = 0 ↔ z = 0 := by
  constructor
  · intro h
    simp only [radiusSquare, Fin.sum_univ_four] at h
    have h0 : z 0 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have h1 : z 1 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have h2 : z 2 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have h3 : z 3 = 0 := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · rintro rfl
    simp [radiusSquare]
theorem radiusSquare_pos_of_ne_zero {z : E4} (hz : z ≠ 0) : 0 < radiusSquare z := by
  rcases (radiusSquare_nonneg z).lt_or_eq with hp | he
  · exact hp
  · exact False.elim (hz ((radiusSquare_eq_zero_iff z).mp he.symm))
theorem mem_domain_iff_ne_zero (z : E4) : z ∈ domain ↔ z ≠ 0 := by
  constructor
  · intro hz h0
    subst z
    simpa [domain, radiusSquare] using hz
  · exact radiusSquare_pos_of_ne_zero

theorem radiusSquare_contDiff : ContDiff ℝ (⊤ : ℕ∞) radiusSquare := by
  unfold radiusSquare
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
theorem isOpen_domain : IsOpen domain :=
  isOpen_lt continuous_const radiusSquare_contDiff.continuous
theorem cosmicTime_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) cosmicTime domain := by
  unfold cosmicTime
  exact (radiusSquare_contDiff.contDiffOn.log fun z hz => ne_of_gt hz).div_const 2

/-- Actual bounded bilinear coordinate forms in the given E4 norm. -/
noncomputable def euclideanForm : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, cf i i
noncomputable def radialForm (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (z i * z j) • cf i j

theorem euclideanForm_apply (V W : E4) : euclideanForm V W = edot V W := by
  simp [euclideanForm, edot, Fin.sum_univ_four, cf_apply]
theorem radialForm_apply (z V W : E4) : radialForm z V W = edot z V * edot z W := by
  simp [radialForm, edot, Fin.sum_univ_four, cf_apply]
  ring
theorem radialForm_contDiff : ContDiff ℝ (⊤ : ℕ∞) radialForm := by
  unfold radialForm
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ j)).smul contDiff_const

noncomputable def spatialCoefficient (a : ℝ → ℝ) (z : E4) : ℝ :=
  a (cosmicTime z) ^ 2 / radiusSquare z
noncomputable def radialCoefficient (a : ℝ → ℝ) (z : E4) : ℝ :=
  (1 + a (cosmicTime z) ^ 2) / radiusSquare z ^ 2
noncomputable def g (a : ℝ → ℝ) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  spatialCoefficient a z • euclideanForm - radialCoefficient a z • radialForm z
def timeVector (z : E4) : E4 := z

theorem g_apply (a : ℝ → ℝ) (z V W : E4) :
    g a z V W = a (cosmicTime z) ^ 2 / radiusSquare z * edot V W -
      (1 + a (cosmicTime z) ^ 2) / radiusSquare z ^ 2 * edot z V * edot z W := by
  simp [g, spatialCoefficient, radialCoefficient, euclideanForm_apply,
    radialForm_apply, smul_eq_mul]
  ring
theorem g_symm (a : ℝ → ℝ) (z : E4) : IsSymmForm (g a z) := by
  intro V W
  rw [g_apply, g_apply, edot_symm V W]
  ring
theorem g_radial_left (a : ℝ → ℝ) (z : E4) (hz : z ∈ domain) (V : E4) :
    g a z (timeVector z) V = -(edot z V / radiusSquare z) := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  rw [timeVector, g_apply, edot_self]
  field_simp [hR]
  ring
theorem g_time_time (a : ℝ → ℝ) (z : E4) (hz : z ∈ domain) :
    g a z (timeVector z) (timeVector z) = -1 := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  rw [g_radial_left a z hz]
  simp [timeVector, edot_self, hR]

theorem g_pos_of_perp_radial (a : ℝ → ℝ) (z : E4) (hz : z ∈ domain)
    (ha : 0 < a (cosmicTime z)) (V : E4)
    (hperp : g a z (timeVector z) V = 0) (hV : V ≠ 0) : 0 < g a z V V := by
  have hR : radiusSquare z ≠ 0 := ne_of_gt hz
  have hdot : edot z V = 0 := by
    rw [g_radial_left a z hz] at hperp
    exact (div_eq_zero_iff.mp (neg_eq_zero.mp hperp)).resolve_right hR
  rw [g_apply, hdot]
  simp only [mul_zero, sub_zero]
  rw [edot_self]
  exact mul_pos (div_pos (pow_pos ha 2) hz) (radiusSquare_pos_of_ne_zero hV)
theorem isLorentzian_g (a : ℝ → ℝ) (z : E4) (hz : z ∈ domain)
    (ha : 0 < a (cosmicTime z)) : IsLorentzian (g a z) := by
  refine ⟨g_symm a z, timeVector z, ?_, fun V hp hV => ?_⟩
  · rw [g_time_time a z hz]
    norm_num
  · exact g_pos_of_perp_radial a z hz ha V hp hV

theorem spatialCoefficient_contDiffOn {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (spatialCoefficient a) domain := by
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (cosmicTime z)) domain :=
    ha.fun_comp_contDiffOn cosmicTime_contDiffOn
  exact (hA.pow 2).div radiusSquare_contDiff.contDiffOn fun z hz => ne_of_gt hz
theorem radialCoefficient_contDiffOn {a : ℝ → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialCoefficient a) domain := by
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a (cosmicTime z)) domain :=
    ha.fun_comp_contDiffOn cosmicTime_contDiffOn
  exact (contDiffOn_const.add (hA.pow 2)).div
    (radiusSquare_contDiff.contDiffOn.pow 2) fun z hz => pow_ne_zero 2 (ne_of_gt hz)
theorem g_contDiffOn {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (g a) domain := by
  exact ((spatialCoefficient_contDiffOn ha).smul contDiffOn_const).sub
    ((radialCoefficient_contDiffOn ha).smul radialForm_contDiff.contDiffOn)

noncomputable def metric (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) : LorentzMetric E4 where
  U := domain
  isOpen_U := isOpen_domain
  g := g a
  smooth := g_contDiffOn ha
  lorentz := fun z hz => isLorentzian_g a z hz (hpos _)


end SingularityLab.Geometry.RadialWarp
