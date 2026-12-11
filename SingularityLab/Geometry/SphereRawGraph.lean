import SingularityLab.Geometry.RadialWarpTubeSlice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry.RadialWarp.SphereChart
open Set Topology
open Minkowski (E4)

abbrev E3 := Fin 3 → ℝ

def r2 (u : E3) : ℝ := ∑ i : Fin 3, u i ^ 2
def D : Set E3 := {u | r2 u < 1}
noncomputable def rawGraph (j : Fin 4) (q : ℝ) (u : E3) : E4 :=
  Fin.insertNth j (q * Real.sqrt (1 - r2 u)) u
def freeProjection (j : Fin 4) (z : E4) : E3 :=
  fun i => z (j.succAbove i)

theorem r2_nonneg (u : E3) : 0 ≤ r2 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem r2_contDiff : ContDiff ℝ (⊤ : ℕ∞) r2 := by
  unfold r2
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

theorem D_isOpen : IsOpen D :=
  isOpen_lt r2_contDiff.continuous continuous_const

@[simp] theorem rawGraph_same (j : Fin 4) (q : ℝ) (u : E3) :
    rawGraph j q u j = q * Real.sqrt (1 - r2 u) := by
  simp only [rawGraph, Fin.insertNth_apply_same]

@[simp] theorem rawGraph_free (j : Fin 4) (q : ℝ) (u : E3) (i : Fin 3) :
    rawGraph j q u (j.succAbove i) = u i := by
  simp only [rawGraph, Fin.insertNth_apply_succAbove]

@[simp] theorem freeProjection_rawGraph (j : Fin 4) (q : ℝ) (u : E3) :
    freeProjection j (rawGraph j q u) = u := by
  funext i
  exact rawGraph_free j q u i

theorem radiusSquare_split (j : Fin 4) (z : E4) :
    radiusSquare z = (z j) ^ 2 + r2 (freeProjection j z) := by
  exact Fin.sum_univ_succAbove (fun i : Fin 4 => z i ^ 2) j

theorem rawGraph_radiusSquare (j : Fin 4) (q : ℝ) (u : E3) :
    radiusSquare (rawGraph j q u) =
      (q * Real.sqrt (1 - r2 u)) ^ 2 + r2 u := by
  rw [radiusSquare_split j, rawGraph_same, freeProjection_rawGraph]

theorem rawGraph_radiusSquare_eq_one (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {u : E3} (hu : r2 u ≤ 1) : radiusSquare (rawGraph j q u) = 1 := by
  rw [rawGraph_radiusSquare, mul_pow, hq, one_mul,
    Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

/-- Total graph is puncture-free, even outside the parameter ball. -/
theorem rawGraph_radiusSquare_one_le (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    (u : E3) : 1 ≤ radiusSquare (rawGraph j q u) := by
  by_cases hu : r2 u ≤ 1
  · rw [rawGraph_radiusSquare_eq_one j hq hu]
  · rw [rawGraph_radiusSquare]
    have hr : 1 < r2 u := lt_of_not_ge hu
    nlinarith [sq_nonneg (q * Real.sqrt (1 - r2 u))]

theorem rawGraph_mem_domain (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1) (u : E3) :
    rawGraph j q u ∈ domain := by
  have h := rawGraph_radiusSquare_one_le j hq u
  change 0 < radiusSquare (rawGraph j q u)
  linarith

theorem rawGraph_hemisphere (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {u : E3} (hu : u ∈ D) :
    radiusSquare (rawGraph j q u) = 1 ∧ 0 < q * rawGraph j q u j := by
  change r2 u < 1 at hu
  refine ⟨rawGraph_radiusSquare_eq_one j hq hu.le, ?_⟩
  rw [rawGraph_same, ← mul_assoc, ← pow_two, hq, one_mul]
  exact Real.sqrt_pos.mpr (sub_pos.mpr hu)

theorem rawGraph_continuous (j : Fin 4) (q : ℝ) : Continuous (rawGraph j q) := by
  have hs : Continuous (fun u : E3 => q * Real.sqrt (1 - r2 u)) :=
    continuous_const.mul (continuous_const.sub r2_contDiff.continuous).sqrt
  unfold rawGraph
  exact Continuous.finInsertNth (A := fun _ : Fin 4 => ℝ) j hs
    (continuous_id : Continuous (fun u : E3 => u))

theorem freeProjection_contDiff (j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (freeProjection j) := by
  exact contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (j.succAbove i)

theorem rawGraph_contDiffAt (j : Fin 4) (q : ℝ) {u : E3} (hu : u ∈ D) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rawGraph j q) u := by
  have hpos : 0 < 1 - r2 u := sub_pos.mpr hu
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : E3 => q * Real.sqrt (1 - r2 v)) u :=
    contDiffAt_const.mul
      ((contDiffAt_const.sub r2_contDiff.contDiffAt).sqrt hpos.ne')
  apply contDiffAt_pi.2
  apply (Fin.forall_iff_succAbove
    (P := fun i : Fin 4 => ContDiffAt ℝ (⊤ : ℕ∞) (fun x : E3 => rawGraph j q x i) u) j).2
  constructor
  · simpa only [rawGraph, Fin.insertNth_apply_same] using hs
  · intro i
    simpa only [rawGraph, Fin.insertNth_apply_succAbove] using
      (contDiff_apply ℝ ℝ i).contDiffAt

theorem rawGraph_contDiffOn (j : Fin 4) (q : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (rawGraph j q) D :=
  fun _ hu => (rawGraph_contDiffAt j q hu).contDiffWithinAt

/-- Free coordinates make the graph injective on all E3, not merely on D. -/
theorem rawGraph_injective (j : Fin 4) (q : ℝ) : Function.Injective (rawGraph j q) := by
  intro u v h
  have hf := congrArg (freeProjection j) h
  simpa only [freeProjection_rawGraph] using hf

/-- Actual hemisphere inverse, with the chosen sign encoded by q*z_j>0. -/
theorem hemisphere_inverse (j : Fin 4) {q : ℝ} (hq : q ^ 2 = 1)
    {z : E4} (hz : radiusSquare z = 1) (hsign : 0 < q * z j) :
    freeProjection j z ∈ D ∧ rawGraph j q (freeProjection j z) = z := by
  have hsplit := radiusSquare_split j z
  have hzj : z j ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  have hu : r2 (freeProjection j z) < 1 := by
    nlinarith [sq_pos_of_ne_zero hzj]
  have hr : 1 - r2 (freeProjection j z) = (z j) ^ 2 := by
    linarith
  have habs : |z j| = q * z j := by
    calc
      |z j| = Real.sqrt ((q * z j) ^ 2) := by
        rw [mul_pow, hq, one_mul, Real.sqrt_sq_eq_abs]
      _ = q * z j := Real.sqrt_sq hsign.le
  have hchosen : q * Real.sqrt (1 - r2 (freeProjection j z)) = z j := by
    rw [hr, Real.sqrt_sq_eq_abs, habs]
    calc
      q * (q * z j) = q ^ 2 * z j := by ring
      _ = z j := by rw [hq, one_mul]
  refine ⟨hu, ?_⟩
  apply Fin.insertNth_eq_iff.mpr
  exact ⟨hchosen, rfl⟩

end SingularityLab.Geometry.RadialWarp.SphereChart
