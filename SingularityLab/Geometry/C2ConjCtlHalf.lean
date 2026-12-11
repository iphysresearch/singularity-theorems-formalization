import SingularityLab.Geometry.C2ConjDefs
import SingularityLab.Geometry.SG24CtlSpec
import SingularityLab.Geometry.C2RadialCtlHalf

/-!
# SG-24 §7.2: no actual conjugate pair in the flat half-space

Same frozen SG-22 object `HalfSpace.SH` (single chart, `Γ = 0`, `R = 0`) and `γH = t e₀` on
`ℝ`.  From the actual `C²` Jacobi equation `D_t²J + R(J,γ')γ' = 0`, read in the chart
(`covDA = deriv`, `riem = 0`), `J'' = 0` on the whole connected domain, so `J t = t J'(0)` once
`J 0 = 0`; `J 1 = 0` forces `J ≡ 0` and `D_tJ(0) = 0`.  Hence the new conjugacy predicate on
`(0, 1)` fails — the nontriviality `D_tJ(0) ≠ 0` cannot be satisfied vacuously or by a field that
is not an actual Jacobi field on the connected domain.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open HalfSpace ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

theorem flat_jacobi_zero {J : ℝ → E4} (hJ : SH.IsJacobiAlong gammaH J univ) (h0 : J 0 = 0)
    (h1 : J 1 = 0) : (∀ t : ℝ, J t = 0) ∧ SH.covDA gammaH J 0 = 0 := by
  have hcov : SH.covDA gammaH J = deriv J := funext fun t => covDA_SH gammaH J t
  have hrep : ∀ V : ℝ → E4, ∀ t : ℝ, rep (chartAt E4 (gammaH t)) gammaH V = V := fun V t =>
    rep_chart_SH gammaH V
  have hdJ : Differentiable ℝ J := fun t => by
    have h := (hJ t (mem_univ t)).1.1
    unfold AlongDiffAt at h
    rwa [hrep] at h
  have hdd : Differentiable ℝ (deriv J) := fun t => by
    have h := (hJ t (mem_univ t)).1.2
    unfold AlongDiffAt at h
    rwa [hrep, hcov] at h
  have h2 : ∀ t : ℝ, deriv (deriv J) t = 0 := fun t => by
    have h := (hJ t (mem_univ t)).2
    have hR : SH.riemA gammaH J (vel gammaH) (vel gammaH) t = 0 := riem_SH _ _ _ _ _
    rw [hR, add_zero, hcov, covDA_SH] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero hdd h2
  have hg : ∀ t : ℝ, HasDerivAt (fun r => J r - r • deriv J 0) 0 t := fun t => by
    have := (hdJ t).hasDerivAt.fun_sub ((hasDerivAt_id t).smul_const (deriv J 0))
    simpa [hconst t 0] using this
  have hgc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) fun t => (hg t).deriv
  have hlin : ∀ t : ℝ, J t = t • deriv J 0 := fun t => by
    have := hgc t 0
    simp only [h0, zero_smul, sub_zero] at this
    exact sub_eq_zero.1 this
  have hd0 : deriv J 0 = 0 := by
    have := hlin 1
    rw [h1, one_smul] at this
    exact this.symm
  refine ⟨fun t => by rw [hlin t, hd0, smul_zero], ?_⟩
  rw [hcov, hd0]

/-- **SG-24 §7.2 negative control.** -/
theorem negativeFlatNoConjugate : SG24Spec.NegativeFlatNoConjugate :=
  ⟨fun _ hJ h0 h1 => flat_jacobi_zero hJ h0 h1,
    fun ⟨_, _, _, _, _, hJ, h0, hP, h1⟩ => hP (flat_jacobi_zero hJ h0 h1).2⟩

end SingularityLab.Geometry
