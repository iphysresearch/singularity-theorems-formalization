import SingularityLab.Geometry.SG25CtlSpec
import SingularityLab.Geometry.C2ConjCtlHalf

/-!
# SG-25 §7.2: the flat half-space null segment has no three-piece timelike connection

Same frozen object `HalfSpace.SH` (single chart, `Γ = 0`, `R = 0`), null `γF(t) = t(e₀ + e₂)`.
* `flat_jacobi_zero_gen`: the SG-24 flat Jacobi argument for an arbitrary curve (proof text
  extracted from the frozen `C2ConjCtlHalf`, `gammaH` replaced by a variable `γ`; the frozen file
  is unchanged): `J 0 = J 1 = 0` ⇒ `J ≡ 0`, so `(0,1)` is not conjugate.
* along any actual `C¹` future-timelike piece, `ℓ = x⁰ − x²` (flat chart) has derivative
  `v⁰ − v² > 0` (point Lorentz comparison: `v⁰ > 0`, `|v²| < v⁰`), so it strictly increases on a
  positive-length piece and is constant on a zero-length piece; three pieces from `γF 0` to
  `γF 1` would give `0 = ℓ(γF 1) − ℓ(γF 0) > 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open HalfSpace ContinuousLinearMap Filter Topology Set Manifold MeasureTheory

theorem flat_jacobi_zero_gen {γ : ℝ → HX} {J : ℝ → E4} (hJ : SH.IsJacobiAlong γ J univ)
    (h0 : J 0 = 0) (h1 : J 1 = 0) : (∀ t : ℝ, J t = 0) ∧ SH.covDA γ J 0 = 0 := by
  have hcov : SH.covDA γ J = deriv J := funext fun t => covDA_SH γ J t
  have hrep : ∀ V : ℝ → E4, ∀ t : ℝ, rep (chartAt E4 (γ t)) γ V = V := fun V t =>
    rep_chart_SH γ V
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
    have hR : SH.riemA γ J (vel γ) (vel γ) t = 0 := riem_SH _ _ _ _ _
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

theorem gammaF_chart (t : ℝ) :
    chart (SG25Spec.gammaF t) = t • (StrictC2.ev 0 + StrictC2.ev 2) := rfl

theorem gammaF_hasDerivAt (r : ℝ) :
    HasDerivAt (fun r => chart (SG25Spec.gammaF r)) (StrictC2.ev 0 + StrictC2.ev 2) r := by
  simp only [gammaF_chart]
  simpa using (hasDerivAt_id' r).smul_const (StrictC2.ev 0 + StrictC2.ev 2)

theorem gammaF_isSpacetimeGeodesic : SH.IsSpacetimeGeodesic SG25Spec.gammaF univ := by
  have hd := gammaF_hasDerivAt
  have hdd : deriv (fun r => chart (SG25Spec.gammaF r)) = fun _ => StrictC2.ev 0 + StrictC2.ev 2 :=
    funext fun r => (hd r).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ⟨chart, chart_mem, univ,
    mem_univ t, subset_rfl, fun s _ => by rw [chart_source]; exact mem_univ _, ?_⟩⟩
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun r _ => ?_, fun r _ => ?_,
    fun r _ => ?_⟩
  · show chart (SG25Spec.gammaF r) ∈ chart.target
    rw [chart_target, gammaF_chart, mem_U]
    simp [StrictC2.ev]
  · rw [hdd]; exact hd r
  · rw [hdd]
    show HasDerivAt (fun _ => StrictC2.ev 0 + StrictC2.ev 2)
      (-((flat chart).Γ _ (StrictC2.ev 0 + StrictC2.ev 2) (StrictC2.ev 0 + StrictC2.ev 2))) r
    rw [flat_Γ]
    simpa using hasDerivAt_const r (StrictC2.ev 0 + StrictC2.ev 2)

theorem vel_gammaF (t : ℝ) :
    vel (E := E4) SG25Spec.gammaF t = StrictC2.ev 0 + StrictC2.ev 2 :=
  vel_of_chart (c := fun r => r • (StrictC2.ev 0 + StrictC2.ev 2)) (fun r => gammaF_chart r)
    (by simpa using (hasDerivAt_id' t).smul_const (StrictC2.ev 0 + StrictC2.ev 2))

/-- Along an actual `C¹` future-timelike piece `ℓ = x⁰ − x²` has positive derivative. -/
theorem ell_deriv_pos {σ : ℝ → HX} {m m' : ℝ} (hσ : SH.IsFutureTimelikeC1On σ m m') :
    ∀ t ∈ Icc m m', HasDerivAt (fun r => chart (σ r) 0 - chart (σ r) 2)
      (vel (E := E4) σ t 0 - vel (E := E4) σ t 2) t ∧
      0 < vel (E := E4) σ t 0 - vel (E := E4) σ t 2 := by
  intro t ht
  obtain ⟨-, hcd, htl, hfut⟩ := hσ t ht
  have hd : HasDerivAt (fun r => chart (σ r)) (vel (E := E4) σ t) t :=
    (hcd.differentiableAt (by norm_num)).hasDerivAt
  have h0 := hasDerivAt_pi.1 hd 0
  have h2 := hasDerivAt_pi.1 hd 2
  refine ⟨h0.fun_sub h2, ?_⟩
  have h1 : Minkowski.eta (vel (E := E4) σ t) (vel (E := E4) σ t) < 0 := htl
  have h3 : Minkowski.eta (StrictC2.ev 0) (vel (E := E4) σ t) < 0 := hfut
  rw [Minkowski.eta_apply] at h1 h3
  simp [StrictC2.ev] at h3
  nlinarith [sq_nonneg (vel (E := E4) σ t 1), sq_nonneg (vel (E := E4) σ t 3),
    sq_nonneg (vel (E := E4) σ t 0 - vel (E := E4) σ t 2)]

theorem ell_incr {σ : ℝ → HX} {m m' : ℝ} (hmm : m ≤ m') (hσ : SH.IsFutureTimelikeC1On σ m m') :
    chart (σ m) 0 - chart (σ m) 2 ≤ chart (σ m') 0 - chart (σ m') 2 ∧
      (m < m' → chart (σ m) 0 - chart (σ m) 2 < chart (σ m') 0 - chart (σ m') 2) := by
  have hstrict : m < m' →
      chart (σ m) 0 - chart (σ m) 2 < chart (σ m') 0 - chart (σ m') 2 := fun hlt => by
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
      (fun r => chart (σ r) 0 - chart (σ r) 2)
      (fun r => vel (E := E4) σ r 0 - vel (E := E4) σ r 2) hlt
      (fun x hx => (ell_deriv_pos hσ x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (ell_deriv_pos hσ x (Ioo_subset_Icc_self hx)).1)
    have hpos := (ell_deriv_pos hσ c (Ioo_subset_Icc_self hc)).2
    rw [hcs] at hpos
    have hden : 0 < m' - m := by linarith
    have h := (lt_div_iff₀ hden).1 hpos
    linarith
  refine ⟨?_, hstrict⟩
  rcases hmm.lt_or_eq with h | h
  · exact (hstrict h).le
  · rw [h]

/-- **§7.2** (`NegativeFlatNullNoConnection`). -/
theorem negativeFlatNullNoConnection : SG25Spec.NegativeFlatNullNoConnection := by
  refine ⟨gammaF_isSpacetimeGeodesic, fun t => ?_, fun t => ?_, fun t _ => ?_, ?_, ?_⟩
  · rw [gA_SH, vel_gammaF, Minkowski.eta_apply]; simp [StrictC2.ev]
  · rw [vel_gammaF]; intro h; have := congrFun h 0; simp [StrictC2.ev] at this
  · show Minkowski.eta (StrictC2.ev 0) (vel (E := E4) SG25Spec.gammaF t) < 0
    rw [vel_gammaF, Minkowski.eta_apply]; simp [StrictC2.ev]
  · exact fun ⟨_, _, _, _, _, hJ, h0, hP, h1⟩ => hP (flat_jacobi_zero_gen hJ h0 h1).2
  · rintro ⟨m₁, m₂, σ₀, σ₁, σ₂, h0m, hm, hm1, hσ₀, hσ₁, hσ₂, j0, j1, j2, j3⟩
    have e0 := ell_incr h0m hσ₀
    have e1 := ell_incr hm hσ₁
    have e2 := ell_incr hm1 hσ₂
    rw [j0, j1] at e0
    rw [j2] at e1
    rw [j3] at e2
    have hF0 : chart (SG25Spec.gammaF 0) 0 - chart (SG25Spec.gammaF 0) 2 = 0 := by
      rw [gammaF_chart]; simp
    have hF1 : chart (SG25Spec.gammaF 1) 0 - chart (SG25Spec.gammaF 1) 2 = 0 := by
      rw [gammaF_chart]; simp [StrictC2.ev]
    rcases h0m.lt_or_eq with h | h
    · linarith [e0.2 h, e1.1, e2.1]
    · rcases hm.lt_or_eq with h' | h'
      · linarith [e0.1, e1.2 h', e2.1]
      · have h'' : m₂ < 1 := by linarith
        linarith [e0.1, e1.1, e2.2 h'']

end SingularityLab.Geometry
