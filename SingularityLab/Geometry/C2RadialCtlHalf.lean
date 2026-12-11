import SingularityLab.Geometry.C2RadialTime
import SingularityLab.Geometry.SG23CtlSpec
import SingularityLab.Geometry.C2HalfNeg

/-!
# SG-23 §7.2 negative control: the orthogonality hypothesis cannot be dropped

Actual flat half-space `SH` (SG-22 input construction), `γH(t) = t e₀`, `[0,1]`,
`V = t(1−t) e₀` (`C¹`, zero endpoints, not orthogonal to `γH'`).  The radial family is the
actual line family `(t + s f(t)) e₀` (SG-19 uniqueness against the actual straight geodesics of
the flat chart), `I(V) = ∫₀¹ −(1−2t)² = −1/3`, and for `|s| < 1` every slice is an actual `C¹`
future-timelike curve with fixed endpoints and proper time exactly `1`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

theorem ev0_one : (StrictC2.ev 0 : E4) 1 = 0 := by simp [StrictC2.ev]

/-- (Auxiliary construction) the line `p + r v` in the half-space (`p 1 = v 1 = 0`). -/
noncomputable def lineH (p v : E4) (hp : p 1 = 0) (hv : v 1 = 0) (r : ℝ) : HX :=
  mk (p + r • v) (by rw [mem_U]; simp [hp, hv])

theorem lineH_chart {p v : E4} (hp : p 1 = 0) (hv : v 1 = 0) (r : ℝ) :
    chart (lineH p v hp hv r) = p + r • v := rfl

theorem lineH_hasDerivAt {p v : E4} (hp : p 1 = 0) (hv : v 1 = 0) (r : ℝ) :
    HasDerivAt (fun r => chart (lineH p v hp hv r)) v r := by
  simp only [lineH_chart]
  simpa using ((hasDerivAt_id' r).smul_const v).const_add p

theorem lineH_isSpacetimeGeodesic {p v : E4} (hp : p 1 = 0) (hv : v 1 = 0) :
    SH.IsSpacetimeGeodesic (lineH p v hp hv) univ := by
  have hd := lineH_hasDerivAt hp hv
  have hdd : deriv (fun r => chart (lineH p v hp hv r)) = fun _ => v :=
    funext fun r => (hd r).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ⟨chart, chart_mem, univ,
    mem_univ t, subset_rfl, fun s _ => by rw [chart_source]; exact mem_univ _, ?_⟩⟩
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun r _ => ?_, fun r _ => ?_,
    fun r _ => ?_⟩
  · show chart (lineH p v hp hv r) ∈ chart.target
    rw [chart_target, lineH_chart, mem_U]
    simp [hp, hv]
  · rw [hdd]; exact hd r
  · rw [hdd]
    show HasDerivAt (fun _ => v) (-((flat chart).Γ _ v v)) r
    rw [flat_Γ]
    simpa using hasDerivAt_const r v

theorem vel_of_chart {σ : ℝ → HX} {c : ℝ → E4} (hc : ∀ r, chart (σ r) = c r) {t : ℝ} {c' : E4}
    (h : HasDerivAt c c' t) : vel (E := E4) σ t = c' := by
  show deriv (fun r => chart (σ r)) t = c'
  have : (fun r => chart (σ r)) = c := funext hc
  rw [this]
  exact h.deriv

theorem gA_SH (σ : ℝ → HX) (A B : ℝ → E4) (t : ℝ) :
    SH.gA σ A B t = Minkowski.eta (A t) (B t) := rfl

theorem rep_chart_SH (γ : ℝ → HX) (V : ℝ → E4) : rep chart γ V = V := by
  funext r
  show trD (chartAt E4 (γ r)) chart (γ r) (V r) = V r
  rw [show chartAt E4 (γ r) = chart from rfl, trD_self (by rw [chart_source]; exact mem_univ _)]
  rfl

theorem riem_SH (x : HX) (y u v w : E4) : (SH.met x).riem y u v w = 0 := by
  simp [LorentzMetricC2.riem, met_Γ]

theorem covDA_SH (γ : ℝ → HX) (V : ℝ → E4) (t : ℝ) : SH.covDA γ V t = deriv V t := by
  show (SH.met (γ t)).covD (fun s => chart (γ s)) (rep chart γ V) t = deriv V t
  simp only [LorentzMetricC2.covD, met_Γ, rep_chart_SH, zero_apply, add_zero]

/-- The radial family of `vH` along `γH` is the actual line family. -/
theorem radialVar_H (s t : ℝ) :
    s ∈ SH.radialDom gammaH SG23Spec.vH t ∧
      SH.radialVar gammaH SG23Spec.vH s t =
        lineH (t • StrictC2.ev 0) ((t * (1 - t)) • StrictC2.ev 0) (by simp [StrictC2.ev])
          (by simp [StrictC2.ev]) s := by
  obtain ⟨-, -, -, -, huniq⟩ := SH.maxGeo_spec (gammaH t) (SG23Spec.vH t) 0
  have h1 : (t • StrictC2.ev 0 : E4) 1 = 0 := by simp [StrictC2.ev]
  have h2 : ((t * (1 - t)) • StrictC2.ev 0 : E4) 1 = 0 := by simp [StrictC2.ev]
  have hg := lineH_isSpacetimeGeodesic h1 h2
  have h0 : lineH _ _ h1 h2 0 = gammaH t := by
    apply coord_injective
    show t • StrictC2.ev 0 + (0 : ℝ) • ((t * (1 - t)) • StrictC2.ev 0) = t • StrictC2.ev 0
    simp
  have hv : vel (E := E4) (lineH _ _ h1 h2) 0 = SG23Spec.vH t :=
    vel_of_chart (fun r => rfl) (lineH_hasDerivAt h1 h2 0)
  obtain ⟨hsub, heq⟩ := huniq _ univ hg (mem_univ 0) h0 hv
  exact ⟨hsub (mem_univ s), (heq (mem_univ s)).symm⟩

theorem chart_radialVar_H (s t : ℝ) :
    chart (SH.radialVar gammaH SG23Spec.vH s t) = (t + s * (t * (1 - t))) • StrictC2.ev 0 := by
  rw [(radialVar_H s t).2, lineH_chart, smul_smul, ← add_smul]

theorem hasDerivAt_slice_H (s r : ℝ) :
    HasDerivAt (fun r : ℝ => (r + s * (r * (1 - r))) • (StrictC2.ev 0 : E4))
      ((1 + s * (1 - 2 * r)) • (StrictC2.ev 0 : E4)) r := by
  have h : HasDerivAt (fun r : ℝ => r + s * (r * (1 - r))) (1 + s * (1 - 2 * r)) r := by
    have := (hasDerivAt_id' r).add (((hasDerivAt_id' r).mul
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r))).const_mul s)
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  exact h.smul_const _

theorem pos_slice_H {s t : ℝ} (hs : |s| < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + s * (1 - 2 * t) := by
  have hb : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm : |s * (1 - 2 * t)| < 1 := by
    rw [abs_mul]
    calc |s| * |1 - 2 * t| ≤ |s| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg s)
      _ < 1 := by rw [mul_one]; exact hs
  linarith [neg_abs_le (s * (1 - 2 * t))]

theorem vel_slice_H (s r : ℝ) : vel (E := E4) (SH.radialSlice gammaH SG23Spec.vH s) r =
    (1 + s * (1 - 2 * r)) • (StrictC2.ev 0 : E4) :=
  vel_of_chart (fun r => chart_radialVar_H s r) (hasDerivAt_slice_H s r)

theorem gA_slice_H (s r : ℝ) : SH.gA (SH.radialSlice gammaH SG23Spec.vH s)
    (vel (SH.radialSlice gammaH SG23Spec.vH s)) (vel (SH.radialSlice gammaH SG23Spec.vH s)) r =
    -(1 + s * (1 - 2 * r)) ^ 2 := by
  rw [gA_SH, vel_slice_H, Minkowski.eta_apply]; simp [StrictC2.ev]; ring

theorem properTime_slice_H {s : ℝ} (hs : |s| < 1) :
    SH.properTimeC2 (SH.radialSlice gammaH SG23Spec.vH s) 0 1 = 1 := by
  show (∫ t in (0 : ℝ)..1, √(-(SH.gA (SH.radialSlice gammaH SG23Spec.vH s)
    (vel (SH.radialSlice gammaH SG23Spec.vH s)) (vel (SH.radialSlice gammaH SG23Spec.vH s))
      t))) = 1
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 1 + s * (1 - 2 * t)) fun t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at ht
    simp only
    rw [gA_slice_H, neg_neg, Real.sqrt_sq (pos_slice_H hs ht').le]]
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t + s * (t - t ^ 2))
      (1 + s * (1 - 2 * x)) x := fun x _ => by
    have := (hasDerivAt_id' x).add (((hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2)).const_mul s)
    exact this.congr_deriv (by norm_num)
  rw [integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ =>
    1 + s * (1 - 2 * t)).intervalIntegrable 0 1)]
  ring

end HalfSpace

open HalfSpace ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

/-- **§7.2 negative control.** -/
theorem negative_tangential : SG23Spec.NegativeTangential := by
  have hrep : ∀ t, rep (chartAt E4 (gammaH t)) gammaH SG23Spec.vH = SG23Spec.vH := fun t =>
    rep_chart_SH gammaH SG23Spec.vH
  have hvH : ∀ r, HasDerivAt SG23Spec.vH ((1 - 2 * r) • (StrictC2.ev 0 : E4)) r := fun r => by
    have h : HasDerivAt (fun r : ℝ => r * (1 - r)) (1 - 2 * r) r := by
      have := (hasDerivAt_id' r).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r))
      exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
    exact h.smul_const _
  have hvel : ∀ t, vel (E := E4) gammaH t = StrictC2.ev 0 := vel_gammaH
  have hcov : ∀ t, SH.covDA gammaH SG23Spec.vH t = (1 - 2 * t) • (StrictC2.ev 0 : E4) := fun t => by
    rw [covDA_SH]; exact (hvH t).deriv
  have hq : ∀ t, SH.indexDensity gammaH SG23Spec.vH t = -(1 - 2 * t) ^ 2 := fun t => by
    simp only [LorentzSpacetimeC2.indexDensity, LorentzSpacetimeC2.riemA, gA_SH, hcov, riem_SH,
      Minkowski.eta_apply]
    simp [StrictC2.ev]
    ring
  refine ⟨gammaH_isSpacetimeGeodesic, fun t _ => ?_, by simp [SG23Spec.vH],
    by simp [SG23Spec.vH], fun t => ?_, fun t => ?_, ?_, ?_, fun s t => ⟨(radialVar_H s t).1,
    chart_radialVar_H s t⟩, fun s hs => ?_, ⟨fun _ => 0, fun s hs => ?_, rfl,
    hasDerivAt_const 0 0⟩⟩
  · rw [hrep t]
    exact (((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const).contDiffAt :
      ContDiffAt ℝ 1 (fun r : ℝ => (r * (1 - r)) • (StrictC2.ev 0 : E4)) t)
  · rw [gA_SH, hvel, Minkowski.eta_apply]; simp [StrictC2.ev]
  · show Minkowski.eta (StrictC2.ev 0) (vel gammaH t) < 0
    rw [hvel, Minkowski.eta_apply]; simp [StrictC2.ev]
  · intro h
    have := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [gA_SH, hvel, Minkowski.eta_apply] at this
    simp [SG23Spec.vH, StrictC2.ev] at this
    norm_num at this
  · show (∫ t in (0 : ℝ)..1, SH.indexDensity gammaH SG23Spec.vH t) = -(1 / 3)
    simp only [hq]
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (1 - 2 * t) ^ 3 / 6)
        (-(1 - 2 * x) ^ 2) x := fun x _ => by
      have := (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)).pow 3).div_const 6
      exact this.congr_deriv (by norm_num; ring)
    rw [integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ =>
      -(1 - 2 * t) ^ 2).intervalIntegrable 0 1)]
    norm_num
  · -- slices for `|s| < 1`
    have hcs : ∀ r, chart (SH.radialSlice gammaH SG23Spec.vH s r) =
        (r + s * (r * (1 - r))) • StrictC2.ev 0 := fun r => chart_radialVar_H s r
    refine ⟨fun t ht => ⟨?_, ?_, ?_, ?_⟩, (SH.radialVar_of_zero (by simp [SG23Spec.vH]) s).1,
      (SH.radialVar_of_zero (by simp [SG23Spec.vH]) s).1, properTime_slice_H hs⟩
    · rw [isOpenEmbedding_coord.isInducing.continuousAt_iff]
      have : coord ∘ SH.radialSlice gammaH SG23Spec.vH s =
          fun r => (r + s * (r * (1 - r))) • (StrictC2.ev 0 : E4) := funext hcs
      rw [this]
      exact (hasDerivAt_slice_H s t).continuousAt
    · have : (fun r => chartAt E4 (SH.radialSlice gammaH SG23Spec.vH s t)
          (SH.radialSlice gammaH SG23Spec.vH s r)) =
          fun r => (r + s * (r * (1 - r))) • (StrictC2.ev 0 : E4) := funext hcs
      rw [this]
      exact ((contDiff_id.add (contDiff_const.mul (contDiff_id.mul
        (contDiff_const.sub contDiff_id)))).smul contDiff_const).contDiffAt
    · rw [gA_slice_H]
      have := pos_slice_H hs ht
      nlinarith
    · show Minkowski.eta (StrictC2.ev 0) (vel (SH.radialSlice gammaH SG23Spec.vH s) t) < 0
      rw [vel_slice_H, Minkowski.eta_apply]
      simp [StrictC2.ev]
      linarith [pos_slice_H hs ht]
  · have hloc : (fun σ => SH.properTimeC2 (SH.radialSlice gammaH SG23Spec.vH σ) 0 1) =ᶠ[𝓝 s]
        fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with σ hσ
      exact properTime_slice_H (abs_lt.2 hσ)
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hloc

end SingularityLab.Geometry
