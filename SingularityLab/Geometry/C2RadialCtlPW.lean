import SingularityLab.Geometry.C2RadialTime
import SingularityLab.Geometry.SG23CtlSpec
import SingularityLab.Geometry.C2AlongBridge
import SingularityLab.Geometry.C2SpacetimeBridge

/-!
# SG-23 §6.2 nonempty negative-index branch in an actual plane wave

`S_pw = (PlaneWave.spacetime (fun _ => 2) contDiff_const).toC2` (same atlas, metric, time field,
lowered by the one-way smooth→`C²` bridge; all bridge identities are `rfl`), `γ = gamT`,
`V = sin(t/2) e_x` on `[0, 2π]`.  Actual `D_tV = (1/2)cos(t/2) e_x` (`Γ = 0` on the axis,
`Γ_axis`), `R(V,T)T = V` (`riem_eq`), `q_V = (−3 + 5 cos t)/8`, `I(V) = −3π/4`; the **general
SG-23 root `timelikeSecondVariation`** is applied to obtain actual `C¹` future-timelike
fixed-endpoint comparison curves with proper time `> 2π`.  No smooth `NonMaximal`/
`LengthVariation`/`SecondVariation` theorem is used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace PlaneWave

open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

theorem rep_pwT (G : ℝ → E4) (V : ℝ → E4) (t : ℝ) : rep (chartAt E4 (G t)) G V = V := by
  funext r
  show trD (chartAt E4 (G r)) (chartAt E4 (G t)) (G r) (V r) = V r
  rw [chartAt_eq, chartAt_eq, trD_self (mem_univ _)]
  rfl

theorem hasDerivAt_vPW (t : ℝ) :
    HasDerivAt SG23Spec.vPW (((1 / 2) * Real.cos (t / 2)) • ev 2) t := by
  have h0 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have h := (Real.hasDerivAt_sin (t / 2)).comp t h0
  have h2 := h.smul_const (ev 2 : E4)
  exact h2.congr_deriv (by rw [mul_comm])

theorem gamT_geo_pw : SG23Spec.Spw.IsSpacetimeGeodesic gamT univ := by
  have hg := isGeodesic_axisLine (q := fun _ : ℝ => (2 : ℝ)) contDiff_const (p := 0) (V := vT)
    (by simp) (by simp) (by simp [vT]) (by simp [vT])
  have he : (fun s : ℝ => (0 : E4) + s • vT) = gamT := funext fun s => by simp [gamT]
  rw [he] at hg
  exact (LorentzSpacetime.toC2_isSpacetimeGeodesic_iff _ gamT univ).2
    (isSpacetimeGeodesic_of_isGeodesic contDiff_const hg)

theorem gA_pw (G V W : ℝ → E4) (t : ℝ) :
    SG23Spec.Spw.gA G V W t = g (fun _ : ℝ => (2 : ℝ)) (G t) (V t) (W t) :=
  gA_eq (q := fun _ : ℝ => (2 : ℝ)) contDiff_const G V W t

theorem covDA_vPW (t : ℝ) :
    SG23Spec.Spw.covDA gamT SG23Spec.vPW t = ((1 / 2) * Real.cos (t / 2)) • ev 2 := by
  have h1 : (fun s => chartAt E4 (gamT t) (gamT s)) = gamT := funext fun s => chartAt_apply _ _
  unfold LorentzSpacetimeC2.covDA
  rw [h1, rep_pwT gamT SG23Spec.vPW t]
  show deriv SG23Spec.vPW t + (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).Γ (gamT t)
    (deriv gamT t) (SG23Spec.vPW t) = _
  rw [Γ_axis contDiff_const (gamT_two t) (gamT_three t), (hasDerivAt_vPW t).deriv]
  simp

theorem riemA_pw (t : ℝ) :
    SG23Spec.Spw.riemA gamT SG23Spec.vPW (vel gamT) (vel gamT) t = SG23Spec.vPW t := by
  show (metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).riem (chartAt E4 (gamT t) (gamT t))
    (SG23Spec.vPW t) (vel gamT t) (vel gamT t) = SG23Spec.vPW t
  rw [chartAt_apply, vel_gamT, riem_eq contDiff_const]
  ext k
  fin_cases k <;> simp [Rf, vT, SG23Spec.vPW, ev]

end PlaneWave

open PlaneWave
open Minkowski (E4 ev)
open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

/-- **§6.2 plane-wave control** (through the general negative-index root). -/
theorem control_planeWave : SG23Spec.ControlPlaneWave := by
  have hgeo := gamT_geo_pw
  have hC1 : C1Along gamT SG23Spec.vPW univ := fun t _ => by
    rw [rep_pwT gamT SG23Spec.vPW t]
    exact ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).smul contDiff_const).contDiffAt
  have hV0 : SG23Spec.vPW 0 = 0 := by simp [SG23Spec.vPW]
  have hV2 : SG23Spec.vPW (2 * Real.pi) = 0 := by
    simp [SG23Spec.vPW, mul_div_cancel_left₀ Real.pi (two_ne_zero' ℝ)]
  have hunit : ∀ t : ℝ, SG23Spec.Spw.gA gamT (vel gamT) (vel gamT) t = -1 := fun t =>
    (gamT_timelike (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).2.1
  have hfut : ∀ t : ℝ, SG23Spec.Spw.IsFutureVecC2 (gamT t) (vel gamT t) := fun t =>
    (gamT_timelike (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t).1.2
  have horth : ∀ t : ℝ, SG23Spec.Spw.gA gamT SG23Spec.vPW (vel gamT) t = 0 := fun t => by
    rw [gA_pw, vel_gamT, g_apply]; simp [vT, SG23Spec.vPW, ev]
  have hq : ∀ t : ℝ, SG23Spec.Spw.indexDensity gamT SG23Spec.vPW t = (-3 + 5 * Real.cos t) / 8 :=
    fun t => by
      simp only [LorentzSpacetimeC2.indexDensity]
      rw [gA_pw, gA_pw, covDA_vPW, riemA_pw, g_apply, g_apply]
      simp only [SG23Spec.vPW]
      simp [ev]
      have hc := Real.cos_sq (t / 2)
      have hs := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      nlinarith [hc, hs]
  have hI : SG23Spec.Spw.indexForm gamT SG23Spec.vPW 0 (2 * Real.pi) = -(3 * Real.pi / 4) := by
    show (∫ t in (0 : ℝ)..(2 * Real.pi), SG23Spec.Spw.indexDensity gamT SG23Spec.vPW t) = _
    simp only [hq]
    have hF : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
        (fun t : ℝ => (-3 * t + 5 * Real.sin t) / 8) ((-3 + 5 * Real.cos x) / 8) x := fun x _ => by
      have := ((((hasDerivAt_id' x).const_mul (-3)).add
        ((Real.hasDerivAt_sin x).const_mul 5)).div_const 8)
      exact this.congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hF ((by fun_prop : Continuous fun t : ℝ =>
      (-3 + 5 * Real.cos t) / 8).intervalIntegrable _ _)]
    simp [Real.sin_two_pi]
    ring
  obtain ⟨η, L, R, hη, hLa, hbR, -, hFP, hJP, hEP, hPT, hneg⟩ :=
    (timelikeSecondVariation (E := E4) (X := E4)) SG23Spec.Spw gamT univ SG23Spec.vPW 0
      (2 * Real.pi) hgeo (by positivity) (subset_univ _) hC1 (fun t _ => hunit t)
      (fun t _ => hfut t) hV0 hV2 (fun t _ => horth t)
  have hneg' := hneg (by rw [hI]; have := Real.pi_pos; linarith)
  refine ⟨hgeo, hC1, hV0, hV2, hunit, hfut, horth, covDA_vPW, riemA_pw, hq, hI, η, L, R, hη, hLa,
    hbR, hFP, hJP, hEP, hPT, ?_, ?_⟩
  swap
  · obtain ⟨ε, hε, h⟩ := hneg'
    refine ⟨ε, hε, fun s hs0 hsε => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h s hs0 hsε
    exact ⟨h1, h2, h3, by simpa using h4⟩
  obtain ⟨δ, hδ, -, -, -, L₁, hLd, hL₁0, hL₁d⟩ := hPT
  rw [hI, neg_neg] at hL₁d
  exact ⟨δ, hδ, L₁, hLd, hL₁0, hL₁d⟩

end SingularityLab.Geometry
