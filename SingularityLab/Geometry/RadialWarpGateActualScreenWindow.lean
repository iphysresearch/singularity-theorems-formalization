import SingularityLab.Geometry.RadialWarpGateEndpointIdentification
import SingularityLab.Geometry.RadialWarpScreenInitial
import SingularityLab.Geometry.G2FrameCompletion

/-! Same actual restricted-spacetime dictionaries and genuine legal-window uniqueness matching of the prescribed actual parallel fields with the actual common augmented family. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow
open Set Filter Topology Matrix MatrixODE ControlProfile
open Minkowski (E4)
open Augmented ScreenInitial GateEndpointIdentification

variable (V : Set E4) (hV : IsOpen V) (hVG : V ⊆ good)
variable [Nonempty (OpenMetric.Carrier (restrictedMetric V hV hVG))]

abbrev ActualCarrier := OpenMetric.Carrier (restrictedMetric V hV hVG)
abbrev actualS := restrictedSpacetime V hV hVG

/-- Whole actual raw curve and its actual preferred-chart velocity. -/
theorem raw_vel (G : ℝ → ActualCarrier V hV hVG) :
    vel (E := E4) G = deriv (fun s => (G s : E4)) := rfl

/-- This contracts the SAME metric, not an independent model metric. -/
theorem actual_gA (G : ℝ → ActualCarrier V hV hVG) (e f : ℝ → E4) (s : ℝ) :
    (actualS V hV hVG).toC2.gA G e f s = metric.g (G s : E4) (e s) (f s) := rfl

theorem actual_riemA (G : ℝ → ActualCarrier V hV hVG)
    (e f z : ℝ → E4) (s : ℝ) :
    (actualS V hV hVG).toC2.riemA G e f z s =
      metric.riem (G s : E4) (e s) (f s) (z s) := rfl

/-- A C² parallel field gives the ACTUAL raw derivative equation. The whole
rep_chart_id dictionary is consumed by spacetime_parallelAt_iff first. -/
theorem actual_parallel_hasDerivAt
    {G : ℝ → ActualCarrier V hV hVG} {e : ℝ → E4} {D : Set ℝ}
    (he : (actualS V hV hVG).toC2.IsParallelAlong G e D)
    {s : ℝ} (hs : s ∈ D) :
    HasDerivAt e (-metric.Γ (G s : E4)
      (deriv (fun r => (G r : E4)) s) (e s)) s := by
  have hsm := ((actualS V hV hVG).toC2_parallelAt_iff G e s).mp (he s hs)
  have hp := (OpenMetric.spacetime_parallelAt_iff (restrictedMetric V hV hVG)
    timeVector (restrictedMetric_time_cont V hV hVG)
    (fun _ hz => restrictedMetric_time_timelike V hV hVG hz) G e s).mp hsm
  apply hp.1.hasDerivAt.congr_deriv
  change deriv e s = -metric.Γ (G s : E4)
    (deriv (fun r => (G r : E4)) s) (e s)
  exact eq_neg_of_add_eq_zero_left hp.2

/-- Literal actual two-field tidal tensor equals the augmented raw contraction. -/
theorem actual_tidalA_pack (G : ℝ → ActualCarrier V hV hVG)
    (e : Fin 2 → ℝ → E4) (s : ℝ) :
    (actualS V hV hVG).toC2.tidalA G e s =
      stateTidal (pack (fun r => (G r : E4)) (e 0) (e 1) s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LorentzSpacetimeC2.tidalA, actual_gA, actual_riemA,
      raw_vel, stateTidal, stateScreen, pack]

/-- Existing actual global parallel IVP, with the prescribed initial pair. -/
theorem exists_actual_parallel_pair
    {G : ℝ → ActualCarrier V hV hVG}
    (hG : (actualS V hV hVG).toC2.IsSpacetimeGeodesic G univ)
    (t0 : ℝ) (v : Fin 2 → E4) :
    ∃ e : Fin 2 → ℝ → E4,
      (∀ i,(actualS V hV hVG).toC2.IsParallelAlong G (e i) univ) ∧
      ∀ i,e i t0=v i := by
  have hex := fun i : Fin 2 =>
    (actualS V hV hVG).toC2.exists_parallelAlong hG (mem_univ t0) (v i)
  choose e hpar hinit using hex
  exact ⟨e,hpar,hinit⟩

/-- Equality of ACTUAL finite integrals only needs equality on their legal window. -/
theorem sixMatrix_congr_window {K J : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (χ : ℝ → ℝ) (A B ω : ℝ) (hK : EqOn K J (uIcc A B)) :
    tidalSixMatrix K χ A B ω = tidalSixMatrix J χ A B ω := by
  ext i j
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (fun T => tidalPair T (tidalSixBasis χ A B ω i s)
    (tidalSixBasis χ A B ω j s) (tidalSixBasisPrime χ (deriv χ) A B ω i s)
      (tidalSixBasisPrime χ (deriv χ) A B ω j s)) (hK hs)

/-- The actual prescribed parallel pack equals the actual family ONLY on the
common legal interval. No whole-function equality outside it is asserted. -/
theorem actual_pack_matches_family
    {P : Set State} {ψ : State → ℝ → State} {q : State}
    (hq : q ∈ P)
    (hsol : ∀ z ∈ P, ψ z 0=z ∧
      (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), ψ z t ∈ stateDomain) ∧
      ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12),
        HasDerivAt (ψ z) (field (ψ z t)) t)
    {G : ℝ → ActualCarrier V hV hVG} {e : Fin 2 → ℝ → E4}
    (hG : (actualS V hV hVG).toC2.IsSpacetimeGeodesic G univ)
    (hpar : ∀ i,(actualS V hV hVG).toC2.IsParallelAlong G (e i) univ)
    (h0 : pack (fun r => (G r : E4)) (e 0) (e 1) 0=q) :
    EqOn (ψ q) (pack (fun r => (G r : E4)) (e 0) (e 1))
      (Ioo (-1 : ℝ) (pulseLength+12)) := by
  have hsm := ((actualS V hV hVG).toC2_isSpacetimeGeodesic_iff G univ).mp hG
  letI : Nonempty (OpenMetric.Carrier (metric.restrictDomain V hV
      (fun _ hz => (hVG hz).1))) := by
    change Nonempty (ActualCarrier V hV hVG)
    infer_instance
  have hraw : metric.IsGeodesic (fun r => (G r : E4)) univ :=
    ((LorentzMetric.restrictDomain_isGeodesic_iff metric V hV
      (fun _ hz => (hVG hz).1)).mp
      ((OpenMetric.spacetime_geodesic_iff (restrictedMetric V hV hVG) timeVector
        (restrictedMetric_time_cont V hV hVG)
        (fun _ hz => restrictedMetric_time_timelike V hV hVG hz)).mp hsm)).1
  have hL : 0 < pulseLength+12 := by
    have hL : 0<pulseLength := by unfold pulseLength; positivity
    linarith
  have heq := solution_eq_actual_pack isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hsol q hq).2.1 t (Ioo_subset_Icc_self ht))
    (hsol q hq).2.2 hraw
    (fun s hs => actual_parallel_hasDerivAt V hV hVG (hpar 0) hs)
    (fun s hs => actual_parallel_hasDerivAt V hV hVG (hpar 1) hs)
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) (pulseLength+12) from ⟨by norm_num,hL⟩)
    (mem_univ 0) ((hsol q hq).1.trans h0.symm)
  simpa only [inter_univ] using heq

/-- Actual normalized negative sixQ, after matching the actual normalized curve
and the prescribed pulled-back pair. The input hnegative belongs only to this
local intermediate lemma; the final constructor derives it from the canonical
reference family, never from N or a final witness field. -/
theorem actual_normalized_matrix_negative
    {P : Set State} {ψ : State → ℝ → State} {q : State}
    (hq : q ∈ P)
    (hsol : ∀ z ∈ P, ψ z 0=z ∧
      (∀ t ∈ Icc (-1 : ℝ) (pulseLength+12), ψ z t ∈ stateDomain) ∧
      ∀ t ∈ Ioo (-1 : ℝ) (pulseLength+12),
        HasDerivAt (ψ z) (field (ψ z t)) t)
    (hnegative : presetSixQ ψ q < -1/4)
    {G : ℝ → ActualCarrier V hV hVG} {e : Fin 2 → ℝ → E4}
    (hG : (actualS V hV hVG).toC2.IsSpacetimeGeodesic G univ)
    (hpar : ∀ i,(actualS V hV hVG).toC2.IsParallelAlong G (e i) univ)
    (h0 : pack (fun r => (G r : E4)) (e 0) (e 1) 0=q) :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix ((actualS V hV hVG).toC2.tidalA G e)
        (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11)
        (2*(pulseLength+2)) *ᵥ rotatingSixCoefficients)<0 := by
  have heq := actual_pack_matches_family V hV hVG hq hsol hG hpar h0
  have hK : EqOn ((actualS V hV hVG).toC2.tidalA G e) (actualK ψ q)
      (uIcc 9 (pulseLength+11)) := by
    intro s hs
    have hLs : s ∈ Ioo (-1 : ℝ) (pulseLength+12) := by
      rw [uIcc_of_le (by
        have hL : 0<pulseLength := by unfold pulseLength; positivity
        linarith)] at hs
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rw [actual_tidalA_pack V hV hVG]
    exact congrArg stateTidal (heq hLs).symm
  rw [sixMatrix_congr_window _ _ _ _ hK]
  change presetSixQ ψ q<0
  linarith

end SingularityLab.Geometry.RadialWarp.ControlledTube.GateActualScreenWindow
