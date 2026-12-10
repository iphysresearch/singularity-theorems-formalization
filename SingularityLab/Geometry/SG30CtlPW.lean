import SingularityLab.Geometry.SG30Main
import SingularityLab.Geometry.SG30CtlSpec
import SingularityLab.Geometry.C2ConjCtlPW
import SingularityLab.Geometry.C2NullCtlPW

/-!
# SG-30 §8.1/§8.2/§8.5: the plane-wave controls through the SG-30 roots

The frozen SG-24/SG-25 controls supply the actual plane-wave data (geodesic, actual Jacobi field
`sin t e_x`, actual conjugacy `(0, π)`, unit/null norm, future direction).  The unit timelike axis is
fed to `unitTLConjugateLongerIn`, the null axis to `nullConjugateLongerIn` (both on `[a, 2π]`,
`a = 0` with the zero first piece and `a = −1` with an actual first piece, inside the actual open
`Cpw`); the doubled-speed axis `gamT2` gets its conjugacy `(0, π/2)` from the new positive-multiple
bridge `conjugateScaleProps` and its competitor from the full-speed root `causalConjugateLongerIn`.
Each competitor is then fed into the `LengthMaxIn` quantifier to refute maximality.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG30Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec
open _root_.SingularityLab.Geometry.LorentzSpacetimeC2
open Minkowski (E4 ev)

theorem cpw_isOpen : IsOpen Cpw :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

theorem gamT_zero (t : ℝ) : PlaneWave.gamT t 0 = t := by
  simp [PlaneWave.gamT, PlaneWave.vT]

theorem gamN_zero (t : ℝ) : PlaneWave.gamN t 0 = t := by
  simp [PlaneWave.gamN, PlaneWave.vN]

theorem mem_cpw_of {x : E4} (h1 : -1 ≤ x 0) (h2 : x 0 ≤ 2 * Real.pi) : x ∈ Cpw :=
  ⟨by linarith, by linarith⟩

/-- the actual length of the null axis on any ordered interval is `0`. -/
theorem gamN_properTime {a b : ℝ} (_hab : a ≤ b)
    (hnull : ∀ t : ℝ,
      SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (vel PlaneWave.gamN) t = 0) :
    SG23Spec.Spw.properTimeC2 PlaneWave.gamN a b = 0 := by
  unfold properTimeC2
  have hz : ∀ t ∈ uIcc a b,
      Real.sqrt (-(SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (vel PlaneWave.gamN) t))
        = 0 := by
    intro t _; rw [hnull t]; simp
  rw [intervalIntegral.integral_congr hz]
  simp

/-- the plane-wave block for the unit timelike axis. -/
theorem pwBlock_T {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a ≤ 0) : PWLongerBlock PlaneWave.gamT a := by
  obtain ⟨-, -, -, -, -, -, hconj, hunit, hfut, -⟩ := controlPWConjugate
  have hpi := Real.pi_pos
  have hC : ∀ t ∈ Icc a (2 * Real.pi), PlaneWave.gamT t ∈ Cpw := fun t ht =>
    mem_cpw_of (by rw [gamT_zero]; linarith [ht.1]) (by rw [gamT_zero]; exact ht.2)
  obtain ⟨d, hPW, hPWc, hda, hdb, hdC, -, hlt⟩ :=
    unitTLConjugateLongerIn SG23Spec.Spw Cpw cpw_isOpen PlaneWave.gamT univ a (2 * Real.pi) 0
      Real.pi hconj.1 (subset_univ _) ha0 (by linarith) hconj (fun t _ => hunit t)
      (fun t _ => hfut t) hC
  refine ⟨hC, ⟨d, hPW, hda, hdb, hdC, hlt⟩, fun hLM => ?_⟩
  have hle := hLM.2.2 d a (2 * Real.pi) hPWc hdC hda hdb
  linarith

/-- the plane-wave block for the null axis. -/
theorem pwBlock_N {a : ℝ} (ha1 : -1 ≤ a) (ha0 : a ≤ 0) : PWLongerBlock PlaneWave.gamN a := by
  obtain ⟨hgeo, -, -, -, -, -, -, hconj, hvel, hev0, hnull, hfut, -, -⟩ := controlPWNullConjugate
  have hpi := Real.pi_pos
  have hC : ∀ t ∈ Icc a (2 * Real.pi), PlaneWave.gamN t ∈ Cpw := fun t ht =>
    mem_cpw_of (by rw [gamN_zero]; linarith [ht.1]) (by rw [gamN_zero]; exact ht.2)
  obtain ⟨d, hPW, hPWc, hda, hdb, hdC, h0, hpos⟩ :=
    nullConjugateLongerIn SG23Spec.Spw Cpw cpw_isOpen PlaneWave.gamN univ a (2 * Real.pi) 0
      Real.pi hgeo (subset_univ _) ha0 (by linarith) hconj (by rw [hvel 0]; exact hev0)
      (hnull 0) (fun t _ => hfut t) hC
  refine ⟨hC, ⟨d, hPW, hda, hdb, hdC, by rw [h0]; exact hpos⟩, fun hLM => ?_⟩
  have hle := hLM.2.2 d a (2 * Real.pi) hPWc hdC hda hdb
  linarith

/-- §8.1 **plane-wave unit timelike axis**. -/
theorem controlPWTimelike30 : ControlPWTimelike30 := by
  obtain ⟨-, -, -, -, -, -, hconj, hunit, -, -⟩ := controlPWConjugate
  have hpi := Real.pi_pos
  refine ⟨cpw_isOpen, hconj, ?_, ?_, pwBlock_T (by norm_num) le_rfl, pwBlock_T le_rfl (by norm_num)⟩
  · rw [properTimeC2_geodesic SG23Spec.Spw (γ := PlaneWave.gamT) (by linarith) (fun t _ => hunit t)]
    ring
  · rw [properTimeC2_geodesic SG23Spec.Spw (γ := PlaneWave.gamT) (by linarith) (fun t _ => hunit t)]
    ring

/-- §8.1 **plane-wave null axis**. -/
theorem controlPWNull30 : ControlPWNull30 := by
  obtain ⟨-, -, -, -, -, -, -, hconj, -, -, hnull, -, -, -⟩ := controlPWNullConjugate
  have hpi := Real.pi_pos
  exact ⟨hconj, gamN_properTime (by linarith) hnull, gamN_properTime (by linarith) hnull,
    pwBlock_N (by norm_num) le_rfl, pwBlock_N le_rfl (by norm_num)⟩

/-- §8.2 **non-unit timelike speed** through the new bridge and the full-speed root. -/
theorem controlPWNonUnit30 : ControlPWNonUnit30 := by
  obtain ⟨-, -, -, -, -, -, hconj, hunit, hfut, -⟩ := controlPWConjugate
  have hpi := Real.pi_pos
  have hgeoT := hconj.1
  obtain ⟨hgeo2, -, -, hconjS⟩ :=
    conjugateScaleProps SG23Spec.Spw PlaneWave.gamT univ 2 two_pos hgeoT
  have hfun : (fun s => PlaneWave.gamT (2 * s)) = gamT2 := rfl
  have hpre : ((fun s : ℝ => 2 * s) ⁻¹' (univ : Set ℝ)) = univ := preimage_univ
  have hconj2 : SG23Spec.Spw.IsConjugateAlong gamT2 univ 0 (Real.pi / 2) := by
    have h := hconjS 0 Real.pi hconj
    rw [hfun, hpre, zero_div] at h
    exact h
  have hgeo2' : SG23Spec.Spw.IsSpacetimeGeodesic gamT2 univ := by
    rw [hfun, hpre] at hgeo2; exact hgeo2
  have hgA : ∀ t : ℝ, SG23Spec.Spw.gA gamT2 (vel gamT2) (vel gamT2) t = -4 := by
    intro t
    have h := SG23Spec.Spw.gA_comp_affine PlaneWave.gamT 2 0 t
    simp only [add_zero] at h
    rw [show gamT2 = fun s => PlaneWave.gamT (2 * s) from rfl, h, hunit]
    norm_num
  have hPT : SG23Spec.Spw.properTimeC2 gamT2 0 Real.pi = 2 * Real.pi := by
    have h := SG23Spec.Spw.properTimeC2_comp_mul PlaneWave.gamT two_pos 0 (2 * Real.pi)
    rw [zero_div, show 2 * Real.pi / 2 = Real.pi by ring, hfun] at h
    rw [h, properTimeC2_geodesic SG23Spec.Spw (γ := PlaneWave.gamT) (by linarith)
      (fun t _ => hunit t)]
    ring
  have hC : ∀ t ∈ Icc 0 Real.pi, gamT2 t ∈ Cpw := fun t ht =>
    mem_cpw_of (by show -1 ≤ PlaneWave.gamT (2 * t) 0; rw [gamT_zero]; linarith [ht.1])
      (by show PlaneWave.gamT (2 * t) 0 ≤ 2 * Real.pi; rw [gamT_zero]; linarith [ht.2])
  -- the actual nonzero future causal piece of the doubled-speed axis
  have hccT : SG23Spec.Spw.CCPiece PlaneWave.gamT 0 (2 * Real.pi) :=
    TLPiece.cc ⟨by linarith, futureTimelike_geodesic SG23Spec.Spw hgeoT (subset_univ _)
      (fun t _ => hunit t) (fun t _ => hfut t)⟩
  have hcc2 : SG23Spec.Spw.CCPiece gamT2 0 Real.pi := by
    have h := CCPiece.comp_affine (S := SG23Spec.Spw) (m := 0) hccT two_pos
    simp only [add_zero, sub_zero, zero_div] at h
    rw [show 2 * Real.pi / 2 = Real.pi by ring] at h
    exact h
  obtain ⟨d, hPW, hPWc, hda, hdb, hdC, hlt⟩ :=
    causalConjugateLongerIn SG23Spec.Spw Cpw cpw_isOpen gamT2 univ 0 Real.pi 0 (Real.pi / 2)
      hgeo2' (subset_univ _) hcc2 le_rfl (by linarith) hconj2 hC
  refine ⟨hconj2, hgA, hPT, hC, ⟨d, hPW, hda, hdb, hdC, by rw [← hPT]; exact hlt⟩, fun hLM => ?_⟩
  have hle := hLM.2.2 d 0 Real.pi hPWc hdC hda hdb
  linarith

/-- §8.5 **endpoint boundary** (family statement only). -/
theorem controlPWEndpoint30 : ControlPWEndpoint30 := by
  obtain ⟨-, -, -, -, -, -, hconj, hunit, -, -⟩ := controlPWConjugate
  have hpi := Real.pi_pos
  refine ⟨negativeEndConjugate, ?_⟩
  rw [properTimeC2_geodesic SG23Spec.Spw (γ := PlaneWave.gamT) (by linarith) (fun t _ => hunit t)]
  ring

end SG30Spec

end SingularityLab.Geometry
