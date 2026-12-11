import SingularityLab.Geometry.SG28Strict

/-!
# SG-28 M3: the two actual radial curves consumed by the corner root (contract §6)

* `vel_shift`, `gA_shift`, `ccPiece_shift`, `properTime_shift`: the unit-shifted curve
  `t ↦ r (t - 1)` of a `C¹` piece on `[a,b]` is a `C¹` piece on `[a+1,b+1]` with the same actual
  velocity after the shift, the same actual `gA` and the same actual proper time.
* `radialChainProps`: on the same SG-27 data, for `x, z, y ∈ U` with `Rel0(x,z)`, `Rel0(z,y)` and
  all three points distinct, the actual radials `radial(x,z)` and `radial(z,y)`, shifted and
  spliced, are an actual two-piece corner curve; when their actual join velocities are not
  positive multiples, the §4 root gives
  `rho_x(z) + rho_z(y) < rho_x(y)`, `RelT(x,y)`, and the actual radial `radial(x,y)` as a strictly
  longer future timelike competitor of actual length `rho_x(y)`.

The pieces, endpoints, join, domain and velocities are constructed from the frozen SG-27 radial
data; nothing here takes a caller certificate.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E} {p : X} {ro ri : ℝ}


/-- The shifted curve reads the base curve one unit earlier. -/
theorem shift_apply (r : ℝ → X) (t : ℝ) : shift r t = r (t - 1) := rfl

/-- The actual velocity of the unit-shifted curve is the velocity of the base curve one unit
earlier. -/
theorem vel_shift (r : ℝ → X) (t : ℝ) :
    vel (E := E) (shift r) t = vel (E := E) r (t - 1) := by
  unfold vel
  have hfun : (fun s => chartAt E (shift r t) (shift r s)) =
      (fun s => chartAt E (r (t - 1)) (r (s - 1))) := by
    funext s
    rfl
  rw [hfun]
  exact deriv_comp_sub_const (f := fun u => chartAt E (r (t - 1)) (r u)) (a := 1) (x := t)



/-- The actual `gA` of the unit-shifted curve is that of the base curve one unit earlier. -/
theorem gA_shift (r : ℝ → X) (t : ℝ) :
    S.gA (shift r) (vel (E := E) (shift r)) (vel (E := E) (shift r)) t =
      S.gA r (vel (E := E) r) (vel (E := E) r) (t - 1) := by
  simp only [gA, vel_shift, shift_apply]

/-- The unit shift of a `C¹` piece is a `C¹` piece on the shifted interval. -/
theorem ccPiece_shift {r : ℝ → X} {a b : ℝ} (h : S.CCPiece r a b) :
    S.CCPiece (shift r) (a + 1) (b + 1) := by
  refine ⟨by linarith [h.1], fun t ht => ?_⟩
  have ht' : t - 1 ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hcont, hcd, hv0, hgA, hF⟩ := h.2 (t - 1) ht'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (x := t) (f := fun s : ℝ => s - 1) hcont
      (continuousAt_id.sub continuousAt_const)

  · have hdiff : ContDiffAt ℝ 1 (fun s : ℝ => s - 1) t :=
      contDiffAt_id.sub contDiffAt_const
    simpa [Function.comp_def, shift_apply] using hcd.comp t hdiff
  · rw [vel_shift]; exact hv0
  · rw [gA_shift]; exact hgA
  · simp only [IsFutureVecC2, vel_shift, shift_apply]; exact hF

/-- The actual proper time of the unit shift equals that of the base piece. -/
theorem properTime_shift {r : ℝ → X} {a b : ℝ} :
    S.properTimeC2 (shift r) (a + 1) (b + 1) = S.properTimeC2 r a b := by
  unfold properTimeC2
  have hg : ∀ t, S.gA (shift r) (vel (E := E) (shift r)) (vel (E := E) (shift r)) t =
      S.gA r (vel (E := E) r) (vel (E := E) r) (t - 1) := fun t => gA_shift r t
  simp only [hg]
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun u => Real.sqrt (-(S.gA r (vel (E := E) r) (vel (E := E) r) u)))
    (a := a + 1) (b := b + 1) (d := 1)]
  have ha : a + 1 - 1 = a := by ring
  have hb : b + 1 - 1 = b := by ring
  rw [ha, hb]



/-- §6 block `RadialChainProps`: the two actual radial curves spliced, consumed by the §4 root. -/
theorem radialChainProps (hdata : LocalCausalDataProps S e he p ρ κ ro ri Φ)
    (hPWC : PWCausalCompareProps S e he (e p) ro Φ)
    (hRM : RadialMaxProps S e he (e p) ro ri Φ) :
    RadialChainProps S e he (e p) ro ri Φ := by
  have hdata' : LocalCausalDataProps S e he p ρ κ ro ri Φ := hdata
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, -, -, -, hUR, hT₀, -⟩ := hdata
  have hCS := cornerStrictProps (S := S) (e := e) (he := he) (p := p) (ρ := ρ) (κ := κ)
    (ro := ro) (ri := ri) (Φ := Φ) hdata' hPWC hRM

  intro x hx z hz y hy h0xz h0zy hxz hzy hnot
  have hxR : x ∈ chartBallSet e (e p) ro := hUR hx
  have hzR : z ∈ chartBallSet e (e p) ro := hUR hz
  have hyR : y ∈ chartBallSet e (e p) ro := hUR hy
  have hwxz : logVec e Φ x z ≠ 0 := by
    intro h0
    have h1 := log_exp hL hxR.2 hzR.2
    rw [show Φ (e x) (e z) = 0 from h0, expRead_zero hZ (ball_r_sub hL hxR.2)] at h1
    exact hxz (e.injOn hxR.1 hzR.1 h1)
  have hwzy : logVec e Φ z y ≠ 0 := by
    intro h0
    have h1 := log_exp hL hzR.2 hyR.2
    rw [show Φ (e z) (e y) = 0 from h0, expRead_zero hZ (ball_r_sub hL hzR.2)] at h1
    exact hzy (e.injOn hzR.1 hyR.1 h1)
  obtain ⟨hr0, hr1, hrR, hrL, hrc, hrt, -, -⟩ := hRM x hx z hz h0xz
  obtain ⟨hs0, hs1, hsR, hsL, hsc, hst, -, -⟩ := hRM z hz y hy h0zy
  have hP0 : S.CCPiece (S.radialC e Φ x z) 0 1 := hrc hwxz
  have hP1 : S.CCPiece (shift (S.radialC e Φ z y)) 1 2 := by
    have h := ccPiece_shift (S := S) (r := S.radialC e Φ z y) (a := 0) (b := 1) (hsc hwzy)
    have h12 : (0 : ℝ) + 1 = 1 := by ring
    have h22 : (1 : ℝ) + 1 = 2 := by ring
    rw [h12, h22] at h
    exact h

  have hjoin : S.radialC e Φ x z 1 = shift (S.radialC e Φ z y) 1 := by
    rw [shift_apply]
    have h1 : (1 : ℝ) - 1 = 0 := by ring
    rw [h1, hr1, hs0]
  have hR0 : ∀ t ∈ Icc (0 : ℝ) 1, S.radialC e Φ x z t ∈ chartBallSet e (e p) ro := hrR
  have hR1 : ∀ t ∈ Icc (1 : ℝ) 2, shift (S.radialC e Φ z y) t ∈ chartBallSet e (e p) ro := by
    intro t ht
    rw [shift_apply]
    exact hsR (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hxz' : S.radialC e Φ x z 0 ≠ S.radialC e Φ x z 1 := by
    rw [hr0, hr1]; exact hxz
  have hzy' : shift (S.radialC e Φ z y) 1 ≠ shift (S.radialC e Φ z y) 2 := by
    rw [shift_apply, shift_apply]
    have h1 : (1 : ℝ) - 1 = 0 := by ring
    have h2 : (2 : ℝ) - 1 = 1 := by ring
    rw [h1, h2, hs0, hs1]
    exact hzy
  have hx' : S.radialC e Φ x z 0 = x := hr0
  have hy' : shift (S.radialC e Φ z y) 2 = y := by
    rw [shift_apply]
    have h2 : (2 : ℝ) - 1 = 1 := by ring
    rw [h2, hs1]
  have hentry := hCS (S.radialC e Φ x z) (shift (S.radialC e Φ z y)) 0 1 2
    (by norm_num) (by norm_num) hP0 hP1 hjoin hR0 hR1 (by rw [hr0]; exact hx)
    (by rw [shift_apply]; rw [show (2:ℝ) - 1 = 1 by ring, hs1]; exact hy)
    hxz' hzy' hnot

  have hL0 : S.properTimeC2 (S.radialC e Φ x z) 0 1 = S.logRho e he Φ x z := hrL
  have hL1 : S.properTimeC2 (shift (S.radialC e Φ z y)) 1 2 = S.logRho e he Φ z y := by
    have h := properTime_shift (S := S) (r := S.radialC e Φ z y) (a := 0) (b := 1)
    have h1 : (0 : ℝ) + 1 = 1 := by ring
    have h2 : (1 : ℝ) + 1 = 2 := by ring
    rw [h1, h2] at h
    rw [h, hsL]
  obtain ⟨hpw, hsum, hlt, hT, hrTL, hrLen, hrIn⟩ := hentry
  rw [hx', hy'] at hlt hT hrTL hrLen hrIn
  rw [hsum, hL0, hL1] at hlt
  have hgoal : S.properTimeC2 (splice (S.radialC e Φ x z) (shift (S.radialC e Φ z y)) 1) 0 2 <
      S.logRho e he Φ x y := by
    rw [hsum, hL0, hL1]
    exact hlt
  exact ⟨by rw [hsum, hL0, hL1], hgoal, hT, hrTL, hrLen, hrIn⟩





end LorentzSpacetimeC2

end SingularityLab.Geometry

