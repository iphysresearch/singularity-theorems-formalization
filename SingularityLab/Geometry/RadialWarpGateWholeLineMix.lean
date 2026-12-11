import SingularityLab.Geometry.RadialWarpGateActualScreenWindow

/-! All prescribed actual complete unit timelike and nonzero future null test lines of one actual positive gated radius satisfy the frozen original-six right branch. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
open Set Matrix MatrixODE ControlProfile
open Minkowski (E4)
open Augmented ScreenInitial GateEndpointIdentification GateActualScreenWindow CosmicCoverage

attribute [local instance] gateCarrier_nonempty

private theorem exactGateNonempty (ε : ℝ) :
    Nonempty (OpenMetric.Carrier (restrictedMetric (carrierSet ε)
      (isOpen_carrierSet ε) (carrierSet_subset_good ε))) :=
  restrictedCarrier_nonempty (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) (carrierSet_nonempty ε)
attribute [local instance] exactGateNonempty

/-- Uniform physical input from actual reference stability AND actual cap
rigidity. Every curve is an actual complete future causal line of this SAME S.
The pulled-back pair is normalized; an original unit-TL frame is NOT asserted
for the norm-minus-lambda-squared normalized curve. -/
theorem exists_gate_two_screen_negative :
    ∃ ε : ℝ,0<ε ∧ ∀ G : ℝ → GateCarrier ε,
      (gateSpacetime ε).toC2.IsSpacetimeGeodesic G univ →
      (∀ s,(gateSpacetime ε).toC2.C2ConeAt (G s) (vel (E:=E4) G s)) →
      ∃ (t0 scale : ℝ) (e : Fin 2 → ℝ → E4), 0<scale ∧
        (∀ i,(gateSpacetime ε).toC2.IsParallelAlong G (e i) univ) ∧
        (∀ i,(gateSpacetime ε).toC2.gA G (vel G) (e i) t0=0) ∧
        (∀ i j,(gateSpacetime ε).toC2.gA G (e i) (e j) t0=if i=j then 1 else 0) ∧
        rotatingSixCoefficients ⬝ᵥ
          (tidalSixMatrix ((gateSpacetime ε).toC2.tidalA
            (fun s => G (scale*s+t0)) (fun i s => e i (scale*s+t0)))
            (tidalUnitRampCutoff pulseLength) 9 (pulseLength+11)
            (2*(pulseLength+2)) *ᵥ rotatingSixCoefficients)<0 := by
  obtain ⟨U,P,ψ,hUo,hbase,hLc,hPo,hcan,hPdom,hsol,hinput⟩ :=
    exists_actual_negative_screen_lift
  obtain ⟨ε,hε,hforce⟩ := gate_complete_line_initial_state_in_neighborhood U hUo hbase
  refine ⟨ε,hε,?_⟩
  intro G hG hC
  have hsm := ((gateSpacetime ε).toC2_isSpacetimeGeodesic_iff G univ).mp hG
  have hCs : ∀ s,(gateSpacetime ε).CCone (G s) (vel (E:=E4) G s) :=
    fun s => ((gateSpacetime ε).toC2_causalVelocity_iff G s).mp (hC s)
  obtain ⟨t0,ht0,hU⟩ := hforce G hsm hCs
  obtain ⟨hraw,hfuture⟩ := restricted_parent_data (carrierSet ε)
    (isOpen_carrierSet ε) (carrierSet_subset_good ε) hsm hCs
  let p : Initial := initialStateAt (G t0:E4) (vel (E:=E4) G t0)
  let scale : ℝ := normalizingScale (G t0:E4) (vel (E:=E4) G t0)
  have hfuture0 : futureCausal (G t0:E4) (vel (E:=E4) G t0) := hfuture t0
  have hx : radiusSquare (G t0:E4)=1 := by
    have hh := exp_twice_cosmicTime (hraw.mem_U t0 (mem_univ t0))
    rw [ht0,mul_zero,Real.exp_zero] at hh
    exact hh.symm
  have hpdata := initialStateAt_mem_of_unitSlice hx hfuture0
  have hpK : p ∈ K := hpdata.1
  have hpU : p ∈ U := hU
  obtain ⟨hpin,hperp,hon,hneg⟩ := hinput p ⟨hpU,hpK⟩
  have hpos : 0<scale := normalizingScale_pos (hraw.mem_U t0 (mem_univ t0)) hfuture0
  have hscale : scale • vel (E:=E4) G t0=velocity p := hpdata.2
  obtain ⟨e,hpar,hinit⟩ := exists_actual_parallel_pair (carrierSet ε)
    (isOpen_carrierSet ε) (carrierSet_subset_good ε) hG t0 (screens p)
  have hke : ∀ i,(gateSpacetime ε).toC2.gA G (vel G) (e i) t0=0 := by
    intro i
    have hh : scale*((gateSpacetime ε).toC2.gA G (vel G) (e i) t0)=0 := by
      change scale*metric.g (G t0:E4) (vel (E:=E4) G t0) (e i t0)=0
      rw [hinit i]
      calc
        scale*metric.g (G t0:E4) (vel (E:=E4) G t0) (screens p i) =
            metric.g (G t0:E4) (scale • vel (E:=E4) G t0) (screens p i) := by
          simp only [map_smul,_root_.smul_apply,smul_eq_mul]
        _ = 0 := by rw [hscale]; exact hperp i
    exact (mul_eq_zero.mp hh).resolve_left hpos.ne'
  have hee : ∀ i j,(gateSpacetime ε).toC2.gA G (e i) (e j) t0=
      if i=j then 1 else 0 := by
    intro i j
    change metric.g (G t0:E4) (e i t0) (e j t0)=_
    rw [hinit i,hinit j]
    exact hon i j
  let Ghat : ℝ → GateCarrier ε := fun s => G (scale*s+t0)
  let ehat : Fin 2 → ℝ → E4 := fun i s => e i (scale*s+t0)
  have hGhat : (gateSpacetime ε).toC2.IsSpacetimeGeodesic Ghat univ := by
    simpa only [preimage_univ] using hG.comp_affine' hpos.ne' t0
  have hparhat : ∀ i,(gateSpacetime ε).toC2.IsParallelAlong Ghat (ehat i) univ := by
    intro i
    have hh := (hpar i).comp_affine' hG scale t0
    convert! hh using 1 <;> simp only [preimage_univ,Ghat,ehat] <;> rfl
  have hvelhat : deriv (fun s => (Ghat s:E4)) 0=velocity p := by
    change vel (E:=E4) (fun s => G (scale*s+t0)) 0=velocity p
    rw [LorentzSpacetimeC2.vel_comp_affine_local,mul_zero,zero_add,hscale]
  have hpack : pack (fun s => (Ghat s:E4)) (ehat 0) (ehat 1) 0=lift p := by
    change (((G (scale*0+t0):E4),deriv (fun s => (Ghat s:E4)) 0),
      (e 0 (scale*0+t0),e 1 (scale*0+t0)))=((p.1,velocity p),(E0 p,E1 p))
    rw [mul_zero,zero_add,hvelhat,hinit 0,hinit 1]
    simp only [screens,Fin.isValue,reduceIte,one_ne_zero]
    rfl
  have hhat := actual_normalized_matrix_negative (carrierSet ε)
    (isOpen_carrierSet ε) (carrierSet_subset_good ε) hpin hsol hneg hGhat hparhat hpack
  exact ⟨t0,scale,e,hpos,hpar,hke,hee,hhat⟩

/-- NO ARGUMENTS. Every actual complete unit-timelike or nonzero null test
line uses the original matrix right branch. The full timelike third normal is
constructed on the ORIGINAL unit curve; its first two normals are preserved.
The same cutoff/frequency were fixed before every Jacobi solution and focal
point. The actual gate radius is derived, not an abstract witness control. -/
theorem exists_gate_wholeLineMix :
    ∃ ε : ℝ,0<ε ∧ G3WholeLine.WholeLineMix (gateSpacetime ε).toC2
      (tidalUnitRampCutoff pulseLength) (2*(pulseLength+2)) := by
  letI : Fact (Module.finrank ℝ E4=4) := ⟨Minkowski.finrank_E4⟩
  obtain ⟨ε,hε,hpair⟩ := exists_gate_two_screen_negative
  have hAB : (9 : ℝ)<pulseLength+11 := by
    have hL : 0<pulseLength := by unfold pulseLength; positivity
    linarith
  refine ⟨ε,hε,?_,?_⟩
  · intro G hG hT hunit
    have hC : ∀ s,(gateSpacetime ε).toC2.C2ConeAt (G s) (vel (E:=E4) G s) := by
      intro s
      refine ⟨?_,(hT s).1.le,(hT s).2⟩
      intro hz
      have hh := (hT s).1
      rw [hz] at hh
      simpa using hh
    obtain ⟨t0,scale,e,hscale,hpar,hke,hee,hhat⟩ := hpair G hG hC
    exact Or.inr (G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two
      hG (hunit t0) hpar hke hee (tidalUnitRampCutoff pulseLength)
      hscale hAB (2*(pulseLength+2)) rotatingSixCoefficients hhat)
  · intro G hG hC hnull
    obtain ⟨t0,scale,e,hscale,hpar,hke,hee,hhat⟩ := hpair G hG hC
    exact Or.inr (G2FrameCompletion.original_null_NegSix_of_normalized_two
      hG (hnull t0) (hC t0) hpar hke hee (tidalUnitRampCutoff pulseLength)
      hscale hAB (2*(pulseLength+2)) rotatingSixCoefficients hhat)

end SingularityLab.Geometry.RadialWarp.ControlledTube.Gate
