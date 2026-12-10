import SingularityLab.Geometry.RadialWarpGateInitialExtension
import SingularityLab.Geometry.RadialWarpCosmicCoverage
import SingularityLab.Geometry.RadialWarpGateGeometry

/-! Actual complete perturbed future causal curves, their cosmic-zero normalization and physical two-gate crossing pair, compared to the actual bare model only on the true inner-collar preimage. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.GateEndpointIdentification
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open GateRigidity GateInitialExtension ControlledTube.Gate ControlledTube.CosmicCoverage

attribute [local instance] gateCarrier_nonempty

/-- The actual preimage, not a predicted model-time interval. -/
def innerTimes (γ : ℝ→E4) : Set ℝ :=
  (fun s => cosmicTime (γ s)) ⁻¹' Ioo (-(1/8:ℝ)) (1/8:ℝ)

theorem innerTimes_isOpen {γ : ℝ→E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ) : IsOpen (innerTimes γ) := by
  exact isOpen_Ioo.preimage (continuous_iff_continuousAt.mpr fun s =>
    (geodesic_clock_hasDerivAt hG (mem_univ s)).continuousAt)

theorem innerTimes_isPreconnected {γ : ℝ→E4}
    (hmono : StrictMono (fun s => cosmicTime (γ s))) : IsPreconnected (innerTimes γ) := by
  apply isPreconnected_iff_ordConnected.mpr
  exact (ordConnected_Ioo : OrdConnected (Ioo (-(1/8:ℝ)) (1/8:ℝ))).preimage_mono
    hmono.monotone

theorem zero_mem_innerTimes {γ : ℝ→E4} (hzero : cosmicTime (γ 0)=0) :
    (0:ℝ)∈innerTimes γ := by
  change (-(1/8:ℝ))<cosmicTime (γ 0) ∧ cosmicTime (γ 0)<(1/8:ℝ)
  rw [hzero]
  norm_num

theorem crossing_mem_innerTimes {γ : ℝ→E4} {s : ℝ}
    (hs : cosmicTime (γ s)=height ∨ cosmicTime (γ s)=-height) : s∈innerTimes γ := by
  change (-(1/8:ℝ))<cosmicTime (γ s) ∧ cosmicTime (γ s)<(1/8:ℝ)
  rcases hs with hs | hs <;> rw [hs] <;> norm_num [height]

theorem innerTimes_cosmic_square {γ : ℝ→E4} {s : ℝ} (hs : s∈innerTimes γ) :
    cosmicTime (γ s)^2<1/64 := by
  change (-(1/8:ℝ))<cosmicTime (γ s) ∧ cosmicTime (γ s)<(1/8:ℝ) at hs
  have hh : 0<(cosmicTime (γ s)+(1/8:ℝ))*((1/8:ℝ)-cosmicTime (γ s)) :=
    mul_pos (by linarith [hs.1]) (by linarith [hs.2])
  nlinarith

/-- Whole-inner-collar AMBIENT metric germ has already supplied the actual Γ identity.
The geodesic equation is transferred only at actual preimage points. -/
theorem actual_geodesic_bare_on_innerTimes {γ : ℝ→E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ)
    (hC : ∀ s,futureCausal (γ s) (deriv γ s)) (hzero : cosmicTime (γ 0)=0) :
    collarMetric.IsGeodesic γ (innerTimes γ) := by
  have hcover := complete_parent_geodesic_clock_cover hG hC
  refine ⟨innerTimes_isOpen hG,innerTimes_isPreconnected hcover.1,
    ⟨0,zero_mem_innerTimes hzero⟩,fun s _ => hG.mem_U s (mem_univ s),
    fun s _ => hG.hasDerivAt s (mem_univ s),?_⟩
  intro s hs
  have hh := hG.hasDerivAt_deriv s (mem_univ s)
  rw [ControlledTube.metric_inner_collar_Γ_eq (hG.mem_U s (mem_univ s))
    (innerTimes_cosmic_square hs)] at hh
  exact hh

/-- Actual bare future clock is strictly increasing from its actual first derivative. -/
theorem bare_clock_strictMono {β : ℝ→E4} (hβ : collarMetric.IsGeodesic β univ)
    (hfuture : ∀ s,g collarWarp (β s) (timeVector (β s)) (deriv β s)<0) :
    StrictMono (fun s => cosmicTime (β s)) := by
  apply strictMono_of_hasDerivAt_pos
    (fun s => cosmicTime_hasDerivAt_comp (hβ.hasDerivAt s (mem_univ s))
      (hβ.mem_U s (mem_univ s)))
  intro s
  have hh := hfuture s
  rw [g_radial_left collarWarp _ (hβ.mem_U s (mem_univ s))] at hh
  exact neg_lt_zero.mp hh

/-- The normalized actual complete perturbed line has the SPECIFIC fixed Φ pair.
Neither predicted model times nor endpoint equality are assumed to lie in the collar. -/
theorem normalized_complete_endpoint_pair {γ : ℝ→E4} {z : E4×E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ)
    (hC : ∀ s,futureCausal (γ s) (deriv γ s)) (hz : z∈gateInitialStates)
    (hpoint : γ 0=z.1) (hvel : deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2)) :
    ∃ sp sm : ℝ,cosmicTime (γ sp)=height ∧ cosmicTime (γ sm)=-height ∧
      (γ sp,γ sm)=endpointPair z := by
  have hzero : cosmicTime (γ 0)=0 := by simp [hpoint,cosmicTime,hz.1]
  obtain ⟨hmono,hsurj⟩ := complete_parent_geodesic_clock_cover hG hC
  obtain ⟨sp,hsp⟩ := hsurj height
  obtain ⟨sm,hsm⟩ := hsurj (-height)
  have hspI := crossing_mem_innerTimes (Or.inl hsp)
  have hsmI := crossing_mem_innerTimes (Or.inr hsm)
  obtain ⟨β,hβ,hβpoint,hβvel,hβC,bp,bm,hbp,hbm,hpair⟩ :=
    exists_normalized_bare_causal_model hz
  have hbare := actual_geodesic_bare_on_innerTimes hG hC hzero
  have heq := hbare.eqOn hβ (zero_mem_innerTimes hzero) (mem_univ 0)
    (hpoint.trans hβpoint.symm) (hvel.trans hβvel.symm)
  have heqp : γ sp=β sp := heq.1 ⟨hspI,mem_univ sp⟩
  have heqm : γ sm=β sm := heq.1 ⟨hsmI,mem_univ sm⟩
  have hβmono := bare_clock_strictMono hβ (fun s => (hβC s).2.2)
  have hspbp : sp=bp := hβmono.injective
    ((congrArg cosmicTime heqp).symm.trans (hsp.trans hbp.symm))
  have hsmbm : sm=bm := hβmono.injective
    ((congrArg cosmicTime heqm).symm.trans (hsm.trans hbm.symm))
  refine ⟨sp,sm,hsp,hsm,?_⟩
  rw [heqp,heqm,hspbp,hsmbm]
  exact hpair

/-- The formula holds for ANY actual crossing parameters by actual clock injectivity. -/
theorem normalized_complete_endpoint_pair_at {γ : ℝ→E4} {z : E4×E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ)
    (hC : ∀ s,futureCausal (γ s) (deriv γ s)) (hz : z∈gateInitialStates)
    (hpoint : γ 0=z.1) (hvel : deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2))
    {sp sm : ℝ} (hsp : cosmicTime (γ sp)=height) (hsm : cosmicTime (γ sm)=-height) :
    (γ sp,γ sm)=endpointPair z := by
  obtain ⟨tp,tm,htp,htm,hpair⟩ := normalized_complete_endpoint_pair hG hC hz hpoint hvel
  have hmono := (complete_parent_geodesic_clock_cover hG hC).1
  have hp : sp=tp := hmono.injective (hsp.trans htp.symm)
  have hm : sm=tm := hmono.injective (hsm.trans htm.symm)
  simpa only [hp,hm] using hpair

/-- Actual gate caps now force the actual normalized state into any open canonical neighborhood.
The neighborhood itself is arbitrary; its later negative-M property must be proved separately. -/
theorem small_actual_caps_force_normalized_state (W : Set (E4×E4)) (hW : IsOpen W)
    (hcanonical : (ev 0,ev 1)∈W) :
    ∃ ε : ℝ,0<ε ∧ ∀ (γ : ℝ→E4) (z : E4×E4),
      ControlledTube.metric.IsGeodesic γ univ →
      (∀ s,futureCausal (γ s) (deriv γ s)) → z∈gateInitialStates →
      γ 0=z.1 → deriv γ 0=(Real.sqrt 2)⁻¹•(z.1+z.2) →
      ∀ sp sm : ℝ,cosmicTime (γ sp)=height → cosmicTime (γ sm)=-height →
      dist (γ sp) pointPlus<ε → dist (γ sm) pointMinus<ε → z∈W := by
  obtain ⟨ε,hε,hforce⟩ := small_caps_force_initial_neighborhood W hW hcanonical
  refine ⟨ε,hε,?_⟩
  intro γ z hG hC hz hpoint hvel sp sm hsp hsm hp hm
  have hpair := normalized_complete_endpoint_pair_at hG hC hz hpoint hvel hsp hsm
  apply hforce z hz
  · simpa only [←hpair] using hp
  · simpa only [←hpair] using hm

/-! Actual normalization of EVERY complete parent causal line. -/

noncomputable def initialStateAt (x V : E4) : E4×E4 :=
  (x,(radialU x V)⁻¹•V-x)

noncomputable def normalizingScale (x V : E4) : ℝ :=
  (Real.sqrt 2)⁻¹*(radialU x V)⁻¹

theorem futureCausal_smul {x V : E4} {l : ℝ} (hl : 0<l)
    (hC : futureCausal x V) : futureCausal x (l•V) := by
  refine ⟨smul_ne_zero hl.ne' hC.1,?_,?_⟩
  · calc
      ControlledTube.metric.g x (l•V) (l•V)=l^2*ControlledTube.metric.g x V V := by
        simp only [map_smul,smul_apply,smul_eq_mul]
        ring
      _≤0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) hC.2.1
  · calc
      ControlledTube.metric.g x (timeVector x) (l•V)=
          l*ControlledTube.metric.g x (timeVector x) V := by
        simp only [map_smul,smul_eq_mul]
      _<0 := mul_neg_of_pos_of_neg hl hC.2.2

theorem normalizingScale_pos {x V : E4} (hx : x∈RadialWarp.domain)
    (hC : futureCausal x V) : 0<normalizingScale x V := by
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (inv_pos.mpr (futureCausal_radial_pos hx hC))

private theorem edot_sub_right (x V W : E4) : edot x (V-W)=edot x V-edot x W := by
  simp [edot,mul_sub,Finset.sum_sub_distrib]

private theorem edot_sub_left (x V W : E4) : edot (x-V) W=edot x W-edot V W := by
  simp [edot,sub_mul,Finset.sum_sub_distrib]

/-- Normalize a real causal vector at a real cosmic-zero point. Actual metric-germ equality
supplies the bare causal inequality; edot algebra then proves the literal K membership. -/
theorem initialStateAt_mem_of_unitSlice {x V : E4} (hx : radiusSquare x=1)
    (hC : futureCausal x V) :
    initialStateAt x V∈gateInitialStates ∧
      normalizingScale x V•V=(Real.sqrt 2)⁻¹•((initialStateAt x V).1+(initialStateAt x V).2) := by
  have hxD : x∈RadialWarp.domain := by change 0<radiusSquare x; rw [hx]; norm_num
  let u := radialU x V
  have hu : 0<u := futureCausal_radial_pos hxD hC
  let A := u⁻¹•V
  have hct : cosmicTime x=0 := by simp [cosmicTime,hx]
  have hg : ControlledTube.metric.g x=collarMetric.g x :=
    (ControlledTube.metric_inner_collar_germ hxD (by rw [hct]; norm_num)).self_of_nhds
  have hAV : g collarWarp x A A≤0 := by
    have hh := (futureCausal_smul (inv_pos.mpr hu) hC).2.1
    rw [hg] at hh
    exact hh
  have hxV : edot x V=u := by change edot x V=edot x V/radiusSquare x; rw [hx,div_one]
  have hxA : edot x A=1 := by
    change edot x (u⁻¹•V)=1
    rw [edot_smul_right,hxV,inv_mul_cancel₀ hu.ne']
  have hAx : edot A x=1 := by rw [edot_symm,hxA]
  have hxx : edot x x=1 := by rw [edot_self,hx]
  have hxw : edot x (A-x)=0 := by rw [edot_sub_right,hxA,edot_self,hx,sub_self]
  have hAA : edot A A≤2 := by
    rw [g_apply,hct,collarWarp_at_zero_for_gate,hx,hxA] at hAV
    norm_num at hAV
    linarith
  have hww : radiusSquare (A-x)=edot A A-1 := by
    rw [←edot_self]
    simp only [edot_sub_left,edot_sub_right,hAx,hxA,hxx]
    ring
  refine ⟨⟨hx,hxw,?_⟩,?_⟩
  · change radiusSquare (A-x)≤1
    rw [hww]
    linarith
  · change ((Real.sqrt 2)⁻¹*u⁻¹)•V=(Real.sqrt 2)⁻¹•(x+(u⁻¹•V-x))
    have hs : x+(u⁻¹•V-x)=u⁻¹•V := by abel
    rw [hs,smul_smul]

/-- EVERY actual complete future-causal parent line has actual two endpoints equal to Φ
of the explicitly derived cosmic-zero state. No normalized-state premise is present. -/
theorem complete_endpoint_pair {γ : ℝ→E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ)
    (hC : ∀ s,futureCausal (γ s) (deriv γ s)) :
    ∃ t0 sp sm : ℝ,cosmicTime (γ t0)=0 ∧ cosmicTime (γ sp)=height ∧
      cosmicTime (γ sm)=-height ∧ initialStateAt (γ t0) (deriv γ t0)∈gateInitialStates ∧
      (γ sp,γ sm)=endpointPair (initialStateAt (γ t0) (deriv γ t0)) := by
  obtain ⟨t0,ht0⟩ := (complete_parent_geodesic_clock_cover hG hC).2 0
  change cosmicTime (γ t0)=0 at ht0
  have hx : radiusSquare (γ t0)=1 := by
    have hh := exp_twice_cosmicTime (hG.mem_U t0 (mem_univ t0))
    rw [ht0,mul_zero,Real.exp_zero] at hh
    exact hh.symm
  let z := initialStateAt (γ t0) (deriv γ t0)
  let l := normalizingScale (γ t0) (deriv γ t0)
  have hl : 0<l := normalizingScale_pos (hG.mem_U t0 (mem_univ t0)) (hC t0)
  have hdata := initialStateAt_mem_of_unitSlice hx (hC t0)
  let γhat : ℝ→E4 := fun s => γ (l*s+t0)
  have haff := hG.comp_affine hl.ne' t0
  have hGhat : ControlledTube.metric.IsGeodesic γhat univ := by
    simpa only [preimage_univ] using haff.1
  have hd (s : ℝ) : deriv γhat s=l•deriv γ (l*s+t0) := haff.2 s (by trivial)
  have hChat (s : ℝ) : futureCausal (γhat s) (deriv γhat s) := by
    rw [hd s]
    exact futureCausal_smul hl (hC (l*s+t0))
  have hpoint : γhat 0=z.1 := by simp only [γhat,mul_zero,zero_add,z,initialStateAt]
  have hvel : deriv γhat 0=(Real.sqrt 2)⁻¹•(z.1+z.2) := by
    rw [hd 0,mul_zero,zero_add]
    exact hdata.2
  obtain ⟨up,um,hup,hum,hpair⟩ :=
    normalized_complete_endpoint_pair hGhat hChat hdata.1 hpoint hvel
  exact ⟨t0,l*up+t0,l*um+t0,ht0,hup,hum,hdata.1,hpair⟩

/-- ALL choices of actual cosmic-zero/±h parameters give the same derived state and pair. -/
theorem complete_endpoint_pair_at {γ : ℝ→E4}
    (hG : ControlledTube.metric.IsGeodesic γ univ)
    (hC : ∀ s,futureCausal (γ s) (deriv γ s)) {t0 sp sm : ℝ}
    (ht0 : cosmicTime (γ t0)=0) (hsp : cosmicTime (γ sp)=height)
    (hsm : cosmicTime (γ sm)=-height) :
    initialStateAt (γ t0) (deriv γ t0)∈gateInitialStates ∧
      (γ sp,γ sm)=endpointPair (initialStateAt (γ t0) (deriv γ t0)) := by
  obtain ⟨r0,rp,rm,hr0,hrp,hrm,hz,hpair⟩ := complete_endpoint_pair hG hC
  have hmono := (complete_parent_geodesic_clock_cover hG hC).1
  have h0 : t0=r0 := hmono.injective (ht0.trans hr0.symm)
  have hp : sp=rp := hmono.injective (hsp.trans hrp.symm)
  have hm : sm=rm := hmono.injective (hsm.trans hrm.symm)
  simpa only [h0,hp,hm] using And.intro hz hpair

/-- Uniform actual cap forcing for every complete parent causal line, with its actual derived
cosmic-zero state. This does not require a chosen normalized state as an input. -/
theorem small_actual_caps_force_state_at_zero (W : Set (E4×E4)) (hW : IsOpen W)
    (hcanonical : (ev 0,ev 1)∈W) :
    ∃ ε : ℝ,0<ε ∧ ∀ γ : ℝ→E4,ControlledTube.metric.IsGeodesic γ univ →
      (∀ s,futureCausal (γ s) (deriv γ s)) →
      ∀ t0 sp sm : ℝ,cosmicTime (γ t0)=0 → cosmicTime (γ sp)=height →
      cosmicTime (γ sm)=-height → dist (γ sp) pointPlus<ε → dist (γ sm) pointMinus<ε →
      initialStateAt (γ t0) (deriv γ t0)∈W := by
  obtain ⟨ε,hε,hforce⟩ := small_caps_force_initial_neighborhood W hW hcanonical
  refine ⟨ε,hε,?_⟩
  intro γ hG hC t0 sp sm ht0 hsp hsm hp hm
  obtain ⟨hz,hpair⟩ := complete_endpoint_pair_at hG hC ht0 hsp hsm
  apply hforce _ hz
  · simpa only [←hpair] using hp
  · simpa only [←hpair] using hm

section Restricted
variable (V : Set E4) (hV : IsOpen V) (hVG : V⊆ControlledTube.good)
variable [Nonempty (OpenMetric.Carrier (ControlledTube.restrictedMetric V hV hVG))]

/-- The same restricted curve is first lowered through the real chart/restriction dictionary.
Its actual preferred-chart velocity is the actual derivative of the whole raw curve. -/
theorem restricted_parent_data
    {G : ℝ→OpenMetric.Carrier (ControlledTube.restrictedMetric V hV hVG)}
    (hG : (ControlledTube.restrictedSpacetime V hV hVG).IsSpacetimeGeodesic G univ)
    (hC : ∀ s,(ControlledTube.restrictedSpacetime V hV hVG).CCone (G s) (vel (E:=E4) G s)) :
    ControlledTube.metric.IsGeodesic (fun s => (G s:E4)) univ ∧
      ∀ s,futureCausal (G s:E4) (deriv (fun u => (G u:E4)) s) := by
  let γ : ℝ→E4 := fun s => (G s:E4)
  have hvelocity (s : ℝ) : vel (E:=E4) G s=deriv γ s := rfl
  letI : Nonempty (OpenMetric.Carrier (ControlledTube.metric.restrictDomain V hV
      (fun _ hz => (hVG hz).1))) := by
    change Nonempty (OpenMetric.Carrier (ControlledTube.restrictedMetric V hV hVG))
    infer_instance
  have hraw : ControlledTube.metric.IsGeodesic γ univ :=
    ((LorentzMetric.restrictDomain_isGeodesic_iff ControlledTube.metric V hV
      (fun _ hz => (hVG hz).1)).mp
      ((OpenMetric.spacetime_geodesic_iff _ _ _ _).mp hG)).1
  refine ⟨hraw,?_⟩
  intro s
  obtain ⟨hne,hcausal,hfuture⟩ := hC s
  refine ⟨by simpa only [hvelocity s] using hne,?_,?_⟩
  · change ControlledTube.metric.g (G s:E4) (vel (E:=E4) G s) (vel (E:=E4) G s)≤0 at hcausal
    rw [hvelocity s] at hcausal
    exact hcausal
  · change ControlledTube.metric.g (G s:E4) (timeVector (G s:E4)) (vel (E:=E4) G s)<0 at hfuture
    rw [hvelocity s] at hfuture
    exact hfuture

/-- The actual generic restricted complete line has the proved Φ pair, with literal same-line
cosmic-zero state. A final instance may specialize V to its actual connected gate component. -/
theorem restricted_complete_endpoint_pair_at
    {G : ℝ→OpenMetric.Carrier (ControlledTube.restrictedMetric V hV hVG)}
    (hG : (ControlledTube.restrictedSpacetime V hV hVG).IsSpacetimeGeodesic G univ)
    (hC : ∀ s,(ControlledTube.restrictedSpacetime V hV hVG).CCone (G s) (vel (E:=E4) G s))
    {t0 sp sm : ℝ} (ht0 : cosmicTime (G t0:E4)=0)
    (hsp : cosmicTime (G sp:E4)=height) (hsm : cosmicTime (G sm:E4)=-height) :
    initialStateAt (G t0:E4) (vel (E:=E4) G t0)∈gateInitialStates ∧
      ((G sp:E4),(G sm:E4))=endpointPair (initialStateAt (G t0:E4) (vel (E:=E4) G t0)) := by
  obtain ⟨hraw,hfuture⟩ := restricted_parent_data V hV hVG hG hC
  exact complete_endpoint_pair_at hraw hfuture ht0 hsp hsm

/-- Uniform actual cap forcing for the same restricted spacetime and ALL its complete
future-causal test lines. Negative-M membership of W is a separate downstream theorem. -/
theorem small_restricted_caps_force_state_at_zero (W : Set (E4×E4)) (hW : IsOpen W)
    (hcanonical : (ev 0,ev 1)∈W) :
    ∃ ε : ℝ,0<ε ∧
      ∀ G : ℝ→OpenMetric.Carrier (ControlledTube.restrictedMetric V hV hVG),
      (ControlledTube.restrictedSpacetime V hV hVG).IsSpacetimeGeodesic G univ →
      (∀ s,(ControlledTube.restrictedSpacetime V hV hVG).CCone (G s) (vel (E:=E4) G s)) →
      ∀ t0 sp sm : ℝ,cosmicTime (G t0:E4)=0 → cosmicTime (G sp:E4)=height →
      cosmicTime (G sm:E4)=-height → dist (G sp:E4) pointPlus<ε → dist (G sm:E4) pointMinus<ε →
      initialStateAt (G t0:E4) (vel (E:=E4) G t0)∈W := by
  obtain ⟨ε,hε,hforce⟩ := small_actual_caps_force_state_at_zero W hW hcanonical
  refine ⟨ε,hε,?_⟩
  intro G hG hC t0 sp sm ht0 hsp hsm hp hm
  obtain ⟨hraw,hfuture⟩ := restricted_parent_data V hV hVG hG hC
  exact hforce (fun s => (G s:E4)) hraw hfuture t0 sp sm ht0 hsp hsm hp hm

end Restricted

/-- Small actual gate radius forces EVERY complete causal line of the SAME actual connected
gate spacetime into W at its actual cosmic-zero state. Gate-cap membership is DERIVED from
the actual carrier definition, rather than supplied as an endpoint condition. -/
theorem gate_complete_line_initial_state_in_neighborhood (W : Set (E4×E4)) (hW : IsOpen W)
    (hcanonical : (ev 0,ev 1)∈W) :
    ∃ ε : ℝ,0<ε ∧ ∀ G : ℝ→GateCarrier ε,
      (gateSpacetime ε).IsSpacetimeGeodesic G univ →
      (∀ s,(gateSpacetime ε).CCone (G s) (vel (E:=E4) G s)) →
      ∃ t0 : ℝ,cosmicTime (G t0:E4)=0 ∧
        initialStateAt (G t0:E4) (vel (E:=E4) G t0)∈W := by
  obtain ⟨ε,hε,hforce⟩ := small_actual_caps_force_state_at_zero W hW hcanonical
  refine ⟨ε,hε,?_⟩
  intro G hG hC
  letI : Nonempty (OpenMetric.Carrier (ControlledTube.restrictedMetric (carrierSet ε)
      (isOpen_carrierSet ε) (carrierSet_subset_good ε))) :=
    ControlledTube.restrictedCarrier_nonempty (carrierSet ε) (isOpen_carrierSet ε)
      (carrierSet_subset_good ε) (carrierSet_nonempty ε)
  obtain ⟨hraw,hfuture⟩ := restricted_parent_data (carrierSet ε) (isOpen_carrierSet ε)
    (carrierSet_subset_good ε) hG hC
  have hcover := complete_parent_geodesic_clock_cover hraw hfuture
  obtain ⟨t0,ht0⟩ := hcover.2 0
  obtain ⟨sp,hsp⟩ := hcover.2 height
  obtain ⟨sm,hsm⟩ := hcover.2 (-height)
  have hp : dist (G sp:E4) pointPlus<ε := by
    have hd := carrierSet_subset_domain ε (G sp).property
    rcases hd.2.1 with hneq | hball
    · exact False.elim (hneq hsp)
    · exact hball
  have hm : dist (G sm:E4) pointMinus<ε := by
    have hd := carrierSet_subset_domain ε (G sm).property
    rcases hd.2.2 with hneq | hball
    · exact False.elim (hneq hsm)
    · exact hball
  exact ⟨t0,ht0,hforce (fun s => (G s:E4)) hraw hfuture t0 sp sm ht0 hsp hsm hp hm⟩

end SingularityLab.Geometry.RadialWarp.GateEndpointIdentification
