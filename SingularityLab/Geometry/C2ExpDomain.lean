import SingularityLab.Geometry.SG26Spec
import SingularityLab.Geometry.C2CompactJacobi
import SingularityLab.Geometry.C2RadialBase

/-!
# SG-26 M1: common actual domain and actual zero-section derivatives (§4)

For an arbitrary actual `C²` space-time `S`, atlas chart `e` and `p ∈ e.source`:

* `famC_zero`, `phaseRead_famC_zero`: zero-velocity data give the actual constant geodesic on `ℝ`
  (SG-19 uniqueness/maximality with the constant curve).
* `phaseRead_famC_init`: the actual `e`-phase of the family at time `0` is the datum.
* `LocRep.varEq`: at every `LocRep` point and every output chart, the actual spray equation, the
  actual Fréchet initial-value derivative and its actual first variation equation (the SG-22
  argument of `exists_compact`, for an arbitrary input chart).
* `exp_tube`, `exists_tube_ball`: SG-22 `locRep_along` along the actual constant geodesic at `p`
  plus the compact tube lemma on `[-1,2]` give one product ball of data on which every time of
  `[-1,2]` is a `LocRep` point and the curve stays in `e.source`.
* `domainProps_of_tube`: `ExpDomainProps` on any such ball with `κ = 1/2`.
* `LorentzMetricC2.hasFDerivAt_geodesicField_zero`: the actual linearized spray at `(x, 0)` is
  `(j, w) ↦ (w, 0)`; `zeroProps_of_tube`: its unique solution with identity initial value gives
  the actual initial-value derivative `(ξ + tη, η)`, hence `D expRead(x,0)(ξ,η) = ξ + η` and the
  shear derivative of `endPair`.  No second initial-value derivative of the flow is used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- The actual linearized spray at a zero-velocity point. -/
theorem hasFDerivAt_geodesicField_zero (M : LorentzMetricC2 E) {x : E} (hx : x ∈ M.U) :
    HasFDerivAt M.geodesicField ((ContinuousLinearMap.snd ℝ E E).prod 0) (x, 0) := by
  have hΓ := HasFDerivAt.comp (g := M.Γ) (f := (Prod.fst : E × E → E)) ((x, 0) : E × E)
    (M.differentiableAt_Γ hx).hasFDerivAt hasFDerivAt_fst


  have h2 := hΓ.clm_apply (hasFDerivAt_snd (p := ((x, 0) : E × E)))
  have h3 := h2.clm_apply (hasFDerivAt_snd (p := ((x, 0) : E × E)))
  have hG : HasFDerivAt M.geodesicField _ ((x, 0) : E × E) :=
    (hasFDerivAt_snd (p := ((x, 0) : E × E))).prodMk h3.neg
  refine hG.congr_fderiv (ContinuousLinearMap.ext fun h : E × E => ?_)
  simp


end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

theorem vel_const_curve (p : X) (t : ℝ) : vel (E := E) (fun _ : ℝ => p) t = 0 := by
  simp [vel]

/-- Zero-velocity data: the family member is the actual constant geodesic on all of `ℝ`. -/
theorem famC_zero (e : OpenPartialHomeomorph X E) (x : E) :
    (univ : Set ℝ) ⊆ S.domC e 0 (x, 0) ∧ ∀ t, S.famC e 0 (x, 0) t = e.symm x := by
  obtain ⟨-, -, -, -, huniq⟩ := famC_spec (S := S) (e₀ := e) (t₀ := 0) (x, 0)
  have h := huniq (fun _ => e.symm x) univ (S.isSpacetimeGeodesic_const _) (mem_univ _) rfl
    (by rw [vel_const_curve]; exact (map_zero _).symm)
  exact ⟨h.1, fun t => (h.2 (mem_univ t)).symm⟩

theorem phaseRead_famC_zero (e : OpenPartialHomeomorph X E) {x : E} (hx : x ∈ e.target)
    (t : ℝ) : phaseRead e (S.famC e 0) (x, 0) t = (x, 0) := by
  have hc : S.famC e 0 (x, 0) = fun _ => e.symm x := funext (famC_zero e x).2
  simp only [phaseRead, hc, e.right_inv hx, deriv_const]

/-- The actual `e`-phase of the family at time `0` is the datum. -/
theorem phaseRead_famC_init {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {z : E × E}
    (hz : z.1 ∈ e.target) : phaseRead e (S.famC e 0) z 0 = z := by
  obtain ⟨ε, V₀, Φ₀, hΦ, hzV, hbase⟩ := locRep_base (S := S) (t₀ := 0) he (z₀ := z) hz
  have hε := hΦ.pos
  have ht₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hev : S.famC e 0 z =ᶠ[𝓝 0] phaseCurve e Φ₀ z :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun t ht => (hbase z hzV t ht).2
  rw [phaseRead_congr_nhds e hev, phaseRead_phaseCurve hΦ hzV ht₀, hΦ.init z hzV]

/-- **Actual first variation at a `LocRep` point** in any output chart. -/
theorem LocRep.varEq {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E}
    (hL : S.LocRep e₀ t₀ t₁ z₁) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e.source) :
    HasDerivAt (fun τ => phaseRead e (S.famC e₀ t₀) z₁ τ)
        ((S.metric e he).geodesicField (phaseRead e (S.famC e₀ t₀) z₁ t₁)) t₁ ∧
      HasFDerivAt (fun q => phaseRead e (S.famC e₀ t₀) q t₁)
        (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁) z₁ ∧
      ∀ h : E × E, HasDerivAt (fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) z₁ h)
        (fderiv ℝ (S.metric e he).geodesicField (phaseRead e (S.famC e₀ t₀) z₁ t₁)
          (fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ h)) t₁ := by
  obtain ⟨ε', W', Φ', κ, U', hΦ', hY, hY0, hYd, hκ, hκε, hU', hpU', hwC, hrep⟩ :=
    hL.outFlow he hs
  have hp1 : t₁ ∈ Ioo (t₁ - κ) (t₁ + κ) := ⟨by linarith, by linarith⟩
  have hp1ε : t₁ ∈ Ioo (t₁ - ε') (t₁ + ε') := ⟨by linarith, by linarith⟩
  obtain ⟨hwW, hrepp⟩ := hrep z₁ hpU'
  have hwd : HasFDerivAt (fun z => phaseRead e (S.famC e₀ t₀) z t₁)
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) z₁) z₁ :=
    ((hwC.contDiffAt (hU'.mem_nhds hpU')).differentiableAt (by norm_num)).hasFDerivAt
  have hevt : (fun τ => phaseRead e (S.famC e₀ t₀) z₁ τ) =ᶠ[𝓝 t₁]
      fun τ => Φ' (τ, phaseRead e (S.famC e₀ t₀) z₁ t₁) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hp1) fun τ hτ => (hrepp τ hτ).2.2.1
  have hfd : ∀ τ ∈ Ioo (t₁ - κ) (t₁ + κ),
      fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) z₁ =
        (initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) z₁ t₁)).comp
          (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) z₁) := by
    intro τ hτ
    have hτε : τ ∈ Ioo (t₁ - ε') (t₁ + ε') := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hev : (fun q => phaseRead e (S.famC e₀ t₀) q τ) =ᶠ[𝓝 z₁]
        fun q => Φ' (τ, phaseRead e (S.famC e₀ t₀) q t₁) :=
      Filter.mem_of_superset (hU'.mem_nhds hpU') fun q hq => ((hrep q hq).2 τ hτ).2.2.1
    rw [hev.fderiv_eq]
    exact ((hY (phaseRead e (S.famC e₀ t₀) z₁ t₁) hwW τ hτε).comp z₁ hwd).fderiv
  refine ⟨?_, hwd, fun h => ?_⟩
  · have hd := hΦ'.ode (phaseRead e (S.famC e₀ t₀) z₁ t₁) hwW t₁ hp1ε
    rw [hΦ'.init _ hwW] at hd
    exact hd.congr_of_eventuallyEq hevt
  · have hd := hYd (phaseRead e (S.famC e₀ t₀) z₁ t₁) hwW t₁ hp1ε
      (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) z₁ h)
    have hev : (fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q τ) z₁ h) =ᶠ[𝓝 t₁]
        fun τ => initDeriv Φ' τ (phaseRead e (S.famC e₀ t₀) z₁ t₁)
          (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) z₁ h) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hp1) fun τ hτ => by
        rw [hfd τ hτ, ContinuousLinearMap.comp_apply]
    have h1 : initDeriv Φ' t₁ (phaseRead e (S.famC e₀ t₀) z₁ t₁)
        (fderiv ℝ (fun z => phaseRead e (S.famC e₀ t₀) z t₁) z₁ h) =
        fderiv ℝ (fun q => phaseRead e (S.famC e₀ t₀) q t₁) z₁ h := by
      rw [hY0 _ hwW, ContinuousLinearMap.id_apply]
    rw [h1, hΦ'.init _ hwW] at hd
    exact hd.congr_of_eventuallyEq hev

/-- **Compact tube along the actual constant geodesic** at `p`. -/
theorem exp_tube {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) :
    ∀ᶠ z in 𝓝 ((e p, 0) : E × E), ∀ t ∈ Icc (-1 : ℝ) 2,
      S.LocRep e 0 t z ∧ S.famC e 0 z t ∈ e.source := by
  have hgeo := S.isSpacetimeGeodesic_const p
  obtain ⟨⟨-, hEq⟩, hloc⟩ := locRep_along (S := S) (t₀ := 0) he hgeo (mem_univ _) hp
  simp only [deriv_const] at hEq hloc
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have hL := hloc t (mem_univ t)
  have h1 : ∀ᶠ q in 𝓝 ((t, (e p, 0)) : ℝ × (E × E)),
      S.LocRep e 0 q.1 q.2 ∧ S.famC e 0 q.2 q.1 ∈ e.source := by
    refine hL.eventually.and (hL.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ?_))
    show S.famC e 0 (e p, 0) t ∈ e.source
    rw [← hEq (mem_univ t)]
    exact hp
  exact (continuous_swap.tendsto (((e p, 0) : E × E), t)).eventually h1

/-- One product ball of data carrying the tube property. -/
theorem exists_tube_ball {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) :
    ∃ ρ > (0 : ℝ), Metric.ball (e p) ρ ⊆ e.target ∧
      ∀ x ∈ Metric.ball (e p) ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
        S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (exp_tube (S := S) he hp)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hp)
  refine ⟨min ε ε₂, lt_min hε hε₂, fun y hy => hball₂ (Metric.ball_subset_ball
    (min_le_right ε ε₂) hy), fun x hx v hv => hball ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left ε ε₂))
    (lt_of_lt_of_le (Metric.mem_ball.1 hv) (min_le_left ε ε₂))

theorem Ioo_half_subset : Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2) ⊆ Icc (-1 : ℝ) 2 :=
  fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **§4.1–4.2** from the tube property, with `κ = 1/2`. -/
theorem domainProps_of_tube {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x₀ : E}
    {ρ : ℝ} (htar : Metric.ball x₀ ρ ⊆ e.target)
    (hT : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
      S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) :
    SG26Spec.ExpDomainProps S e x₀ ρ (1 / 2) := by
  refine ⟨htar, fun x hx v hv => ?_, ?_, ?_, ?_⟩
  · have hdom : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2), t ∈ S.domC e 0 (x, v) ∧
        S.expCurve e x v t ∈ e.source := fun t ht =>
      ⟨(hT x hx v hv t (Ioo_half_subset ht)).1.mem_dom, (hT x hx v hv t (Ioo_half_subset ht)).2⟩
    obtain ⟨-, h0, -, hgeo, -⟩ := famC_spec (S := S) (e₀ := e) (t₀ := 0) (x, v)
    have hPR := phaseRead_famC_init (S := S) he (z := (x, v)) (htar hx)
    refine ⟨hdom, hgeo.congr_mono S isOpen_Ioo isPreconnected_Ioo
      ⟨0, by norm_num, by norm_num⟩ (fun t ht => (hdom t ht).1) fun _ _ => rfl, h0, ?_, ?_, ?_⟩
    · show e (S.famC e 0 (x, v) 0) = x
      rw [h0]
      exact e.right_inv (htar hx)
    · exact congrArg Prod.snd hPR
    · exact (hT x hx v hv 1 ⟨by norm_num, by norm_num⟩).2
  · intro q hq
    have hL := (hT q.2.1 hq.2.1 q.2.2 hq.2.2 q.1 (Ioo_half_subset hq.1)).1
    exact (hL.read he (hT q.2.1 hq.2.1 q.2.2 hq.2.2 q.1 (Ioo_half_subset hq.1)).2).contDiffWithinAt
  · intro q hq
    exact (hT q.2.1 hq.2.1 q.2.2 hq.2.2 q.1 (Ioo_half_subset hq.1)).1.continuousAt.continuousWithinAt
  · intro z hz
    have h1 := hT z.1 hz.1 z.2 hz.2 1 ⟨by norm_num, by norm_num⟩
    exact (h1.1.read_slice he h1.2).fst.contDiffWithinAt

/-- **§4.3–4.4** from the tube property: actual values and actual Fréchet derivatives at every
`(x, 0)`, through the actual first variation equation along the actual constant geodesic. -/
theorem zeroProps_of_tube {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x₀ : E}
    {ρ : ℝ} (htar : Metric.ball x₀ ρ ⊆ e.target)
    (hT : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
      S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) (hρ : 0 < ρ) :
    SG26Spec.ExpZeroProps S e x₀ ρ := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx0 : (0 : E) ∈ Metric.ball (0 : E) ρ := Metric.mem_ball_self hρ
    have hxt := htar hx
    have hPR := phaseRead_famC_zero (S := S) e hxt
    have hU : x ∈ (S.metric e he).U := by rw [S.domain]; exact hxt
    have hDG := ((S.metric e he).hasFDerivAt_geodesicField_zero hU).fderiv
    have hV : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2), ∀ h : E × E, HasDerivAt
        (fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e 0) q τ) (x, 0) h)
        ((fderiv ℝ (fun q => phaseRead e (S.famC e 0) q t) (x, 0) h).2, 0) t := by
      intro t ht h
      have h1 := hT x hx 0 hx0 t (Ioo_half_subset ht)
      have hd := (h1.1.varEq he h1.2).2.2 h
      rw [hPR t, hDG] at hd
      exact hd
    have hY0 : fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 0) (x, 0) =
        ContinuousLinearMap.id ℝ (E × E) :=
      fderiv_eq_id_of_eqOn (e.open_target.prod isOpen_univ)
        (fun q hq => phaseRead_famC_init he hq.1) ⟨hxt, mem_univ _⟩
    have h0J : (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2) := ⟨by norm_num, by norm_num⟩
    have h1J : (1 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2) := ⟨by norm_num, by norm_num⟩
    have hY1 : ∀ h : E × E,
        (fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 1) (x, 0) h).1 = h.1 + h.2 := by
      intro h
      obtain ⟨f, hf⟩ : ∃ f : ℝ → E × E,
          f = fun τ => fderiv ℝ (fun q => phaseRead e (S.famC e 0) q τ) (x, 0) h := ⟨_, rfl⟩
      have hVf : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2), HasDerivAt f ((f t).2, 0) t := by
        intro t ht
        rw [hf]
        exact hV t ht h
      have hf0 : f 0 = h := by rw [hf]; simp only [hY0, ContinuousLinearMap.id_apply]
      have hd2 : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2), HasDerivAt (fun τ => (f τ).2) 0 t :=
        fun t ht => by
          have := (hasFDerivAt_snd (p := f t)).comp_hasDerivAt t (hVf t ht)
          exact this.congr_deriv (by simp)
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hd2 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd2 t ht).deriv)
      have hc2 : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2), (f t).2 = h.2 := fun t ht => by
        have a : (f t).2 = c := hc t ht
        have b : (f 0).2 = c := hc 0 h0J
        rw [a, ← b, hf0]
      have hd1 : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2),
          HasDerivAt (fun τ => (f τ).1 - τ • h.2) 0 t := fun t ht => by
        have h1 := (hasFDerivAt_fst (p := f t)).comp_hasDerivAt t (hVf t ht)
        have h2 := h1.fun_sub ((hasDerivAt_id' t).smul_const h.2)
        exact h2.congr_deriv (by simp [hc2 t ht])
      obtain ⟨d, hd⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hd1 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd1 t ht).deriv)
      have e1 : (f 1).1 - (1 : ℝ) • h.2 = d := hd 1 h1J
      have e0 : (f 0).1 - (0 : ℝ) • h.2 = d := hd 0 h0J
      rw [hf0, zero_smul, sub_zero] at e0
      rw [one_smul] at e1
      have hf1 : fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 1) (x, 0) h = f 1 := by rw [hf]
      rw [hf1, e0, ← e1]
      abel
    have h1 := hT x hx 0 hx0 1 ⟨by norm_num, by norm_num⟩
    have hF1 := (h1.1.varEq he h1.2).2.1
    have hJ : HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x, 0) := by
      refine hF1.fst.congr_fderiv (ContinuousLinearMap.ext fun h : E × E => ?_)
      show (fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 1) (x, 0) h).1 = h.1 + h.2
      exact hY1 h
    have hin : HasFDerivAt (fun w : E => ((x, w) : E × E))
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) 0 :=
      (hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0)
    have hJv : HasFDerivAt (S.expRead e x) (ContinuousLinearMap.id ℝ E) 0 := by
      have hc := HasFDerivAt.comp (g := fun z : E × E => S.expRead e z.1 z.2) (0 : E) hJ hin
      refine hc.congr_fderiv (ContinuousLinearMap.ext fun w : E => ?_)
      simp
    have hc0 : S.expPoint e x 0 = e.symm x := (famC_zero (S := S) e x).2 1
    refine ⟨hc0, ?_, hJ, hJv, hasFDerivAt_fst.prodMk hJ⟩
    show e (S.expPoint e x 0) = x
    rw [hc0]
    exact e.right_inv hxt
  · refine ⟨ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E))
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E))
      (fun w => by simp) (fun w => by simp), rfl, fun w => rfl⟩

/-- **§4.1–4.2 root.** -/
theorem expCommonDomain (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpCommonDomain S := by
  intro e he p hp
  obtain ⟨ρ, hρ, htar, hT⟩ := exists_tube_ball (S := S) he hp
  exact ⟨ρ, 1 / 2, hρ, by norm_num, domainProps_of_tube he htar hT⟩

/-- **§4 root**: common domain and actual zero-section derivatives. -/
theorem expZeroSection (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpZeroSection S := by
  intro e he p hp
  obtain ⟨ρ, hρ, htar, hT⟩ := exists_tube_ball (S := S) he hp
  exact ⟨ρ, 1 / 2, hρ, by norm_num, domainProps_of_tube he htar hT,
    zeroProps_of_tube he htar hT hρ⟩

end LorentzSpacetimeC2


end SingularityLab.Geometry
