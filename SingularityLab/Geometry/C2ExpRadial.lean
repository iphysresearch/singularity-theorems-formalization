import SingularityLab.Geometry.C2ExpLog
import SingularityLab.Geometry.C2ConjAlong

/-!
# SG-26 M3: actual radial rescaling and the Gauss lemma of the same endpoint map (§6)

* `LorentzMetricC2.IsGeodesic.comp_mul`, `IsSpacetimeGeodesic.comp_mul`: the actual `C²` affine
  rescaling `s ↦ c(a s)` (`a ≠ 0`) of a geodesic is a geodesic on the preimage parameter set — proved
  here by the actual chain rule and the quadratic spray equation (no SG-19 shortcut).
* `famC_radial`: for every `t` in the actual maximal domain of `(x, v)`,
  `famC (x,v) t = famC (x, t v) 1` with `1` in the actual maximal domain of `(x, t v)` (zero `t`
  separately through the actual constant geodesic), by SG-19 uniqueness/maximality.
* `radialProps_of_tube`: `ExpRadialProps` on the tube ball, with the two-sided neighbourhood of `1`
  obtained from the open velocity ball and the open time interval, and the actual radial derivative.
* `gaussProps_of_tube`: the actual variation field of `s ↦ famC (x, v + s u)` (SG-22
  `LocRep.variation`) is an actual Jacobi field on `J` with `e`-readings `J 0 = 0`, `D_tJ 0 = u`,
  `J 1 = D_v expRead (x,v) u`; the SG-24 actual pairing lemma gives `g(J, γ′)(t) = t·g_x(u,v)`, and
  at `t = 1` the Gauss identity of the same actual endpoint map.
* `expRadial`, `expGauss`, `uniformLocalExp` (main root), `expChartChange`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- **Actual affine rescaling** of a `C²` chart geodesic. -/
theorem IsGeodesic.comp_mul {M : LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ}
    (h : M.IsGeodesic c K) {a : ℝ} (ha : a ≠ 0) :
    M.IsGeodesic (fun s => c (a * s)) ((fun s => a * s) ⁻¹' K) := by
  have hcont : Continuous fun s : ℝ => a * s := continuous_const.mul continuous_id
  have hopen : IsOpen ((fun s => a * s) ⁻¹' K) := h.isOpen.preimage hcont
  have hd : ∀ s ∈ (fun s => a * s) ⁻¹' K,
      HasDerivAt (fun s => c (a * s)) (a • deriv c (a * s)) s := fun s hs => by
    have := (h.hasDerivAt _ hs).scomp s ((hasDerivAt_id s).const_mul a)
    exact this.congr_deriv (by simp)

  have hD : ∀ s ∈ (fun s => a * s) ⁻¹' K, deriv (fun s => c (a * s)) s = a • deriv c (a * s) :=
    fun s hs => (hd s hs).deriv
  refine ⟨hopen, ((Homeomorph.mulLeft₀ a ha).isPreconnected_preimage).2 h.isPreconnected,
    ?_, fun s hs => h.mem_U _ hs, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk⟩ := h.nonempty
    refine ⟨a⁻¹ * k, ?_⟩
    show a * (a⁻¹ * k) ∈ K
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact hk
  · rw [hD s hs]
    exact hd s hs
  · have hev : deriv (fun s => c (a * s)) =ᶠ[𝓝 s] fun s => a • deriv c (a * s) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) hD
    have h2 := ((h.hasDerivAt_deriv _ hs).scomp s ((hasDerivAt_id s).const_mul a)).const_smul a
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hD s hs]
    simp [smul_smul]

end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- **Actual affine rescaling** of a space-time geodesic. -/
theorem IsSpacetimeGeodesic.comp_mul {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {a : ℝ} (ha : a ≠ 0) :
    S.IsSpacetimeGeodesic (fun s => γ (a * s)) ((fun s => a * s) ⁻¹' I) := by
  refine ⟨h.1.preimage (continuous_const.mul continuous_id),
    ((Homeomorph.mulLeft₀ a ha).isPreconnected_preimage).2 h.2.1, ?_, fun s hs => ?_⟩
  · obtain ⟨k, hk⟩ := h.2.2.1
    refine ⟨a⁻¹ * k, ?_⟩
    show a * (a⁻¹ * k) ∈ I
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact hk
  · obtain ⟨e, he, K, hsK, hKI, hKe, hgeo⟩ := h.2.2.2 (a * s) hs
    exact ⟨e, he, (fun s => a * s) ⁻¹' K, hsK, fun r hr => hKI hr, fun r hr => hKe _ hr,
      hgeo.comp_mul ha⟩

theorem vel_mul_reparam (γ : ℝ → X) (a t : ℝ) :
    vel (E := E) (fun s => γ (a * s)) t = a • vel (E := E) γ (a * t) :=
  deriv_comp_mul_left (f := fun s => chartAt E (γ (a * t)) (γ s)) (c := a) (x := t)

/-- **Actual radial rescaling** of the family: every legal time `t` of `(x, v)` is the time-`1`
point of `(x, t v)`, which is legal. -/
theorem famC_radial (e : OpenPartialHomeomorph X E) (x v : E) {t : ℝ}
    (ht : t ∈ S.domC e 0 (x, v)) :
    S.famC e 0 (x, v) t = S.famC e 0 (x, t • v) 1 ∧ (1 : ℝ) ∈ S.domC e 0 (x, t • v) := by
  obtain ⟨h0, hx0, hv0, hgeo, -⟩ := famC_spec (S := S) (e₀ := e) (t₀ := 0) (x, v)
  rcases eq_or_ne t 0 with rfl | hne
  · rw [zero_smul]
    exact ⟨by rw [hx0, (famC_zero (S := S) e x).2 1], (famC_zero (S := S) e x).1 (mem_univ 1)⟩
  · obtain ⟨-, -, -, -, huniq⟩ := famC_spec (S := S) (e₀ := e) (t₀ := 0) (x, t • v)
    have hσ := hgeo.comp_mul hne
    have h0K : (0 : ℝ) ∈ (fun s => t * s) ⁻¹' S.domC e 0 (x, v) := by
      show t * 0 ∈ S.domC e 0 (x, v)
      rw [mul_zero]
      exact h0
    have h1K : (1 : ℝ) ∈ (fun s => t * s) ⁻¹' S.domC e 0 (x, v) := by
      show t * 1 ∈ S.domC e 0 (x, v)
      rw [mul_one]
      exact ht
    have hσ0 : (fun s => S.famC e 0 (x, v) (t * s)) 0 = e.symm x := by
      show S.famC e 0 (x, v) (t * 0) = e.symm x
      rw [mul_zero]
      exact hx0
    have hσv : vel (E := E) (fun s => S.famC e 0 (x, v) (t * s)) 0 =
        trD e (chartAt E (e.symm x)) (e.symm x) (t • v) := by
      rw [vel_mul_reparam, mul_zero, hv0, map_smul]
    obtain ⟨hsub, heq⟩ := huniq _ _ hσ h0K hσ0 hσv
    refine ⟨?_, hsub h1K⟩
    have := heq h1K
    simp only [mul_one] at this
    exact this

/-- **§6 radial block** from the tube property. -/
theorem radialProps_of_tube {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x₀ : E}
    {ρ : ℝ} (htar : Metric.ball x₀ ρ ⊆ e.target)
    (hT : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
      S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) :
    SG26Spec.ExpRadialProps S e x₀ ρ := by
  have hRC := (domainProps_of_tube (S := S) he htar hT).2.2.2.2
  have hB₀o : IsOpen (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  intro x hx v hv
  have hrad : ∀ t ∈ Icc (-1 : ℝ) 2, S.expCurve e x v t = S.expPoint e x (t • v) := fun t ht =>
    (famC_radial (S := S) e x v (hT x hx v hv t ht).1.mem_dom).1
  -- a two-sided neighbourhood of `1` with `t • v` in the open velocity ball
  have hpre : IsOpen ((fun t : ℝ => t • v) ⁻¹' Metric.ball (0 : E) ρ) :=
    Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have h1pre : (1 : ℝ) ∈ (fun t : ℝ => t • v) ⁻¹' Metric.ball (0 : E) ρ := by
    show (1 : ℝ) • v ∈ Metric.ball (0 : E) ρ
    rw [one_smul]
    exact hv
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.isOpen_iff.1 hpre 1 h1pre
  set δ := min δ₁ (1 / 2) with hδ_def
  have hδ : 0 < δ := lt_min hδ₁ (by norm_num)
  have hnb : ∀ t ∈ Ioo (1 - δ) (1 + δ), t • v ∈ Metric.ball (0 : E) ρ ∧
      S.expCurve e x v t = S.expPoint e x (t • v) ∧
      e (S.expCurve e x v t) = S.expRead e x (t • v) := by
    intro t ht
    have hδ1 : δ ≤ δ₁ := min_le_left _ _
    have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
    have htb : t ∈ Metric.ball (1 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hti : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hrad t hti
    exact ⟨hδ₁s htb, h, by rw [h]; rfl⟩
  have hev : (fun t => e (S.expCurve e x v t)) =ᶠ[𝓝 1] fun t => S.expRead e x (t • v) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      fun t ht => (hnb t ht).2.2
  -- the actual fibre derivative at `v`
  have hJd : HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
      (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) (x, v)) (x, v) :=
    ((hRC.contDiffAt (hB₀o.mem_nhds ⟨hx, hv⟩)).differentiableAt (by norm_num)).hasFDerivAt
  have hin : HasFDerivAt (fun w : E => ((x, w) : E × E)) (ContinuousLinearMap.inr ℝ E E) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hfib : HasFDerivAt (S.expRead e x) ((fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2)
      (x, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    HasFDerivAt.comp (g := fun z : E × E => S.expRead e z.1 z.2) v hJd hin
  have hsm : HasDerivAt (fun t : ℝ => t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hfib' : HasFDerivAt (S.expRead e x) (fderiv ℝ (S.expRead e x) v) ((1 : ℝ) • v) := by
    rw [one_smul, hfib.fderiv]
    exact hfib
  have hcomp := hfib'.comp_hasDerivAt (1 : ℝ) hsm
  refine ⟨fun t ht => ?_, ⟨δ, hδ, hnb⟩, hev, hcomp.congr_of_eventuallyEq hev⟩
  have hti : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnorm : t • v ∈ Metric.ball (0 : E) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := Metric.mem_ball.1 hv
    rw [dist_zero_right] at this
    nlinarith [norm_nonneg v, ht.2]
  have h := hrad t hti
  exact ⟨hnorm, h, by rw [h]; rfl⟩

/-- **§6 Gauss block** from the tube property: actual initial-value Jacobi field, actual pairing,
Gauss identity of the same actual endpoint map. -/
theorem gaussProps_of_tube {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x₀ : E}
    {ρ : ℝ} (htar : Metric.ball x₀ ρ ⊆ e.target)
    (hT : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
      S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) :
    SG26Spec.ExpGaussProps S e he x₀ ρ (1 / 2) := by
  have hDom := domainProps_of_tube (S := S) he htar hT
  have hRad := radialProps_of_tube (S := S) he htar hT
  intro x hx v hv u
  obtain ⟨hdomJ, hgeo, -, hx0, hv0, -⟩ := hDom.2.1 x hx v hv
  have hJ0 : (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2) := ⟨by norm_num, by norm_num⟩
  have hJ1 : (1 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2) := ⟨by norm_num, by norm_num⟩
  have hxt : x ∈ e.target := htar hx
  have hU : x ∈ (S.metric e he).U := by rw [S.domain]; exact hxt
  -- the data curve `s ↦ (x, v + s u)`
  have hpre : IsOpen ((fun s : ℝ => v + s • u) ⁻¹' Metric.ball (0 : E) ρ) :=
    Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0pre : (0 : ℝ) ∈ (fun s : ℝ => v + s • u) ⁻¹' Metric.ball (0 : E) ρ := by
    show v + (0 : ℝ) • u ∈ Metric.ball (0 : E) ρ
    rw [zero_smul, add_zero]
    exact hv
  obtain ⟨δ, hδ, -⟩ := Metric.isOpen_iff.1 hpre 0 h0pre
  have hzc : ContDiffOn ℝ 1 (fun s : ℝ => ((x, v + s • u) : E × E)) (Ioo (-δ) δ) :=
    (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have hzc0 : (fun s : ℝ => ((x, v + s • u) : E × E)) 0 = (x, v) := by simp
  have hdzc : deriv (fun s : ℝ => ((x, v + s • u) : E × E)) 0 = (0, u) := by
    have h := (hasDerivAt_const (0 : ℝ) x).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add v)
    have h' : deriv (fun s : ℝ => ((x, v + s • u) : E × E)) 0 = ((0 : E), (1 : ℝ) • u) := h.deriv
    rw [h', one_smul]
  have hY0 : fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 0) (x, v) =
      ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_eq_id_of_eqOn (e.open_target.prod isOpen_univ)
      (fun q hq => phaseRead_famC_init he hq.1) ⟨hxt, mem_univ _⟩
  have hPR0 : phaseRead e (S.famC e 0) (x, v) 0 = (x, v) := phaseRead_famC_init he hxt
  have hvar := fun t (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2)) =>
    (hT x hx v hv t (Ioo_half_subset ht)).1.variation he (hT x hx v hv t (Ioo_half_subset ht)).2
      hδ hzc hzc0
  have hJac : S.IsJacobiAlong (S.expCurve e x v)
      (varField fun s => S.expCurve e x (v + s • u)) (Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2)) :=
    fun t ht => (hvar t ht).1
  have hrepJ : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2),
      rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) t =
        (fderiv ℝ (fun q => phaseRead e (S.famC e 0) q t) (x, v) (0, u)).1 := fun t ht => by
    have h := (hvar t ht).2.2.1
    rw [hdzc] at h
    exact h
  have hrep0 : rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 0 = 0 := by
    have h := hrepJ 0 hJ0
    rw [hY0] at h
    refine h.trans ?_
    simp
  have hrepD : rep e (S.expCurve e x v)
      (S.covDA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))) 0 = u := by
    have h := (hvar 0 hJ0).2.2.2
    rw [hdzc, hY0, hPR0] at h
    refine h.trans ?_
    simp
  have hY1fd : fderiv ℝ (S.expRead e x) v u =
      (fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 1) (x, v) (0, u)).1 := by
    have h1 := hT x hx v hv 1 ⟨by norm_num, by norm_num⟩
    have hF1 := (h1.1.varEq he h1.2).2.1
    have hin : HasFDerivAt (fun w : E => ((x, w) : E × E)) (ContinuousLinearMap.inr ℝ E E) v :=
      (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
    have hc := HasFDerivAt.comp (g := fun z : E × E => (phaseRead e (S.famC e 0) z 1).1) v
      hF1.fst hin
    have hc' : HasFDerivAt (S.expRead e x) _ v := hc
    rw [hc'.fderiv]
    rfl
  have hrep1 : rep e (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u)) 1 =
      fderiv ℝ (S.expRead e x) v u := (hrepJ 1 hJ1).trans hY1fd.symm
  have hvel0 : rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 0 = v :=
    (deriv_chart (hgeo.curveDiffAt S hJ0) he (hdomJ 0 hJ0).2).symm.trans hv0
  have hvel1 : rep e (S.expCurve e x v) (vel (S.expCurve e x v)) 1 =
      fderiv ℝ (S.expRead e x) v v :=
    (deriv_chart (hgeo.curveDiffAt S hJ1) he (hdomJ 1 hJ1).2).symm.trans
      (hRad x hx v hv).2.2.2.deriv
  -- the actual SG-24 pairing lemma
  obtain ⟨c, d, hcd⟩ := S.jacobi_tangent_affine hgeo hJac
  have hg0 := S.gA_chart (γ := S.expCurve e x v) (V := vel (S.expCurve e x v))
    (W := varField fun s => S.expCurve e x (v + s • u)) he (hdomJ 0 hJ0).2
  rw [hx0, hvel0, hrep0, map_zero] at hg0
  have hd0 : d = 0 := by
    have h := (hcd 0 hJ0).2
    rw [hg0, mul_zero, zero_add] at h
    exact h.symm
  have hgc := S.gA_chart (γ := S.expCurve e x v) (V := vel (S.expCurve e x v))
    (W := S.covDA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))) he
    (hdomJ 0 hJ0).2
  rw [hx0, hvel0, hrepD] at hgc
  have hc0 : c = (S.metric e he).g x v u := by
    rw [← (hcd 0 hJ0).1, hgc]
  have hpair : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 + 1 / 2),
      S.gA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
        (vel (S.expCurve e x v)) t = t * (S.metric e he).g x u v := by
    intro t ht
    have hsw : S.gA (S.expCurve e x v) (varField fun s => S.expCurve e x (v + s • u))
        (vel (S.expCurve e x v)) t = S.gA (S.expCurve e x v) (vel (S.expCurve e x v))
        (varField fun s => S.expCurve e x (v + s • u)) t :=
      (S.met (S.expCurve e x v t)).symm (S.met_mem_U _) _ _
    rw [hsw, (hcd t ht).2, hd0, hc0, (S.metric e he).symm hU v u]
    ring
  refine ⟨hJac, hrep0, hrepD, hrep1, hvel0, hvel1, hpair, ?_⟩
  have h1 := hpair 1 hJ1
  have hg1 := S.gA_chart (γ := S.expCurve e x v) (V := varField fun s => S.expCurve e x (v + s • u))
    (W := vel (S.expCurve e x v)) he (hdomJ 1 hJ1).2
  rw [hg1, hrep1, hvel1, one_mul] at h1
  exact h1

/-- **§6 radial root.** -/
theorem expRadial (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpRadial S := by
  intro e he p hp
  obtain ⟨ρ, hρ, htar, hT⟩ := exists_tube_ball (S := S) he hp
  exact ⟨ρ, 1 / 2, hρ, by norm_num, domainProps_of_tube he htar hT,
    radialProps_of_tube he htar hT⟩

/-- **§6 Gauss root.** -/
theorem expGauss (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpGauss S := by
  intro e he p hp
  obtain ⟨ρ, hρ, htar, hT⟩ := exists_tube_ball (S := S) he hp
  exact ⟨ρ, 1 / 2, hρ, by norm_num, domainProps_of_tube he htar hT,
    radialProps_of_tube he htar hT, gaussProps_of_tube he htar hT⟩

/-- **Main root (§4–§6)**: one `ρ, κ, r, Φ` for all blocks of the same actual endpoint map. -/
theorem uniformLocalExp (S : LorentzSpacetimeC2 E X) : SG26Spec.UniformLocalExp S := by
  intro e he p hp
  obtain ⟨ρ, r, Φ, hρ, htar, hT, hlog⟩ := exists_log (S := S) he hp
  exact ⟨ρ, 1 / 2, r, Φ, hρ, by norm_num, domainProps_of_tube he htar hT,
    zeroProps_of_tube he htar hT hρ, hlog, radialProps_of_tube he htar hT,
    gaussProps_of_tube he htar hT⟩

/-- **§7.2 general chart coordination.** -/
theorem expChartChange (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpChartChange S := by
  intro e e' he he' x v hx hx'
  have hp' : e'.symm (transition e e' x) = e.symm x := e'.left_inv hx'
  have hxs : e.symm x ∈ e.source := e.map_target hx
  have hvel : trD e' (chartAt E (e.symm x)) (e.symm x) (fderiv ℝ (transition e e') x v) =
      trD e (chartAt E (e.symm x)) (e.symm x) v := by
    have h1 : fderiv ℝ (transition e e') x = trD e e' (e.symm x) := by
      simp only [trD, e.right_inv hx]
    rw [h1, ← ContinuousLinearMap.comp_apply,
      trD_comp he he' (chart_mem_atlas E _) hxs hx' (mem_chart_source E _)]
  have hcurve : S.expCurve e' (transition e e' x) (fderiv ℝ (transition e e') x v) =
      S.expCurve e x v := by
    show S.maxGeo (e'.symm (transition e e' x)) (trD e' (chartAt E (e'.symm (transition e e' x)))
      (e'.symm (transition e e' x)) (fderiv ℝ (transition e e') x v)) 0 =
      S.maxGeo (e.symm x) (trD e (chartAt E (e.symm x)) (e.symm x) v) 0
    rw [hp', hvel]
  have hdom : S.domC e' 0 (transition e e' x, fderiv ℝ (transition e e') x v) =
      S.domC e 0 (x, v) := by
    show S.maxDom (e'.symm (transition e e' x)) (trD e' (chartAt E (e'.symm (transition e e' x)))
      (e'.symm (transition e e' x)) (fderiv ℝ (transition e e') x v)) 0 =
      S.maxDom (e.symm x) (trD e (chartAt E (e.symm x)) (e.symm x) v) 0
    rw [hp', hvel]
  refine ⟨hcurve, hdom, fun h1 _ => ?_⟩
  show e' (S.expCurve e' (transition e e' x) (fderiv ℝ (transition e e') x v) 1) =
    e' (e.symm (e (S.expCurve e x v 1)))
  rw [hcurve]
  exact congrArg e' (e.left_inv h1).symm


end LorentzSpacetimeC2


end SingularityLab.Geometry
