import SingularityLab.Geometry.SecondVariation

/-!
# SG-02 closeout 4b: exponential map and exponential variations

Chart level:

* `expC M x w = π₁ flowGeod(1, (x,w))` (time-`1` position of the geodesic with data `(x,w)`);
  `C^∞` near every `(x, 0)` (`contDiffAt_expC`), `expC x (r•w) = σ_w(r)` (`expC_smul`),
  `D expC_x (0) = id` and `D² expC_x (0)(w,w) = −Γ(x)(w,w)` (`fderiv_expC_zero`,
  `fderiv2_expC_zero`);
* `scurve`: for `w(s) = s v + (s²/2) z`, `s ↦ expC x (w s)` has velocity `v` and acceleration
  `−Γ(v,v) + z` at `0`, hence covariant acceleration `z`.

Space-time level:

* `geodAt p v` (maximal space-time geodesic with data `(p,v)` at `0`), `expS p w = geodAt p w 1`;
  `expS_chart`: in any chart, `expS` is the chart `expC` (no single-chart assumption on the
  geodesics used later: `expS` only involves short geodesics);
* `expVar γ V Z (s,t) = expS (γ t) (s V(t) + (s²/2) Z(t))`: a **real curve variation** of the
  space-time geodesic `γ` with variation field `V` and acceleration `Z`.  `expVar_local`: near every
  `(0,t₁)` it is, in the chart at `γ t₁`, a `C³` variation (`IsVariation`) whose base slice is `γ`,
  with `∂_s = V` and covariant `s`-acceleration `Z`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- The constant curve is a geodesic. -/
theorem isGeodesic_const {x : E} (hx : x ∈ M.U) : M.IsGeodesic (fun _ => x) univ := by
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => hx, fun t _ => ?_,
    fun t _ => ?_⟩
  · simpa using hasDerivAt_const t x
  · simp only [deriv_const', map_zero, neg_zero]
    exact hasDerivAt_const t (0 : E)

variable (M)

/-- **Chart exponential map.** -/
noncomputable def expC (x w : E) : E := (M.flowGeod (1, (x, w))).1

variable {M}

theorem flowDom_one_zero {x : E} (hx : x ∈ M.U) :
    ((1 : ℝ), (x, (0 : E))) ∈ M.flowDom ∧ M.flowGeod (1, (x, 0)) = (x, 0) := by
  have h := flowGeod_eq (isGeodesic_const hx) (mem_univ 0) (mem_univ 1)
  simpa using h

theorem expC_zero {x : E} (hx : x ∈ M.U) : M.expC x 0 = x := by
  simp [expC, (flowDom_one_zero hx).2]

/-- The domain of `expC` is a neighbourhood of every `(x, 0)`, where `expC` is `C^∞`. -/
theorem expC_nhds {x₀ : E} (hx : x₀ ∈ M.U) :
    ∀ᶠ q in 𝓝 (x₀, (0 : E)), ((1 : ℝ), q) ∈ M.flowDom := by
  have h1 := (flowGeod_contDiffAt (flowDom_one_zero hx).1).1
  have hc : ContinuousAt (fun q : E × E => ((1 : ℝ), q)) (x₀, 0) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact hc.preimage_mem_nhds h1

theorem contDiffAt_expC {q : E × E} (hq : ((1 : ℝ), q) ∈ M.flowDom) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E × E => M.expC q.1 q.2) q := by
  have h := (flowGeod_contDiffAt hq).2
  exact contDiffAt_fst.comp q (h.comp q (contDiffAt_const.prodMk contDiffAt_id))

/-- Along a radial line, `expC` is the geodesic. -/
theorem expC_smul {x w : E} (hx : x ∈ M.U) :
    (fun r : ℝ => M.expC x (r • w)) =ᶠ[𝓝 (0 : ℝ)] (M.maxG (x, w)).1 := by
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  filter_upwards [hσ.isOpen.mem_nhds h0] with r hr
  by_cases hr0 : r = 0
  · subst hr0; rw [zero_smul, expC_zero hx, hx0]
  · obtain ⟨hτ, hτd⟩ := hσ.comp_affine hr0 0
    have hm0 : (0 : ℝ) ∈ (fun u => r * u + 0) ⁻¹' (M.maxG (x, w)).2 := by simpa using h0
    have hm1 : (1 : ℝ) ∈ (fun u => r * u + 0) ⁻¹' (M.maxG (x, w)).2 := by simpa using hr
    obtain ⟨-, he⟩ := flowGeod_eq hτ hm0 hm1
    have e1 : (M.maxG (x, w)).1 (r * 0 + 0) = x := by simpa using hx0
    have e2 : deriv (fun u => (M.maxG (x, w)).1 (r * u + 0)) 0 = r • w := by
      rw [hτd 0 hm0]; simp [hv0]
    rw [e1, e2] at he
    show (M.flowGeod (1, (x, r • w))).1 = _
    rw [he]; simp

theorem differentiableAt_expC_right {x : E} {w : E}
    (hw : ((1 : ℝ), (x, w)) ∈ M.flowDom) : DifferentiableAt ℝ (M.expC x) w := by
  have h := (contDiffAt_expC hw).comp w (contDiffAt_const.prodMk contDiffAt_id)
  exact h.differentiableAt (by simp)

/-- `D expC_x (0) = id`. -/
theorem fderiv_expC_zero {x : E} (hx : x ∈ M.U) (w : E) : fderiv ℝ (M.expC x) 0 w = w := by
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  have hd := differentiableAt_expC_right (flowDom_one_zero hx).1
  have h1 : HasDerivAt (fun r : ℝ => M.expC x (r • w)) (fderiv ℝ (M.expC x) 0 w) 0 := by
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id 0).smul_const w)
      (by simp)
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun r : ℝ => M.expC x (r • w)) w 0 := by
    have := (hσ.hasDerivAt 0 h0).congr_of_eventuallyEq (expC_smul hx)
    rwa [hv0] at this
  exact h1.unique h2

/-- `D² expC_x (0)(w,w) = −Γ(x)(w,w)`. -/
theorem fderiv2_expC_zero {x : E} (hx : x ∈ M.U) (w : E) :
    fderiv ℝ (fderiv ℝ (M.expC x)) 0 w w = -M.Γ x w w := by
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ((1 : ℝ), (x, r • w)) ∈ M.flowDom := by
    have hc : ContinuousAt (fun r : ℝ => (x, r • w)) 0 :=
      (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousAt
    have ht := hc.tendsto
    rw [zero_smul] at ht
    exact ht.eventually (expC_nhds hx)
  have hsm : ContDiffAt ℝ 2 (M.expC x) 0 :=
    ((contDiffAt_expC (flowDom_one_zero hx).1).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (M.expC x)) 0 :=
    (hsm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- `r ↦ D expC_x (r w) w` is the derivative of `r ↦ expC_x (r w)` near `0`
  have hderiv_ev : (fun r : ℝ => fderiv ℝ (M.expC x) (r • w) w) =ᶠ[𝓝 (0 : ℝ)]
      deriv (M.maxG (x, w)).1 := by
    have h2 := (expC_smul (w := w) hx).eventuallyEq_nhds
    filter_upwards [hev, h2] with r hr hr2
    have hd := differentiableAt_expC_right hr
    have h1 : HasDerivAt (fun r : ℝ => M.expC x (r • w)) (fderiv ℝ (M.expC x) (r • w) w) r := by
      have := hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).smul_const w)
      rw [one_smul] at this
      exact this
    rw [← h1.deriv]
    exact hr2.deriv_eq
  have hA : HasDerivAt (fun r : ℝ => fderiv ℝ (M.expC x) (r • w) w)
      (fderiv ℝ (fderiv ℝ (M.expC x)) 0 w w) 0 := by
    have := (hdd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id 0).smul_const w)
      (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using this
  have hB := (hσ.hasDerivAt_deriv 0 h0).congr_of_eventuallyEq hderiv_ev
  rw [hx0, hv0] at hB
  exact hA.unique hB

/-- **Exponential `s`-curves**: velocity and acceleration at `s = 0`. -/
theorem scurve {x : E} (hx : x ∈ M.U) (v z : E) :
    HasDerivAt (fun s : ℝ => M.expC x (s • v + (s ^ 2 / 2) • z)) v 0 ∧
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => M.expC x (s • v + (s ^ 2 / 2) • z))
      (fderiv ℝ (M.expC x) (s • v + (s ^ 2 / 2) • z) (v + s • z)) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ (M.expC x) (s • v + (s ^ 2 / 2) • z) (v + s • z))
      (-M.Γ x v v + z) 0 := by
  set w : ℝ → E := fun s => s • v + (s ^ 2 / 2) • z
  have hw : ∀ s, HasDerivAt w (v + s • z) s := fun s => by
    have h1 := (hasDerivAt_id s).smul_const v
    have h2 := (((hasDerivAt_pow 2 s).div_const 2)).smul_const z
    refine (h1.add h2).congr_deriv ?_
    simp only [one_smul]
    congr 1; congr 1; norm_num
  have hw0 : w 0 = 0 := by simp [w]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ((1 : ℝ), (x, w s)) ∈ M.flowDom := by
    have hc : ContinuousAt (fun s : ℝ => (x, w s)) 0 :=
      continuousAt_const.prodMk (hw 0).continuousAt
    exact hc.preimage_mem_nhds (by rw [hw0]; exact expC_nhds hx)
  have hsm : ContDiffAt ℝ 2 (M.expC x) 0 :=
    ((contDiffAt_expC (flowDom_one_zero hx).1).comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (M.expC x)) 0 :=
    (hsm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => M.expC x (w s))
      (fderiv ℝ (M.expC x) (w s) (v + s • z)) s := by
    filter_upwards [hev] with s hs
    have := (differentiableAt_expC_right hs).hasFDerivAt.comp_hasDerivAt s (hw s)
    exact this
  refine ⟨?_, hloc, ?_⟩
  · have := hloc.self_of_nhds
    simpa [hw0, fderiv_expC_zero hx] using this
  · have h1 : HasDerivAt (fun s => fderiv ℝ (M.expC x) (w s)) (fderiv ℝ (fderiv ℝ (M.expC x)) 0 v) 0 := by
      have := hdd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hw 0) hw0.symm
      rw [zero_smul, add_zero] at this
      exact this
    have h2 : HasDerivAt (fun s : ℝ => v + s • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add v
    have := h1.clm_apply h2
    simp only [hw0, zero_smul, add_zero] at this
    rw [fderiv2_expC_zero hx, fderiv_expC_zero hx] at this
    exact this

theorem expC_mem_U {x w : E} (h : ((1 : ℝ), (x, w)) ∈ M.flowDom) : M.expC x w ∈ M.U :=
  (maxG_geodesic h.1).mem_U 1 h.2

/-- Chart exponential variation `(s,t) ↦ expC(γ t)(s V(t) + (s²/2) Z(t))`. -/
noncomputable def expVarC (M : LorentzMetric E) (γ V Z : ℝ → E) (q : ℝ × ℝ) : E :=
  M.expC (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)

/-- **Local structure of the chart exponential variation**: a `C³` variation near `(0,t₁)` with
base slice `γ`, variation field `V` and covariant `s`-acceleration `Z`. -/
theorem expVarC_local {γ V Z : ℝ → E} {I : Set ℝ} (hγ : M.IsGeodesic γ I) {t₁ : ℝ}
    (ht₁ : t₁ ∈ I) (hV : ContDiffAt ℝ 3 V t₁) (hZ : ContDiffAt ℝ 3 Z t₁) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧
      (∀ q ∈ O, q.2 ∈ I ∧ ((1 : ℝ), (γ q.2, q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)) ∈ M.flowDom) ∧
      M.IsVariation (M.expVarC γ V Z) O ∧
      ∀ t, ((0 : ℝ), t) ∈ O → M.expVarC γ V Z (0, t) = γ t ∧
        fderiv ℝ (M.expVarC γ V Z) (0, t) (1, 0) = V t ∧
        IsVariation.acc (M.expVarC γ V Z) M t = Z t := by
  set G : ℝ × ℝ → E × E := fun q => (γ q.2, q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)
  have hγs : ∀ t ∈ I, ContDiffAt ℝ 3 γ t := fun t ht =>
    ((hγ.contDiffOn.contDiffAt (hγ.isOpen.mem_nhds ht))).of_le (WithTop.coe_le_coe.2 le_top)
  have hGs : ∀ q : ℝ × ℝ, q.2 ∈ I → ContDiffAt ℝ 3 V q.2 → ContDiffAt ℝ 3 Z q.2 →
      ContDiffAt ℝ 3 G q := fun q hq hVq hZq => by
    refine ((hγs _ hq).comp q contDiffAt_snd).prodMk ?_
    refine (contDiffAt_fst.smul (hVq.comp q contDiffAt_snd)).add ?_
    exact ((contDiffAt_fst.pow 2).div_const 2).smul (hZq.comp q contDiffAt_snd)
  have hG0 : G (0, t₁) = (γ t₁, 0) := by simp [G]
  have hU1 : γ t₁ ∈ M.U := hγ.mem_U t₁ ht₁
  -- all the needed local properties hold near `(0, t₁)`
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), t₁), q.2 ∈ I ∧ ContDiffAt ℝ 3 V q.2 ∧ ContDiffAt ℝ 3 Z q.2 ∧
      ((1 : ℝ), G q) ∈ M.flowDom := by
    have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((0 : ℝ), t₁)) (𝓝 t₁) :=
      continuous_snd.continuousAt
    have hGc : ContinuousAt G ((0 : ℝ), t₁) :=
      (hGs _ ht₁ hV hZ).continuousAt
    have hG' := hGc.tendsto
    rw [hG0] at hG'
    filter_upwards [hsnd.eventually (hγ.isOpen.mem_nhds ht₁),
      hsnd.eventually (hV.eventually (by simp)), hsnd.eventually (hZ.eventually (by simp)),
      hG'.eventually (expC_nhds hU1)] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨O, hOsub, hOo, hOmem⟩ := mem_nhds_iff.1 hev
  have hF : ∀ q ∈ O, ContDiffAt ℝ 3 (M.expVarC γ V Z) q ∧ M.expVarC γ V Z q ∈ M.U := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hOsub hq
    refine ⟨?_, expC_mem_U h4⟩
    have hE := ((contDiffAt_expC h4).of_le (WithTop.coe_le_coe.2 le_top) :
      ContDiffAt ℝ 3 (fun q : E × E => M.expC q.1 q.2) (G q))
    exact hE.comp q (hGs q h1 h2 h3)
  refine ⟨O, hOo, hOmem, fun q hq => ⟨(hOsub hq).1, (hOsub hq).2.2.2⟩, ⟨hOo, fun q hq => (hF q hq).1,
    fun q hq => (hF q hq).2⟩, fun t ht => ?_⟩
  have hvar : M.IsVariation (M.expVarC γ V Z) O := ⟨hOo, fun q hq => (hF q hq).1,
    fun q hq => (hF q hq).2⟩
  have htI : t ∈ I := (hOsub ht).1
  have hUt : γ t ∈ M.U := hγ.mem_U t htI
  obtain ⟨hs1, hs2, hs3⟩ := scurve (M := M) hUt (V t) (Z t)
  have hslice : ∀ σ, (σ, t) ∈ O → fderiv ℝ (M.expVarC γ V Z) (σ, t) (1, 0) =
      deriv (fun σ' => M.expVarC γ V Z (σ', t)) σ := fun σ hσ =>
    (hasDerivAt_slice_fst (hvar.differentiableAt hσ)).deriv.symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [expVarC]; simp [expC_zero hUt]
  · rw [hslice 0 ht]; exact hs1.deriv
  · -- second `s`-derivative
    have hevO := hvar.eventually_mem_fst ht
    have heq : (fun σ => fderiv ℝ (M.expVarC γ V Z) (σ, t) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun σ => fderiv ℝ (M.expC (γ t)) (σ • V t + (σ ^ 2 / 2) • Z t) (V t + σ • Z t) := by
      filter_upwards [hevO, hs2] with σ hσ h2
      rw [hslice σ hσ]; exact h2.deriv
    have hd2 : HasDerivAt (fun σ => fderiv ℝ (M.expVarC γ V Z) (σ, t) (1, 0))
        (fderiv ℝ (fderiv ℝ (M.expVarC γ V Z)) (0, t) (1, 0) (1, 0)) 0 := by
      have h := hasDerivAt_slice_fst (G := fun r => fderiv ℝ (M.expVarC γ V Z) r (1, 0))
        (s := 0) (t := t) (differentiableAt_fderiv_apply (hvar.differentiableAt_fderiv ht) _)
      rwa [fderiv_fderiv_apply (hvar.differentiableAt_fderiv ht)] at h
    have h2 := hd2.unique (hs3.congr_of_eventuallyEq heq)
    simp only [IsVariation.acc, h2]
    rw [show M.expVarC γ V Z (0, t) = γ t by simp only [expVarC]; simp [expC_zero hUt],
      show fderiv ℝ (M.expVarC γ V Z) (0, t) (1, 0) = V t by rw [hslice 0 ht]; exact hs1.deriv]
    abel

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- The maximal space-time geodesic with data `(p, v)` at `0`. -/
noncomputable def geodAt (p : X) (v : E) : ℝ → X :=
  Classical.choose (S.exists_maximal_spacetimeGeodesic p v 0)

/-- Its parameter interval. -/
noncomputable def geodDom (p : X) (v : E) : Set ℝ :=
  Classical.choose (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v 0))

theorem geodAt_spec (p : X) (v : E) :
    (0 : ℝ) ∈ S.geodDom p v ∧ S.geodAt p v 0 = p ∧ vel (E := E) (S.geodAt p v) 0 = v ∧
      S.IsMaximalSpacetimeGeodesic (S.geodAt p v) (S.geodDom p v) ∧
      ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → (0 : ℝ) ∈ J → γ' 0 = p →
        vel (E := E) γ' 0 = v → J ⊆ S.geodDom p v ∧ EqOn γ' (S.geodAt p v) J :=
  Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v 0))

/-- **Space-time exponential map** (time-`1` point of the maximal geodesic). -/
noncomputable def expS (p : X) (w : E) : X := S.geodAt p w 1

/-- **The space-time exponential map in a chart** is the chart exponential map, wherever the chart
flow is defined. -/
theorem expS_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) {w : E}
    (hdom : ((1 : ℝ), (e p, trD (chartAt E p) e p w)) ∈ (S.metric e he).flowDom) :
    1 ∈ S.geodDom p w ∧ S.expS p w ∈ e.source ∧
      e (S.expS p w) = (S.metric e he).expC (e p) (trD (chartAt E p) e p w) := by
  set M := S.metric e he
  set z : E × E := (e p, trD (chartAt E p) e p w)
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := z) hdom.1
  set σ := (M.maxG z).1
  set J := (M.maxG z).2
  have htgt : ∀ r ∈ J, σ r ∈ e.target := fun r hr => by
    have := hσ.mem_U r hr; rwa [S.domain] at this
  set c : ℝ → X := fun r => e.symm (σ r)
  have hcs : ∀ r ∈ J, c r ∈ e.source := fun r hr => e.map_target (htgt r hr)
  have hce : EqOn σ (fun r => e (c r)) J := fun r hr => by simp only [c, e.right_inv (htgt r hr)]
  have hc : S.IsSpacetimeGeodesic c J :=
    ⟨hσ.isOpen, hσ.isPreconnected, hσ.nonempty, fun t ht =>
      ⟨e, he, J, ht, subset_rfl, hcs, hσ.congr hce⟩⟩
  have hc0 : c 0 = p := by simp only [c, hx0, z, e.left_inv hp]
  have hcv : vel (E := E) c 0 = w := by
    have hd := hc.curveDiffAt S h0
    have h1 := deriv_chart hd he (hcs 0 h0)
    have hev : (fun r => e (c r)) =ᶠ[𝓝 0] σ :=
      Filter.mem_of_superset (hσ.isOpen.mem_nhds h0) fun r hr => (hce hr).symm
    have h2 : deriv (fun r => e (c r)) 0 = deriv σ 0 := hev.deriv_eq
    rw [h2, hv0] at h1
    simp only [rep, hc0] at h1
    exact (trD_injective (chart_mem_atlas E p) he (mem_chart_source E p) hp h1).symm
  obtain ⟨-, -, -, -, hmax⟩ := S.geodAt_spec p w
  obtain ⟨hJ, heq⟩ := hmax c J hc h0 hc0 hcv
  refine ⟨hJ hdom.2, ?_, ?_⟩
  · rw [expS, ← heq hdom.2]; exact hcs 1 hdom.2
  · rw [expS, ← heq hdom.2]; simp only [c, e.right_inv (htgt 1 hdom.2)]; rfl

/-- **Exponential variation** of a curve `γ` with variation field `V` and acceleration `Z`
(both given in preferred charts along `γ`). -/
noncomputable def expVar (γ : ℝ → X) (V Z : ℝ → E) (q : ℝ × ℝ) : X :=
  S.expS (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)

/-- Energy `g(∂_t c, ∂_t c)` of the `t`-curves of a two-parameter family, intrinsically. -/
noncomputable def energyV (c : ℝ × ℝ → X) (q : ℝ × ℝ) : ℝ :=
  S.gA (fun t => c (q.1, t)) (vel (fun t => c (q.1, t))) (vel (fun t => c (q.1, t))) q.2

/-- **Local chart description of the exponential variation.** -/
theorem expVar_local {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V Z : ℝ → E}
    {t₁ : ℝ} (ht₁ : t₁ ∈ I) (hV : ContDiffAt ℝ 3 (rep (chartAt E (γ t₁)) γ V) t₁)
    (hZ : ContDiffAt ℝ 3 (rep (chartAt E (γ t₁)) γ Z) t₁) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), t₁) ∈ O ∧
      (∀ q ∈ O, q.2 ∈ I ∧ γ q.2 ∈ (chartAt E (γ t₁)).source ∧
        S.expVar γ V Z q ∈ (chartAt E (γ t₁)).source ∧
        chartAt E (γ t₁) (S.expVar γ V Z q) =
          (S.metric _ (chart_mem_atlas E (γ t₁))).expVarC (fun t => chartAt E (γ t₁) (γ t))
            (rep (chartAt E (γ t₁)) γ V) (rep (chartAt E (γ t₁)) γ Z) q) ∧
      (S.metric _ (chart_mem_atlas E (γ t₁))).IsVariation
        ((S.metric _ (chart_mem_atlas E (γ t₁))).expVarC (fun t => chartAt E (γ t₁) (γ t))
          (rep (chartAt E (γ t₁)) γ V) (rep (chartAt E (γ t₁)) γ Z)) O ∧
      ∀ t, ((0 : ℝ), t) ∈ O →
        (S.metric _ (chart_mem_atlas E (γ t₁))).expVarC (fun t => chartAt E (γ t₁) (γ t))
            (rep (chartAt E (γ t₁)) γ V) (rep (chartAt E (γ t₁)) γ Z) (0, t) =
          chartAt E (γ t₁) (γ t) ∧
        fderiv ℝ ((S.metric _ (chart_mem_atlas E (γ t₁))).expVarC
            (fun t => chartAt E (γ t₁) (γ t)) (rep (chartAt E (γ t₁)) γ V)
            (rep (chartAt E (γ t₁)) γ Z)) (0, t) (1, 0) = rep (chartAt E (γ t₁)) γ V t ∧
        LorentzMetric.IsVariation.acc ((S.metric _ (chart_mem_atlas E (γ t₁))).expVarC
            (fun t => chartAt E (γ t₁) (γ t)) (rep (chartAt E (γ t₁)) γ V)
            (rep (chartAt E (γ t₁)) γ Z)) (S.metric _ (chart_mem_atlas E (γ t₁))) t =
          rep (chartAt E (γ t₁)) γ Z t := by
  set e := chartAt E (γ t₁)
  have he : e ∈ atlas E X := chart_mem_atlas E (γ t₁)
  set M := S.metric e he
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht₁
  have hg := hL.geodesic S hγ he
  have ht₁L : t₁ ∈ Ioo (t₁ - ε) (t₁ + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨O, hOo, hOmem, hOI, hvar, hbase⟩ := LorentzMetric.expVarC_local hg ht₁L hV hZ
  refine ⟨O, hOo, hOmem, fun q hq => ?_, hvar, hbase⟩
  obtain ⟨hqL, hdom⟩ := hOI q hq
  have hqe : γ q.2 ∈ e.source := hL.mem _ hqL
  have hrep : trD (chartAt E (γ q.2)) e (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2) =
      q.1 • rep e γ V q.2 + (q.1 ^ 2 / 2) • rep e γ Z q.2 := by
    simp [rep, map_add, map_smul]
  rw [← hrep] at hdom
  obtain ⟨-, h2, h3⟩ := S.expS_chart he hqe hdom
  refine ⟨hL.sub hqL, hqe, h2, ?_⟩
  rw [expVar, h3, hrep]
  rfl

end LorentzSpacetime

end SingularityLab.Geometry
