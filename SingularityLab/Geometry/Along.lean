import SingularityLab.Geometry.Spacetime

/-!
# SG-02 closeout 1: along-curve objects on a space-time (multi-chart representation)

A vector "along" a curve `γ : ℝ → X` at the parameter `t` is an element of `E` read in the
**preferred chart** `chartAt E (γ t)` (this is Mathlib's convention for `TangentSpace 𝓘(ℝ,E) x = E`).
For any other atlas chart `e` containing `γ t` its representative is obtained by the derivative of
the smooth transition (`trD`), and these derivatives form a cocycle (`trD_comp`, `trD_self`).  No
single chart containing a whole parameter interval is assumed anywhere below.

Defined along `γ` (all with the preferred chart, hence representative-free by construction):

* `vel γ t` (velocity), `S.gA γ V W t` (metric pairing), `S.covDA γ V t` (Levi-Civita covariant
  derivative along `γ`), `S.riemA γ U V W t` (curvature), `S.ricA γ t = Ric(γ',γ')`.

Proved (representative independence / compatibility in **every** atlas chart `e ∋ γ t`):

* `hasDerivAt_chart`: `(e ∘ γ)'(t) = trD (vel γ t)`;
* `gA_chart`, `riemA_chart`, `ricA_chart`: the pairing, the curvature and `Ric(γ',γ')` computed in
  the preferred chart agree with those of chart `e` on the transported vectors;
* `rep_covDA` (**covariance of the covariant derivative**): the `e`-representative of `covDA γ V`
  is the chart-`e` covariant derivative of the `e`-representative of `V`;
* `hasDerivAt_gA` (**product rule** along `γ`), with the derivative written intrinsically;
* `IsSpacetimeGeodesic.continuousAt`, `.curveDiffAt`, `.covDA_vel` (`D_t γ' = 0`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

/-- `covD` only depends on the germs of the curve and of the field. -/
theorem covD_congr {M : LorentzMetric E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ} (hγ : γ₁ =ᶠ[𝓝 t] γ₂)
    (hV : V₁ =ᶠ[𝓝 t] V₂) : M.covD γ₁ V₁ t = M.covD γ₂ V₂ t := by
  simp only [covD, hγ.deriv_eq, hV.deriv_eq, hγ.self_of_nhds, hV.self_of_nhds]

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-! ### Transition cocycle -/

theorem transition_apply (e e' : OpenPartialHomeomorph X E) (y : E) :
    transition e e' y = e' (e.symm y) := rfl

theorem transition_apply_chart {e e' : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source) :
    transition e e' (e x) = e' x := by
  rw [transition_apply, e.left_inv hx]

theorem mem_transition_source {e e' : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : e x ∈ (transition e e').source := by
  simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]
  exact ⟨e.map_source hx, by rw [e.left_inv hx]; exact hx'⟩

/-- Derivative of the transition from `e` to `e'` at the point `x` (read at `e x`). -/
noncomputable def trD (e e' : OpenPartialHomeomorph X E) (x : X) : E →L[ℝ] E :=
  fderiv ℝ (transition e e') (e x)

variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Near `e x`, the transition `e → e''` factors through `e'`. -/
theorem transition_comp_eventuallyEq {e e' e'' : OpenPartialHomeomorph X E} {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    transition e e'' =ᶠ[𝓝 (e x)] fun y => transition e' e'' (transition e e' y) := by
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' (e'.source ∩ e''.source)) :=
    e.isOpen_inter_preimage_symm (e'.open_source.inter e''.open_source)
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' (e'.source ∩ e''.source) :=
    ⟨e.map_source hx, by simp only [mem_preimage, e.left_inv hx]; exact ⟨hx', hx''⟩⟩
  filter_upwards [hW.mem_nhds hmem] with y hy
  simp only [transition_apply]
  rw [e'.left_inv hy.2.1]

/-- **Cocycle**: `trD e' e'' ∘ trD e e' = trD e e''`. -/
theorem trD_comp {e e' e'' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) (he'' : e'' ∈ atlas E X) {x : X} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    (trD e' e'' x).comp (trD e e' x) = trD e e'' x := by
  have h1 : DifferentiableAt ℝ (transition e e') (e x) :=
    (transition_contDiffAt he he' (mem_transition_source hx hx')).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (transition e' e'') (transition e e' (e x)) := by
    rw [transition_apply_chart hx]
    exact (transition_contDiffAt he' he'' (mem_transition_source hx' hx'')).differentiableAt
      (by simp)
  simp only [trD]
  rw [(transition_comp_eventuallyEq hx hx' hx'').fderiv_eq]
  have := fderiv_comp (e x) h2 h1
  rw [show (fun y => transition e' e'' (transition e e' y)) = transition e' e'' ∘ transition e e'
    from rfl, this, transition_apply_chart hx]

/-- `trD e e = id`. -/
theorem trD_self {e : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source) :
    trD e e x = ContinuousLinearMap.id ℝ E := by
  have hev : transition e e =ᶠ[𝓝 (e x)] id :=
    Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hx)) fun y hy => by
      simp only [transition_apply, id]; exact e.right_inv hy
  simp only [trD]
  rw [hev.fderiv_eq, fderiv_id]

theorem trD_inv {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u : E) :
    trD e' e x (trD e e' x u) = u := by
  calc trD e' e x (trD e e' x u) = ((trD e' e x).comp (trD e e' x)) u := rfl
    _ = u := by rw [trD_comp he he' he hx hx' hx, trD_self hx]; rfl

theorem trD_injective {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    Function.Injective (trD e e' x) := fun u v h => by
  rw [← trD_inv he he' hx hx' u, ← trD_inv he he' hx hx' v, h]

/-- `trD` is smooth along the chart (`y ↦ fderiv (transition e e') y` near `e x`). -/
theorem differentiableAt_fderiv_transition {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    DifferentiableAt ℝ (fderiv ℝ (transition e e')) y :=
  ((transition_contDiffAt he he' hy).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
    (by simp)

/-! ### Representatives along a curve -/

/-- The chart-`e` representative of a field `V` along `γ` given in preferred charts. -/
noncomputable def rep (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : E :=
  trD (chartAt E (γ t)) e (γ t) (V t)

/-- Conversion of a chart-`e` family into the preferred-chart representation. -/
noncomputable def pref (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (W : ℝ → E) (t : ℝ) : E :=
  trD e (chartAt E (γ t)) (γ t) (W t)

/-- Velocity of a curve, read in the preferred chart. -/
noncomputable def vel (γ : ℝ → X) (t : ℝ) : E := deriv (fun s => chartAt E (γ t) (γ s)) t

theorem rep_pref {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {W : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : rep e γ (pref e γ W) t = W t :=
  trD_inv he (chart_mem_atlas E (γ t)) ht (mem_chart_source E (γ t)) (W t)

theorem pref_rep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : pref e γ (rep e γ V) t = V t :=
  trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)

theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]

theorem rep_add (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) :
    rep e γ (V + W) t = rep e γ V t + rep e γ W t := by
  simp [rep]

theorem rep_smul (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) (t : ℝ) :
    rep e γ (c • V) t = c • rep e γ V t := by
  simp [rep]

/-- `γ` is continuous at `t` and differentiable at `t` in the preferred chart. -/
def CurveDiffAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ DifferentiableAt ℝ (fun s => chartAt E (γ t) (γ s)) t

theorem eventually_mem_source {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (ht : γ t ∈ e.source) : ∀ᶠ s in 𝓝 t, γ s ∈ e.source :=
  hγ.preimage_mem_nhds (e.open_source.mem_nhds ht)

/-- Chart curves of different charts differ by the transition. -/
theorem chart_curve_eventuallyEq {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e e' : OpenPartialHomeomorph X E} (ht : γ t ∈ e.source) :
    (fun s => e' (γ s)) =ᶠ[𝓝 t] fun s => transition e e' (e (γ s)) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  rw [transition_apply_chart hs]

/-- **Velocity in any chart**: `(e ∘ γ)'(t) = trD (vel γ t)`. -/
theorem hasDerivAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s)) (trD (chartAt E (γ t)) e (γ t) (vel γ t)) t := by
  set c := chartAt E (γ t)
  have hτ : DifferentiableAt ℝ (transition c e) (c (γ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (γ t)) he
      (mem_transition_source (mem_chart_source E (γ t)) ht)).differentiableAt (by simp)
  have h := hτ.hasFDerivAt.comp_hasDerivAt t hγ.2.hasDerivAt
  exact h.congr_of_eventuallyEq (chart_curve_eventuallyEq hγ.1 (mem_chart_source E (γ t)))

theorem differentiableAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    DifferentiableAt ℝ (fun s => e (γ s)) t :=
  (hasDerivAt_chart hγ he ht).differentiableAt

theorem deriv_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    deriv (fun s => e (γ s)) t = rep e γ (vel γ) t :=
  (hasDerivAt_chart hγ he ht).deriv

/-- Curve differentiability can be checked in any chart. -/
theorem curveDiffAt_of_chart {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source)
    (hd : DifferentiableAt ℝ (fun s => e (γ s)) t) : CurveDiffAt (E := E) γ t := by
  refine ⟨hγ, ?_⟩
  have hτ : DifferentiableAt ℝ (transition e (chartAt E (γ t))) (e (γ t)) :=
    (transition_contDiffAt he (chart_mem_atlas E (γ t))
      (mem_transition_source ht (mem_chart_source E (γ t)))).differentiableAt (by simp)
  exact (hτ.comp t hd).congr_of_eventuallyEq (chart_curve_eventuallyEq hγ ht)

/-- Representatives in two charts differ by the transition derivative. -/
theorem rep_eventuallyEq {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source) :
    rep e' γ V =ᶠ[𝓝 t] fun s => trD e e' (γ s) (rep e γ V s) := by
  filter_upwards [eventually_mem_source hγ ht, eventually_mem_source hγ ht'] with s hs hs'
  simp only [rep]
  rw [← trD_comp (chart_mem_atlas E (γ s)) he he' (mem_chart_source E (γ s)) hs hs']
  rfl

/-- Differentiability of a representative transfers between charts. -/
theorem differentiableAt_rep {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source)
    (hV : DifferentiableAt ℝ (rep e γ V) t) : DifferentiableAt ℝ (rep e' γ V) t := by
  have hD : DifferentiableAt ℝ (fun s => fderiv ℝ (transition e e') (e (γ s))) t :=
    (differentiableAt_fderiv_transition he he' (mem_transition_source ht ht')).comp t
      (differentiableAt_chart hγ he ht)
  exact (hD.clm_apply hV).congr_of_eventuallyEq (rep_eventuallyEq hγ.1 he he' ht ht')

theorem continuousAt_rep {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source)
    (hV : DifferentiableAt ℝ (rep e γ V) t) : ContinuousAt (rep e' γ V) t :=
  (differentiableAt_rep hγ he he' ht ht' hV).continuousAt

/-! ### Geometric quantities along a curve of a space-time -/

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- The metric read in the preferred chart at `x`. -/
noncomputable def met (x : X) : LorentzMetric E := S.metric (chartAt E x) (chart_mem_atlas E x)

/-- Metric pairing along `γ`. -/
noncomputable def gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : ℝ :=
  (S.met (γ t)).g (chartAt E (γ t) (γ t)) (V t) (W t)

/-- Levi-Civita covariant derivative along `γ` (computed in the preferred chart at `γ t`). -/
noncomputable def covDA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).covD (fun s => chartAt E (γ t) (γ s)) (rep (chartAt E (γ t)) γ V) t

/-- Curvature along `γ`: `R(U,V)W` at `γ t`. -/
noncomputable def riemA (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).riem (chartAt E (γ t) (γ t)) (U t) (V t) (W t)

/-- `Ric(γ',γ')` along `γ`. -/
noncomputable def ricA (γ : ℝ → X) (t : ℝ) : ℝ :=
  (S.met (γ t)).ricci (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t)

/-- Compatibility of the metric between two atlas charts at a point. -/
theorem g_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v : E) :
    (S.metric e he).g (e x) u v = (S.metric e' he').g (e' x) (trD e e' x u) (trD e e' x v) := by
  have h := S.compat e he e' he' (e x) (mem_transition_source hx hx')
  rw [transition_apply_chart hx] at h
  rw [h]; rfl

/-- **Representative independence of the pairing.** -/
theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)

/-- Compatibility of the curvature between two atlas charts at a point. -/
theorem riem_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v w : E) :
    trD e e' x ((S.metric e he).riem (e x) u v w) =
      (S.metric e' he').riem (e' x) (trD e e' x u) (trD e e' x v) (trD e e' x w) := by
  have h := S.riem_transition he he' (mem_transition_source hx hx') u v w
  rw [transition_apply_chart hx] at h
  exact h

/-- **Representative independence of the curvature.** -/
theorem riemA_chart {γ : ℝ → X} {U V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    rep e γ (S.riemA γ U V W) t =
      (S.metric e he).riem (e (γ t)) (rep e γ U t) (rep e γ V t) (rep e γ W t) :=
  S.riem_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (U t) (V t) (W t)

/-- **Representative independence of `Ric(γ',γ')`.** -/
theorem ricA_chart {γ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (ht : γ t ∈ e.source) :
    S.ricA γ t = (S.metric e he).ricci (e (γ t)) (rep e γ (vel γ) t) (rep e γ (vel γ) t) := by
  have h := S.ricci_transition (chart_mem_atlas E (γ t)) he
    (mem_transition_source (mem_chart_source E (γ t)) ht) (vel γ t) (vel γ t)
  rw [transition_apply_chart (mem_chart_source E (γ t))] at h
  exact h

/-- The pairing along `γ` near `t`, written in one fixed chart. -/
theorem gA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W =ᶠ[𝓝 t] fun s => (S.metric e he).g (e (γ s)) (rep e γ V s) (rep e γ W s) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  exact S.gA_chart he hs

/-- **Covariance of the covariant derivative along `γ`.**  In every atlas chart `e ∋ γ t`, the
representative of `D_t V` is the chart-`e` covariant derivative of the representative of `V`. -/
theorem rep_covDA {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    rep e γ (S.covDA γ V) t = (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t := by
  set c := chartAt E (γ t) with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  set C := S.transitionChart hc he
  have hmem : c (γ t) ∈ C.V := mem_transition_source htc ht
  have key := LorentzMetric.ChartMap.covD_pullback (C := C) (c := fun s => c (γ s))
    (Vf := rep c γ V) hmem hγ.2 hV
  -- left side: the transported curve and field are the chart-`e` ones near `t`
  have hcurve : (fun s => C.φ (c (γ s))) =ᶠ[𝓝 t] fun s => e (γ s) :=
    (chart_curve_eventuallyEq hγ.1 htc).symm
  have hfield : (fun s => fderiv ℝ C.φ (c (γ s)) (rep c γ V s)) =ᶠ[𝓝 t] rep e γ V :=
    (rep_eventuallyEq hγ.1 hc he htc ht).symm
  rw [LorentzMetric.covD_congr hcurve hfield] at key
  rw [key]
  -- right side: the pulled-back connection is the chart-`c` connection on the overlap
  have hΓ : C.pullback.Γ (c (γ t)) = (S.metric c hc).Γ (c (γ t)) :=
    LorentzMetric.Γ_eq_of_eqOn (transition c e).open_source
      (S.transitionChart_pullback_g hc he) hmem
  simp only [rep, covDA, met, LorentzMetric.covD, hΓ]
  rfl

/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hW : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ W) t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have hU : chartAt E (γ t) (γ t) ∈ (S.metric _ hc).U := by
    rw [S.domain]; exact (chartAt E (γ t)).map_source htc
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s)) hU hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'

/-! ### Space-time geodesics as curves -/

theorem IsSpacetimeGeodesic.continuousAt {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t : ℝ} (ht : t ∈ I) : ContinuousAt γ t := by
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t ht
  have hKn : K ∈ 𝓝 t := hgeo.isOpen.mem_nhds htK
  have hc : ContinuousAt (fun s => e (γ s)) t := (hgeo.hasDerivAt t htK).continuousAt
  have hsymm : ContinuousAt e.symm (e (γ t)) := e.continuousAt_symm (e.map_source (hKe t htK))
  have := ContinuousAt.comp (g := e.symm) (f := fun s => e (γ s)) (x := t) hsymm hc
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hKn] with s hs
  simp only [Function.comp_apply, e.left_inv (hKe s hs)]

/-- On a subinterval mapped into a chart, a space-time geodesic is a chart geodesic, and it is
differentiable in every chart. -/
theorem IsSpacetimeGeodesic.curveDiffAt {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t : ℝ} (ht : t ∈ I) : CurveDiffAt (E := E) γ t := by
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t ht
  exact curveDiffAt_of_chart (h.continuousAt S ht) he (hKe t htK)
    (hgeo.hasDerivAt t htK).differentiableAt

/-- A small open interval around `t ∈ I` inside `I` on which `γ` stays in the chart `e`. -/
theorem exists_Ioo_chart {γ : ℝ → X} {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hγ : ContinuousAt γ t) {e : OpenPartialHomeomorph X E} (hte : γ t ∈ e.source) :
    ∃ ε > 0, Ioo (t - ε) (t + ε) ⊆ I ∧ ∀ s ∈ Ioo (t - ε) (t + ε), γ s ∈ e.source := by
  have hN : I ∩ γ ⁻¹' e.source ∈ 𝓝 t :=
    Filter.inter_mem (hI.mem_nhds ht) (hγ.preimage_mem_nhds (e.open_source.mem_nhds hte))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, hε, fun s hs => (hball ?_).1, fun s hs => (hball ?_).2⟩ <;>
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]

/-- A space-time geodesic is a chart geodesic on every small interval in a chart. -/
theorem IsSpacetimeGeodesic.chart_Ioo {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t ε : ℝ} (hε : 0 < ε)
    (hsub : Ioo (t - ε) (t + ε) ⊆ I) (hse : ∀ s ∈ Ioo (t - ε) (t + ε), γ s ∈ e.source) :
    (S.metric e he).IsGeodesic (fun s => e (γ s)) (Ioo (t - ε) (t + ε)) :=
  h.chart S he isOpen_Ioo isPreconnected_Ioo ⟨t, by constructor <;> linarith⟩ hsub hse

/-- **`D_t γ' = 0`** along a space-time geodesic, in the intrinsic sense. -/
theorem IsSpacetimeGeodesic.covDA_vel {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t : ℝ} (ht : t ∈ I) : S.covDA γ (vel γ) t = 0 := by
  set c := chartAt E (γ t)
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart h.1 ht (h.continuousAt S ht) htc
  have hg := h.chart_Ioo S hc hε hsub hse
  have htK : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hev : rep c γ (vel γ) =ᶠ[𝓝 t] deriv (fun s => c (γ s)) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htK) fun s hs =>
      (deriv_chart (h.curveDiffAt S (hsub hs)) hc (hse s hs)).symm
  have : S.covDA γ (vel γ) t = (S.metric c hc).covD (fun s => c (γ s)) (deriv fun s => c (γ s)) t :=
    LorentzMetric.covD_congr (Filter.EventuallyEq.rfl) hev
  rw [this]
  exact hg.covD_velocity htK

end LorentzSpacetime

end SingularityLab.Geometry
