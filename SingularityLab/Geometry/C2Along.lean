import SingularityLab.Geometry.C2AlongLocal
import SingularityLab.Geometry.C2Spacetime

/-!
# SG-20 core: parallel transport and Jacobi fields along geodesics of an actual `C²` space-time

For an arbitrary finite-dimensional `E`, an arbitrary Hausdorff second-countable `X` with a smooth
atlas, an arbitrary `S : LorentzSpacetimeC2 E X` (chart metrics only `C²`) and an arbitrary
space-time geodesic `γ` on a nonempty open connected `I` (not assumed inside one chart, not
assumed bounded):

* chart dictionary in **every** atlas chart: pairing (`gA_chart`), curvature (`riemA_chart`),
  Ricci (`ricA_chart`), fixed-chart regularity (`alongDiffAt_iff_chart`), the covariant derivative
  (`rep_covDA`, from the SG-18 `C²` pullback law `ChartMapC3.covD_pullback` along the actual
  transition), parallel (`parallelAt_iff_chart`) and Jacobi (`isJacobiAlong_iff_chart`) predicates;
* germ / linearity (`covDA_congr`, `covDA_add`, `covDA_smul`, …), product rule `hasDerivAt_gA`;
* **parallel transport on the whole `I`**: uniqueness (`IsParallelAlong.eqOn`, open–closed
  propagation through local linear-ODE uniqueness), existence (`exists_parallelAlong`, chart-local
  continuous-coefficient solutions transported by the actual transition derivatives and glued by
  the metric-independent `glue_exists`), constant pairing, `vel γ` parallel (`parallel_vel`);
* **Jacobi initial-value problem on the whole `I`**: uniqueness of `(J, D_tJ)`
  (`IsJacobiAlong.eqOn`), existence (`exists_jacobiAlong`, from the true first-order system),
  linear combinations (`IsJacobiAlong.sum`), propagation of orthogonality to `γ'`
  (`IsJacobiAlong.perp`).

No smooth metric, no `C³`/curvature-`C¹` hypothesis, no solution or frame is an input.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

/-- `covD` depends only on the germs of the curve and of the field. -/
theorem covD_congr₂ {M : LorentzMetricC2 E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ}
    (hγ : γ₁ =ᶠ[𝓝 t] γ₂) (hV : V₁ =ᶠ[𝓝 t] V₂) : M.covD γ₁ V₁ t = M.covD γ₂ V₂ t := by
  simp only [covD, hγ.deriv_eq, hγ.self_of_nhds, hV.deriv_eq, hV.self_of_nhds]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-! ### Chart dictionary -/

theorem met_mem_U (x : X) : chartAt E x x ∈ (S.met x).U := by
  simp only [met]; rw [S.domain]; exact (chartAt E x).map_source (mem_chart_source E x)

theorem metric_mem_U {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) : e x ∈ (S.metric e he).U := by
  rw [S.domain]; exact e.map_source hx

/-- **Representative independence of the pairing.** -/
theorem gA_chart {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t) :=
  S.g_trD (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t) (W t)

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

/-- Fixed-chart regularity can be read in any atlas chart. -/
theorem alongDiffAt_iff_chart {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    AlongDiffAt γ V t ↔ DifferentiableAt ℝ (rep e γ V) t :=
  ⟨fun h => differentiableAt_rep hγ (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht h,
    fun h => differentiableAt_rep hγ he (chart_mem_atlas E (γ t)) ht (mem_chart_source E (γ t)) h⟩

/-- **Covariance of the covariant derivative along `γ`**: in every atlas chart `e ∋ γ t`, the
representative of `D_tV` is the chart-`e` covariant derivative of the representative of `V`. -/
theorem rep_covDA {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    rep e γ (S.covDA γ V) t = (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t := by
  set c := chartAt E (γ t) with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ c.source := mem_chart_source E (γ t)
  set C := S.transitionChart hc he
  have hmem : c (γ t) ∈ C.V := mem_transition_source htc ht
  have key := LorentzMetricC2.ChartMapC3.covD_pullback (C := C) (c := fun s => c (γ s))
    (Vf := rep c γ V) hmem hγ.2 hV
  have hcurve : (fun s => C.φ (c (γ s))) =ᶠ[𝓝 t] fun s => e (γ s) :=
    (chart_curve_eventuallyEq hγ.1 htc).symm
  have hfield : (fun s => fderiv ℝ C.φ (c (γ s)) (rep c γ V s)) =ᶠ[𝓝 t] rep e γ V :=
    (rep_eventuallyEq hγ.1 hc he htc ht).symm
  rw [LorentzMetricC2.covD_congr₂ hcurve hfield] at key
  rw [key]
  have hΓ : C.pullback.Γ (c (γ t)) = (S.metric c hc).Γ (c (γ t)) :=
    LorentzMetricC2.Γ_eq_of_eqOn (transition c e).open_source
      (S.transitionChart_pullback_g hc he) hmem
  simp only [rep, covDA, met, LorentzMetricC2.covD, hΓ]
  rfl

/-- **Product rule along `γ`**: `(g(V,W))' = g(D_tV,W) + g(V,D_tW)`. -/
theorem hasDerivAt_gA {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    (hV : AlongDiffAt γ V t) (hW : AlongDiffAt γ W t) :
    HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t := by
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have htc : γ t ∈ (chartAt E (γ t)).source := mem_chart_source E (γ t)
  have h := (S.metric _ hc).hasDerivAt_g_along (γ := fun s => chartAt E (γ t) (γ s))
    (S.metric_mem_U hc htc) hγ.2 hV hW
  have h' := h.congr_of_eventuallyEq (S.gA_eventuallyEq hγ.1 hc htc)
  rw [rep_chartAt, rep_chartAt] at h'
  exact h'

/-! ### Germ and linearity -/

theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)

theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm

theorem rep_add_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V W : ℝ → E) :
    rep e γ (V + W) = rep e γ V + rep e γ W := funext fun s => rep_add e γ V W s

theorem rep_smul_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ) (V : ℝ → E) :
    rep e γ (c • V) = c • rep e γ V := funext fun s => rep_smul e γ c V s

theorem AlongDiffAt.add {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hV : AlongDiffAt γ V t)
    (hW : AlongDiffAt γ W t) : AlongDiffAt γ (V + W) t := by
  unfold AlongDiffAt; rw [rep_add_fun]; exact hV.add hW

theorem AlongDiffAt.smul {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (c : ℝ) (hV : AlongDiffAt γ V t) :
    AlongDiffAt γ (c • V) t := by
  unfold AlongDiffAt; rw [rep_smul_fun]; exact hV.const_smul c

theorem covDA_add {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (hV : AlongDiffAt γ V t)
    (hW : AlongDiffAt γ W t) : S.covDA γ (V + W) t = S.covDA γ V t + S.covDA γ W t := by
  simp only [covDA, LorentzMetricC2.covD, rep_add_fun, Pi.add_apply, deriv_add hV hW, map_add]
  abel

theorem covDA_smul {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (c : ℝ) (hV : AlongDiffAt γ V t) :
    S.covDA γ (c • V) t = c • S.covDA γ V t := by
  simp only [covDA, LorentzMetricC2.covD, rep_smul_fun, Pi.smul_apply, deriv_const_smul c hV,
    map_smul, smul_add]

/-! ### Geodesic velocity -/

/-- **`D_t γ' = 0`** along a space-time geodesic. -/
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
  have : S.covDA γ (vel γ) t =
      (S.metric c hc).covD (fun s => c (γ s)) (deriv fun s => c (γ s)) t :=
    LorentzMetricC2.covD_congr hev
  rw [this]
  exact hg.covD_velocity htK

/-! ### Parallel transport -/

theorem ParallelAt.congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : S.ParallelAt γ V t) : S.ParallelAt γ W t :=
  ⟨alongDiffAt_congr h hV.1, (S.covDA_congr h).symm.trans hV.2⟩

/-- **Chart dictionary for parallel fields.** -/
theorem parallelAt_iff_chart {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    S.ParallelAt γ V t ↔ HasDerivAt (rep e γ V)
      (-(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t) (rep e γ V t)) t := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  constructor
  · rintro ⟨hd, h0⟩
    have hde := differentiableAt_rep hγ hc he htc ht hd
    have h1 := S.rep_covDA hγ hd he ht
    rw [show rep e γ (S.covDA γ V) t = 0 by simp [rep, h0]] at h1
    have : deriv (rep e γ V) t = -(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t)
        (rep e γ V t) := by
      simp only [LorentzMetricC2.covD] at h1; exact eq_neg_of_add_eq_zero_left h1.symm
    rw [← this]; exact hde.hasDerivAt
  · intro h
    have hd := differentiableAt_rep hγ he hc ht htc h.differentiableAt
    refine ⟨hd, ?_⟩
    have h1 := S.rep_covDA hγ hd he ht
    have h2 : (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t = 0 := by
      simp only [LorentzMetricC2.covD, h.deriv, neg_add_cancel]
    rw [h2] at h1
    exact trD_injective hc he htc ht (by simpa [rep] using h1)

/-- **Uniqueness of parallel fields** along a space-time geodesic, on any connected open
subinterval (not assumed inside one chart). -/
theorem IsParallelAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {V W : ℝ → E}
    (hV : S.IsParallelAlong γ V K) (hW : S.IsParallelAlong γ W K) {s : ℝ} (hs : s ∈ K)
    (h0 : V s = W s) : EqOn V W K := by
  refine subset_of_open_closed (A := {r | V r = W r}) hKc ?_ ?_ hs h0
  · intro r hr hVW
    have hc := chart_mem_atlas E (γ r)
    have hrc := mem_chart_source E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    have hd : ∀ r' ∈ Ioo (r - ε) (r + ε), CurveDiffAt (E := E) γ r' := fun r' hr' =>
      hγ.curveDiffAt S (hKI (hsub hr'))
    have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
    have hγc : ContinuousAt (fun s => chartAt E (γ r) (γ s)) r :=
      (hg.hasDerivAt r hrL).continuousAt
    have hΓc : ContinuousAt (fun r' => (S.metric _ hc).Γ (chartAt E (γ r) (γ r'))) r :=
      ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun s => chartAt E (γ r) (γ s)) (x := r)
        ((S.metric _ hc).continuousAt_Γ (hg.mem_U r hrL)) hγc
    have heq := linear_eventuallyEq (A := fun r' => -(S.metric _ hc).Γ (chartAt E (γ r) (γ r'))
        (deriv (fun s => chartAt E (γ r) (γ s)) r'))
      (α := rep (chartAt E (γ r)) γ V) (β := rep (chartAt E (γ r)) γ W)
      (hΓc.clm_apply (hg.hasDerivAt_deriv r hrL).continuousAt).neg
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hV r' (hsub hr')))
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hrL) fun r' hr' =>
        (S.parallelAt_iff_chart (hd r' hr') hc (hse r' hr')).1 (hW r' (hsub hr')))
      (by simp only [rep]; rw [show V r = W r from hVW])
    filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
    rw [← pref_rep hc (hse r' hr') (V := V), ← pref_rep hc (hse r' hr') (V := W)]
    simp only [pref, h']
  · intro r hr hfreq
    have hrc := mem_chart_source E (γ r)
    have := tendsto_nhds_unique_of_frequently_eq (hV r hr).1.continuousAt
      (hW r hr).1.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [show V r' = W r' from hr'])
    simpa [rep, trD_self hrc] using this

/-- **Parallel transport along a space-time geodesic on its whole interval**, with arbitrary
initial vector (in the preferred chart at `γ t₀`). -/
theorem exists_parallelAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (v : E) : ∃ V, S.IsParallelAlong γ V I ∧ V t₀ = v := by
  refine glue_exists hγ.2.1 (S.ParallelAt γ) (fun V t => V t)
    (fun h hV => ParallelAt.congr S h hV) (fun h => h.self_of_nhds) ?_
    (fun hKo hKc hKI hV hW s hs h0 => IsParallelAlong.eqOn S hγ hKo hKc hKI hV hW hs h0) ht₀ v
  intro t ht
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨W, hW0, hW⟩ := (S.metric _ hc).exists_parallel hg (c := t - ε / 2) (d := t + ε / 2)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s) ⟨hs.1.le, hs.2.le⟩
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b)
  refine ⟨pref (chartAt E (γ t)) γ W, fun r hr => ?_, ?_⟩
  · have hrep : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ W) =ᶠ[𝓝 r] W :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) fun r' hr' => rep_pref hc (hse r' (hK hr'))
    rw [S.parallelAt_iff_chart (hγ.curveDiffAt S (hsub (hK hr))) hc (hse r (hK hr)),
      hrep.self_of_nhds]
    exact (hW r ⟨hr.1.le, hr.2.le⟩).congr_of_eventuallyEq hrep
  · simp only [pref, hW0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hse s (hK hs)) b

/-- Parallel transport preserves the pairing on the whole interval. -/
theorem IsParallelAlong.gA_const {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V W : ℝ → E} (hV : S.IsParallelAlong γ V I) (hW : S.IsParallelAlong γ W I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : S.gA γ V W s = S.gA γ V W t := by
  have hd : ∀ u ∈ I, HasDerivAt (S.gA γ V W) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hV u hu).1 (hW u hu).1
    rwa [show S.gA γ (S.covDA γ V) W u + S.gA γ V (S.covDA γ W) u = 0 by
      simp [gA, (hV u hu).2, (hW u hu).2]] at this
  exact hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hd u hu).deriv)
    hs ht

theorem IsParallelAlong.add {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E}
    (hV : S.IsParallelAlong γ V I) (hW : S.IsParallelAlong γ W I) :
    S.IsParallelAlong γ (V + W) I := fun t ht =>
  ⟨AlongDiffAt.add (hV t ht).1 (hW t ht).1, by rw [S.covDA_add (hV t ht).1 (hW t ht).1, (hV t ht).2,
    (hW t ht).2, add_zero]⟩

theorem IsParallelAlong.smul {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} (c : ℝ)
    (hV : S.IsParallelAlong γ V I) : S.IsParallelAlong γ (c • V) I := fun t ht =>
  ⟨AlongDiffAt.smul c (hV t ht).1, by rw [S.covDA_smul c (hV t ht).1, (hV t ht).2, smul_zero]⟩

/-- The velocity of a space-time geodesic is parallel along it. -/
theorem IsSpacetimeGeodesic.parallel_vel {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) : S.IsParallelAlong γ (vel γ) I := by
  intro t ht
  refine ⟨?_, h.covDA_vel S ht⟩
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart h.1 ht (h.continuousAt S ht) htc
  have hg := h.chart_Ioo S hc hε hsub hse
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hev : deriv (fun s => chartAt E (γ t) (γ s)) =ᶠ[𝓝 t] rep (chartAt E (γ t)) γ (vel γ) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs =>
      deriv_chart (h.curveDiffAt S (hsub hs)) hc (hse s hs)
  exact (hg.hasDerivAt_deriv t htL).differentiableAt.congr_of_eventuallyEq hev.symm

/-! ### Jacobi fields -/

theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2

/-- On an open set mapped into a chart, the chart representative of `D_t J` is the chart covariant
derivative of the representative of `J` (germ form). -/
theorem rep_covDA_eventuallyEq {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} (hJ : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s)
    {t : ℝ} (ht : t ∈ K) :
    rep e γ (S.covDA γ J) =ᶠ[𝓝 t] (S.metric e he).covD (fun s => e (γ s)) (rep e γ J) :=
  Filter.mem_of_superset (hK.mem_nhds ht) fun s hs =>
    S.rep_covDA (hγ.curveDiffAt S (hKI hs))
      (differentiableAt_rep (hγ.curveDiffAt S (hKI hs)) he (chart_mem_atlas E (γ s)) (hKe s hs)
        (mem_chart_source E (γ s)) (hJ s hs)) he (hKe s hs)

/-- **Chart dictionary for Jacobi fields**: on an open subinterval mapped into a chart `e`, the
intrinsic Jacobi equation holds iff the chart representative is a chart Jacobi field. -/
theorem isJacobiAlong_iff_chart {γ : ℝ → X} {I K : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hKe : ∀ s ∈ K, γ s ∈ e.source) {J : ℝ → E} :
    S.IsJacobiAlong γ J K ↔ (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) K := by
  have hd : ∀ s ∈ K, CurveDiffAt (E := E) γ s := fun s hs => hγ.curveDiffAt S (hKI hs)
  have hcs : ∀ s ∈ K, chartAt E (γ s) ∈ atlas E X := fun s _ => chart_mem_atlas E (γ s)
  have hms : ∀ s ∈ K, γ s ∈ (chartAt E (γ s)).source := fun s _ => mem_chart_source E (γ s)
  constructor
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs =>
      differentiableAt_rep (hd s hs) (hcs s hs) he (hms s hs) (hKe s hs) (hJ s hs).1.1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      differentiableAt_rep (hd t ht) (hcs t ht) he (hms t ht) (hKe t ht) (hJ t ht).1.2
    refine ⟨hJe t ht, hPe.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [← LorentzMetricC2.covD_congr hev,
      ← S.rep_covDA (hd t ht) (hJ t ht).1.2 he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)]
    simp only [rep, ← map_add, (hJ t ht).2, map_zero]
  · intro hJ t ht
    have hJe : ∀ s ∈ K, DifferentiableAt ℝ (rep e γ J) s := fun s hs => (hJ s hs).1
    have hev := S.rep_covDA_eventuallyEq hγ hK hKI he hKe hJe ht
    have hPe : DifferentiableAt ℝ (rep e γ (S.covDA γ J)) t :=
      (hJ t ht).2.1.congr_of_eventuallyEq hev
    have hPc := differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) hPe
    refine ⟨⟨differentiableAt_rep (hd t ht) he (hcs t ht) (hKe t ht) (hms t ht) (hJe t ht),
      hPc⟩, ?_⟩
    have h3 := (hJ t ht).2.2
    rw [← LorentzMetricC2.covD_congr hev,
      ← S.rep_covDA (hd t ht) hPc he (hKe t ht),
      deriv_chart (hd t ht) he (hKe t ht), ← S.riemA_chart he (hKe t ht)] at h3
    simp only [rep, ← map_add] at h3
    exact trD_injective (hcs t ht) he (hms t ht) (hKe t ht) (h3.trans (map_zero _).symm)

/-- **Uniqueness of Jacobi fields** along a space-time geodesic from `(J, D_tJ)` at one point, on
any connected open subinterval; `J` and `D_tJ` agree there. -/
theorem IsJacobiAlong.eqOn₂ {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) :
    K ⊆ {r | J₁ r = J₂ r ∧ S.covDA γ J₁ r = S.covDA γ J₂ r} := by
  refine subset_of_open_closed hKc ?_ ?_ hs ⟨hJ, hP⟩
  · rintro r hr ⟨hJr, hPr⟩
    have hc := chart_mem_atlas E (γ r)
    have hrc := mem_chart_source E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
    have hL := fun {J} (hJ : S.IsJacobiAlong γ J K) =>
      (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hsub.trans hKI) hc hse (J := J)).1
        fun r' hr' => hJ r' (hsub hr')
    have hcov : ∀ {J}, S.IsJacobiAlong γ J K →
        (S.metric _ hc).covD (fun s => chartAt E (γ r) (γ s)) (rep (chartAt E (γ r)) γ J) r =
          S.covDA γ J r := fun {J} hJ => by
      rw [← S.rep_covDA (hγ.curveDiffAt S (hKI hr)) (hJ r hr).1.1 hc hrc, rep_chartAt]
    have heq := LorentzMetricC2.IsJacobiField.eventuallyEq hg isOpen_Ioo subset_rfl (hL h₁)
      (hL h₂) hrL (by simp only [rep, hJr]) (by rw [hcov h₁, hcov h₂, hPr])
    have hJJ : J₁ =ᶠ[𝓝 r] J₂ := by
      filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
      rw [← pref_rep hc (hse r' hr') (V := J₁), ← pref_rep hc (hse r' hr') (V := J₂)]
      simp only [pref, h']
    filter_upwards [hJJ.eventuallyEq_nhds] with r' h'
    exact ⟨h'.self_of_nhds, S.covDA_congr h'⟩
  · intro r hr hfreq
    have hrc := mem_chart_source E (γ r)
    have e1 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).1.1.continuousAt
      (h₂ r hr).1.1.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.1])
    have e2 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).1.2.continuousAt
      (h₂ r hr).1.2.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.2])
    simp only [rep, trD_self hrc, ContinuousLinearMap.id_apply] at e1 e2
    exact ⟨e1, e2⟩

theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K :=
  fun _ hr => (IsJacobiAlong.eqOn₂ S hγ hKo hKc hKI h₁ h₂ hs hJ hP hr).1

/-- Local solvability of the Jacobi equation with arbitrary data (chart neighbourhoods). -/
theorem jacobi_local_solvable {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) (t : ℝ)
    (ht : t ∈ I) : ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b : E × E, ∃ J, (∀ r ∈ K, S.JacobiAt γ J r) ∧ (J s, S.covDA γ J s) = b := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
  have hg := hγ.chart_Ioo S hc hε hsub hse
  have hK : Ioo (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨Ioo (t - ε / 2) (t + ε / 2), isOpen_Ioo, isPreconnected_Ioo,
    ⟨by linarith, by linarith⟩, hK.trans hsub, fun s hs b => ?_⟩
  obtain ⟨Jc, hJ0, hP0, hJc⟩ := (S.metric _ hc).exists_jacobi hg (c := t - ε / 2)
    (d := t + ε / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (t₀ := s)
    ⟨hs.1.le, hs.2.le⟩ (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.1)
    (trD (chartAt E (γ s)) (chartAt E (γ t)) (γ s) b.2)
  have hKe : ∀ r ∈ Ioo (t - ε / 2) (t + ε / 2), γ r ∈ (chartAt E (γ t)).source :=
    fun r hr => hse r (hK hr)
  have hrep : EqOn (rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc)) Jc
      (Ioo (t - ε / 2) (t + ε / 2)) := fun r hr => rep_pref hc (hKe r hr)
  have hJac : S.IsJacobiAlong γ (pref (chartAt E (γ t)) γ Jc) (Ioo (t - ε / 2) (t + ε / 2)) :=
    (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hK.trans hsub) hc hKe).2
      ((hJc.mono Ioo_subset_Icc_self).congr isOpen_Ioo fun r hr => (hrep hr).symm)
  refine ⟨pref (chartAt E (γ t)) γ Jc, hJac, Prod.ext ?_ ?_⟩
  · simp only [pref, hJ0]
    exact trD_inv (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) b.1
  · have hev : rep (chartAt E (γ t)) γ (pref (chartAt E (γ t)) γ Jc) =ᶠ[𝓝 s] Jc :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => hrep hr
    have h1 := S.rep_covDA (hγ.curveDiffAt S (hsub (hK hs))) (hJac s hs).1.1 hc (hKe s hs)
    rw [LorentzMetricC2.covD_congr hev, hP0] at h1
    exact trD_injective (chart_mem_atlas E (γ s)) hc (mem_chart_source E (γ s)) (hKe s hs) h1

/-- **Jacobi fields along a space-time geodesic on its whole interval** with arbitrary initial data
`(J(t₀), D_tJ(t₀))`. -/
theorem exists_jacobiAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (j p : E) : ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p := by
  obtain ⟨J, hJ, h0⟩ := glue_exists hγ.2.1 (S.JacobiAt γ) (fun J t => (J t, S.covDA γ J t))
    (fun h hJ => JacobiAt.congr S h hJ)
    (fun h => by simp only [h.self_of_nhds, S.covDA_congr h])
    (fun t ht => S.jacobi_local_solvable hγ t ht)
    (fun hKo hKc hKI hJ₁ hJ₂ s hs h0 => IsJacobiAlong.eqOn S hγ hKo hKc hKI hJ₁ hJ₂ hs
      (congrArg Prod.fst h0) (congrArg Prod.snd h0)) ht₀ (j, p)
  exact ⟨J, hJ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩

/-- **Linearity**: finite linear combinations of Jacobi fields are Jacobi fields, and `D_t` is
linear on them. -/
theorem IsJacobiAlong.sum {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) {J : ι → ℝ → E} (hJ : ∀ j ∈ s, S.IsJacobiAlong γ (J j) I) :
    S.IsJacobiAlong γ (fun τ => ∑ j ∈ s, c j • J j τ) I ∧
      ∀ t ∈ I, S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t := by
  have loc : ∀ t ∈ I, S.JacobiAt γ (fun τ => ∑ j ∈ s, c j • J j τ) t ∧
      S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t := by
    intro t ht
    have hc := chart_mem_atlas E (γ t)
    have htc := mem_chart_source E (γ t)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) htc
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hJc : ∀ j ∈ s, (S.metric _ hc).IsJacobiField (fun r => chartAt E (γ t) (γ r))
        (rep (chartAt E (γ t)) γ (J j)) (Ioo (t - ε) (t + ε)) := fun j hj =>
      (S.isJacobiAlong_iff_chart hγ isOpen_Ioo hsub hc hse).1 fun r hr => hJ j hj r (hsub hr)
    have hrep : rep (chartAt E (γ t)) γ (fun τ => ∑ j ∈ s, c j • J j τ) =
        fun τ => ∑ j ∈ s, c j • rep (chartAt E (γ t)) γ (J j) τ := by
      funext τ; simp [rep, map_sum, map_smul]
    have hsum : (S.metric _ hc).IsJacobiField (fun r => chartAt E (γ t) (γ r))
        (rep (chartAt E (γ t)) γ (fun τ => ∑ j ∈ s, c j • J j τ)) (Ioo (t - ε) (t + ε)) := by
      rw [hrep]; exact LorentzMetricC2.IsJacobiField.sum isOpen_Ioo s c hJc
    have hJa := (S.isJacobiAlong_iff_chart hγ isOpen_Ioo hsub hc hse).2 hsum
    refine ⟨hJa t htL, ?_⟩
    have h1 := S.rep_covDA (hγ.curveDiffAt S ht) (hJa t htL).1.1 hc htc
    rw [rep_chartAt, hrep, LorentzMetricC2.covD_sum s c _ fun j hj => (hJc j hj t htL).1] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← S.rep_covDA (hγ.curveDiffAt S ht) (hJ j hj t ht).1.1 hc htc, rep_chartAt]
  exact ⟨fun t ht => (loc t ht).1, fun t ht => (loc t ht).2⟩

/-- **Perpendicularity propagates** along Jacobi fields: if `g(γ',J)` and `g(γ',D_tJ)` vanish at
one parameter, they vanish on the whole interval. -/
theorem IsJacobiAlong.perp {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : S.gA γ (vel γ) J t₀ = 0) (h1 : S.gA γ (vel γ) (S.covDA γ J) t₀ = 0) {t : ℝ}
    (ht : t ∈ I) : S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0 := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) (S.covDA γ J)) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1.2
    have hR : S.gA γ (vel γ) (S.covDA γ (S.covDA γ J)) u = 0 := by
      have heq := eq_neg_of_add_eq_zero_left (hJ u hu).2
      simp only [gA, heq, map_neg, riemA, (S.met (γ u)).g_riem_tangent (S.met_mem_U (γ u)),
        neg_zero]
    rwa [show S.gA γ (S.covDA γ (vel γ)) (S.covDA γ J) u = 0 by
      simp [gA, (hv u hu).2], hR, add_zero] at this
  have hhc : ∀ u ∈ I, S.gA γ (vel γ) (S.covDA γ J) u = 0 := fun u hu => by
    rw [hγ.1.is_const_of_deriv_eq_zero hγ.2.1
      (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hdh u hu).deriv) hu ht₀, h1]
  have hdf : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) J) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1.1
    rwa [show S.gA γ (S.covDA γ (vel γ)) J u = 0 by simp [gA, (hv u hu).2], hhc u hu,
      add_zero] at this
  refine ⟨?_, hhc t ht⟩
  rw [hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdf u hu).deriv) ht ht₀, h0]

end LorentzSpacetimeC2

end SingularityLab.Geometry
