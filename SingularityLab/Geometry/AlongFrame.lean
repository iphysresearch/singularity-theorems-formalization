import SingularityLab.Geometry.AlongODE
import SingularityLab.Geometry.ConjugateNull

/-!
# SG-02 closeout 2: frames, Jacobi tensors and focusing along a whole space-time geodesic

Everything here is stated on the whole parameter interval `I` of a space-time geodesic in a
`LorentzSpacetime`; **no hypothesis that `γ(I)` (or a closed subsegment) lies in one chart**.

* `IsTimelikeFrameAlong`, `IsNullFrameAlong`: parallel (orthonormal / null-screen) frames along `γ`
  in the intrinsic sense; existence from initial data at one parameter
  (`exists_timelikeFrameAlong`, `exists_nullFrameAlong`), the velocity is parallel and a null
  velocity never vanishes (`IsSpacetimeGeodesic.vel_ne_zero`).
* chart dictionary on chart subintervals (`IsTimelikeFrameAlong.chartFrame`, `.chartFrame` null).
* `jacobiMatA`, `jacobiMatA'`, `tidalA`: `A_{ij} = g(e_i,J_j)`, `P_{ij} = g(e_i,D_tJ_j)`,
  `K_{ij} = g(e_i, R(e_j,γ')γ')` — intrinsic, equal to the chart matrices in every chart.
* `timelike_matrix_data_along`, `null_matrix_data_along`: `A' = P`, `P' = −KA`, `Kᵀ = K` on all
  of `I`; `tidalA_trace_timelike/null`: `tr K = Ric(γ',γ')`.
* lifted results on an **arbitrary closed segment** `[t₀,t₁] ⊆ I`: two-branch Raychaudhuri
  (`raychaudhuri_timelike_along`, `raychaudhuri_null_along`), amplitude
  (`hasDerivAt_amplitude_along`), budget focusing (`focusing_timelike_along`,
  `focusing_null_along`), conjugate points (`IsConjugateAlong`, `conjugate_of_det_zero_along`,
  `conjugate_of_det_zero_null_along`, `conjugate_of_budget_along`,
  `conjugate_of_budget_null_along`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-! ### Velocity and perpendicularity -/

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

/-- `g(γ',γ')` is constant along a space-time geodesic. -/
theorem IsSpacetimeGeodesic.gA_vel_const {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    S.gA γ (vel γ) (vel γ) s = S.gA γ (vel γ) (vel γ) t :=
  IsParallelAlong.gA_const S h (h.parallel_vel S) (h.parallel_vel S) hs ht

/-- A space-time geodesic whose velocity vanishes somewhere has zero velocity everywhere; hence a
nonzero (e.g. null) tangent stays nonzero on the whole interval. -/
theorem IsSpacetimeGeodesic.vel_ne_zero {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h0 : vel (E := E) γ t₀ ≠ 0) {t : ℝ} (ht : t ∈ I) :
    vel (E := E) γ t ≠ 0 := by
  intro hz
  have hrep0 : ∀ c : OpenPartialHomeomorph X E, rep c γ (fun _ => (0 : E)) = fun _ => 0 :=
    fun c => funext fun s => by simp [rep]
  have hzero : S.IsParallelAlong γ (fun _ => (0 : E)) I := fun r _ =>
    ⟨by rw [hrep0]; exact differentiableAt_const _, by
      simp only [covDA, hrep0, LorentzMetric.covD, deriv_const', map_zero, add_zero]⟩
  exact h0 (IsParallelAlong.eqOn S h h.1 h.2.1 subset_rfl (h.parallel_vel S) hzero ht hz ht₀)

/-- **Perpendicularity propagates** along Jacobi fields: if `g(γ',J)` and `g(γ',D_tJ)` vanish at
one parameter, they vanish on the whole interval. -/
theorem IsJacobiAlong.perp {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : S.gA γ (vel γ) J t₀ = 0) (h1 : S.gA γ (vel γ) (S.covDA γ J) t₀ = 0) {t : ℝ}
    (ht : t ∈ I) : S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0 := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) (S.covDA γ J)) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).2.1
    have hR : S.gA γ (vel γ) (S.covDA γ (S.covDA γ J)) u = 0 := by
      have heq := eq_neg_of_add_eq_zero_left (hJ u hu).2.2
      have hU : chartAt E (γ u) (γ u) ∈ (S.met (γ u)).U := by
        simp only [met]; rw [S.domain]; exact (chartAt E (γ u)).map_source (mem_chart_source E _)
      simp only [gA, heq, map_neg, riemA, (S.met (γ u)).g_riem_tangent hU, neg_zero]
    rwa [show S.gA γ (S.covDA γ (vel γ)) (S.covDA γ J) u = 0 by
      simp [gA, (hv u hu).2], hR, add_zero] at this
  have hhc : ∀ u ∈ I, S.gA γ (vel γ) (S.covDA γ J) u = 0 := fun u hu => by
    rw [hγ.1.is_const_of_deriv_eq_zero hγ.2.1
      (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hdh u hu).deriv) hu ht₀, h1]
  have hdf : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) J) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1
    rwa [show S.gA γ (S.covDA γ (vel γ)) J u = 0 by simp [gA, (hv u hu).2], hhc u hu,
      add_zero] at this
  refine ⟨?_, hhc t ht⟩
  rw [hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdf u hu).deriv) ht ht₀, h0]

/-! ### Parallel frames along a space-time geodesic -/

variable {d : ℕ}

/-- **Timelike parallel orthonormal frame along a space-time geodesic** (intrinsic). -/
structure IsTimelikeFrameAlong (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  unit : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = -1
  perp : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0

/-- **Null parallel frame `(k = γ', l, e)` along a space-time geodesic** (intrinsic screen `e`). -/
structure IsNullFrameAlong (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel_l : S.IsParallelAlong γ l I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  null : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0
  null_l : ∀ t ∈ I, S.gA γ l l t = 0
  cross : ∀ t ∈ I, S.gA γ (vel γ) l t = -1
  perp_k : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  perp_l : ∀ t ∈ I, ∀ i, S.gA γ l (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0

theorem met_mem_U (x : X) : chartAt E x x ∈ (S.met x).U := by
  simp only [met]; rw [S.domain]; exact (chartAt E x).map_source (mem_chart_source E x)

/-- Existence of a timelike parallel orthonormal frame on the whole interval from a unit timelike
velocity at one parameter. -/
theorem exists_timelikeFrameAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hdim : Module.finrank ℝ E = d + 1) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hunit : S.gA γ (vel γ) (vel γ) t₀ = -1) : ∃ e : Fin d → ℝ → E, S.IsTimelikeFrameAlong γ e I := by
  obtain ⟨e₀, hperp₀, hon₀⟩ := (S.met (γ t₀)).exists_orthonormal_perp_timelike
    (S.met_mem_U (γ t₀)) hunit hdim
  choose e he using fun i => S.exists_parallelAlong hγ ht₀ (e₀ i)
  have hv := hγ.parallel_vel S
  refine ⟨e, hγ, fun i => (he i).1, fun t ht => (hγ.gA_vel_const S ht ht₀).trans hunit,
    fun t ht i => ?_, fun t ht i j => ?_⟩
  · rw [IsParallelAlong.gA_const S hγ hv (he i).1 ht ht₀]
    simpa [gA, (he i).2] using hperp₀ i
  · rw [IsParallelAlong.gA_const S hγ (he i).1 (he j).1 ht ht₀]
    simpa [gA, (he i).2, (he j).2] using hon₀ i j

/-- Existence of a null parallel frame on the whole interval from a nonzero null velocity at one
parameter. -/
theorem exists_nullFrameAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hnull : S.gA γ (vel γ) (vel γ) t₀ = 0) (hne : vel (E := E) γ t₀ ≠ 0) :
    ∃ (l : ℝ → E) (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I := by
  obtain ⟨l₀, e₀, hll, hkl, hke, hle, hee⟩ := (S.met (γ t₀)).exists_null_frame_at
    (S.met_mem_U (γ t₀)) hnull hne hdim
  obtain ⟨l, hl⟩ := S.exists_parallelAlong hγ ht₀ l₀
  choose e he using fun i => S.exists_parallelAlong hγ ht₀ (e₀ i)
  have hv := hγ.parallel_vel S
  refine ⟨l, e, hγ, hl.1, fun i => (he i).1, fun t ht => (hγ.gA_vel_const S ht ht₀).trans hnull,
    fun t ht => ?_, fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩
  · rw [IsParallelAlong.gA_const S hγ hl.1 hl.1 ht ht₀]; simpa [gA, hl.2] using hll
  · rw [IsParallelAlong.gA_const S hγ hv hl.1 ht ht₀]; simpa [gA, hl.2] using hkl
  · rw [IsParallelAlong.gA_const S hγ hv (he i).1 ht ht₀]; simpa [gA, (he i).2] using hke i
  · rw [IsParallelAlong.gA_const S hγ hl.1 (he i).1 ht ht₀]
    simpa [gA, hl.2, (he i).2] using hle i
  · rw [IsParallelAlong.gA_const S hγ (he i).1 (he j).1 ht ht₀]
    simpa [gA, (he i).2, (he j).2] using hee i j

/-! ### Chart dictionary on a chart subinterval -/

/-- A chart subinterval: an open interval inside `I` mapped into the chart `e`. -/
structure ChartPiece (γ : ℝ → X) (I : Set ℝ) (e : OpenPartialHomeomorph X E) (L : Set ℝ) :
    Prop where
  isOpen : IsOpen L
  isPreconnected : IsPreconnected L
  nonempty : L.Nonempty
  sub : L ⊆ I
  mem : ∀ s ∈ L, γ s ∈ e.source

/-- Every parameter has a chart piece in its preferred chart. -/
theorem exists_chartPiece {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : ∃ ε > 0, ChartPiece γ I (chartAt E (γ t)) (Ioo (t - ε) (t + ε)) := by
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht)
    (mem_chart_source E (γ t))
  exact ⟨ε, hε, isOpen_Ioo, isPreconnected_Ioo, ⟨t, by constructor <;> linarith⟩, hsub, hse⟩

theorem ChartPiece.geodesic {γ : ℝ → X} {I L : Set ℝ} {e : OpenPartialHomeomorph X E}
    (hL : ChartPiece γ I e L) (hγ : S.IsSpacetimeGeodesic γ I) (he : e ∈ atlas E X) :
    (S.metric e he).IsGeodesic (fun s => e (γ s)) L :=
  hγ.chart S he hL.isOpen hL.isPreconnected hL.nonempty hL.sub hL.mem

/-- **Chart dictionary for timelike frames.** -/
theorem IsTimelikeFrameAlong.chartFrame {γ : ℝ → X} {e : Fin d → ℝ → E} {I L : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X)
    (hL : ChartPiece γ I c L) :
    (S.metric c hc).IsTimelikeFrame (fun s => c (γ s)) (fun i => rep c γ (e i)) L := by
  have hg := hL.geodesic S hF.geod hc
  have hd : ∀ s ∈ L, CurveDiffAt (E := E) γ s := fun s hs => hF.geod.curveDiffAt S (hL.sub hs)
  refine ⟨hg.mem_U, hg.hasDerivAt, hg.hasDerivAt_deriv, fun i t ht => ?_, fun t ht => ?_,
    fun t ht i => ?_, fun t ht i j => ?_⟩
  · exact (S.parallelAt_iff_chart (hd t ht) hc (hL.mem t ht)).1 (hF.parallel i t (hL.sub ht))
  · rw [deriv_chart (hd t ht) hc (hL.mem t ht), ← S.gA_chart hc (hL.mem t ht)]
    exact hF.unit t (hL.sub ht)
  · rw [deriv_chart (hd t ht) hc (hL.mem t ht), ← S.gA_chart hc (hL.mem t ht)]
    exact hF.perp t (hL.sub ht) i
  · rw [← S.gA_chart hc (hL.mem t ht)]
    exact hF.orthonormal t (hL.sub ht) i j

/-- **Chart dictionary for null frames.** -/
theorem IsNullFrameAlong.chartFrame {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I L : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X)
    (hL : ChartPiece γ I c L) :
    (S.metric c hc).IsNullFrame (fun s => c (γ s)) (rep c γ l) (fun i => rep c γ (e i)) L := by
  have hg := hL.geodesic S hF.geod hc
  have hd : ∀ s ∈ L, CurveDiffAt (E := E) γ s := fun s hs => hF.geod.curveDiffAt S (hL.sub hs)
  refine ⟨hg.mem_U, hg.hasDerivAt, hg.hasDerivAt_deriv, fun t ht => ?_, fun i t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_,
    fun t ht i j => ?_⟩
  · exact (S.parallelAt_iff_chart (hd t ht) hc (hL.mem t ht)).1 (hF.parallel_l t (hL.sub ht))
  · exact (S.parallelAt_iff_chart (hd t ht) hc (hL.mem t ht)).1 (hF.parallel i t (hL.sub ht))
  all_goals first
    | (rw [deriv_chart (hd t ht) hc (hL.mem t ht), ← S.gA_chart hc (hL.mem t ht)])
    | (rw [← S.gA_chart hc (hL.mem t ht)])
  · exact hF.null t (hL.sub ht)
  · exact hF.null_l t (hL.sub ht)
  · exact hF.cross t (hL.sub ht)
  · exact hF.perp_k t (hL.sub ht) i
  · exact hF.perp_l t (hL.sub ht) i
  · exact hF.orthonormal t (hL.sub ht) i j

/-! ### Intrinsic Jacobi tensors -/

/-- `A_{ij} = g(e_i, J_j)` along `γ`. -/
noncomputable def jacobiMatA (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (J j) t

/-- `P_{ij} = g(e_i, D_tJ_j)` along `γ`. -/
noncomputable def jacobiMatA' (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.covDA γ (J j)) t

/-- Full tidal matrix `K_{ij} = g(e_i, R(e_j,γ')γ')` along `γ`. -/
noncomputable def tidalA (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.riemA γ (e j) (vel γ) (vel γ)) t

section chart
variable {γ : ℝ → X} {e J : Fin d → ℝ → E} {I L : Set ℝ} {c : OpenPartialHomeomorph X E}
  (hc : c ∈ atlas E X)

theorem jacobiMatA_chart (hL : ChartPiece γ I c L) {s : ℝ} (hs : s ∈ L) :
    S.jacobiMatA γ e J s = (S.metric c hc).jacobiMat (fun r => c (γ r)) (fun i => rep c γ (e i))
      (fun j => rep c γ (J j)) s := by
  ext i j; exact S.gA_chart hc (hL.mem s hs)

theorem jacobiMatA'_chart (hγ : S.IsSpacetimeGeodesic γ I)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) (hL : ChartPiece γ I c L) {s : ℝ} (hs : s ∈ L) :
    S.jacobiMatA' γ e J s = (S.metric c hc).jacobiMat' (fun r => c (γ r))
      (fun i => rep c γ (e i)) (fun j => rep c γ (J j)) s := by
  ext i j
  simp only [jacobiMatA', LorentzMetric.jacobiMat']
  rw [S.gA_chart hc (hL.mem s hs), S.rep_covDA (hγ.curveDiffAt S (hL.sub hs))
    (hJ j s (hL.sub hs)).1 hc (hL.mem s hs)]

theorem tidalA_chart (hγ : S.IsSpacetimeGeodesic γ I) (hL : ChartPiece γ I c L) {s : ℝ}
    (hs : s ∈ L) :
    S.tidalA γ e s = (S.metric c hc).tidal (fun r => c (γ r)) (fun i => rep c γ (e i)) s := by
  ext i j
  simp only [tidalA, LorentzMetric.tidal]
  rw [S.gA_chart hc (hL.mem s hs), S.riemA_chart hc (hL.mem s hs),
    deriv_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs)]

end chart

/-- Matrix data from chart data at every parameter. -/
theorem matrix_data_of_local {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    (hloc : ∀ t ∈ I, ∀ ε > 0, ChartPiece γ I (chartAt E (γ t)) (Ioo (t - ε) (t + ε)) →
      HasMDerivAt ((S.metric _ (chart_mem_atlas E (γ t))).jacobiMat (fun r => chartAt E (γ t) (γ r))
          (fun i => rep (chartAt E (γ t)) γ (e i)) (fun j => rep (chartAt E (γ t)) γ (J j)))
        ((S.metric _ (chart_mem_atlas E (γ t))).jacobiMat' (fun r => chartAt E (γ t) (γ r))
          (fun i => rep (chartAt E (γ t)) γ (e i)) (fun j => rep (chartAt E (γ t)) γ (J j)) t) t ∧
      HasMDerivAt ((S.metric _ (chart_mem_atlas E (γ t))).jacobiMat' (fun r => chartAt E (γ t) (γ r))
          (fun i => rep (chartAt E (γ t)) γ (e i)) (fun j => rep (chartAt E (γ t)) γ (J j)))
        (-((S.metric _ (chart_mem_atlas E (γ t))).tidal (fun r => chartAt E (γ t) (γ r))
          (fun i => rep (chartAt E (γ t)) γ (e i)) t *
          (S.metric _ (chart_mem_atlas E (γ t))).jacobiMat (fun r => chartAt E (γ t) (γ r))
          (fun i => rep (chartAt E (γ t)) γ (e i)) (fun j => rep (chartAt E (γ t)) γ (J j)) t)) t)
    {t : ℝ} (ht : t ∈ I) :
    HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t ∧
      HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨hA, hP⟩ := hloc t ht ε hε hL
  have evA : S.jacobiMatA γ e J =ᶠ[𝓝 t] _ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => S.jacobiMatA_chart hc hL hs
  have evP : S.jacobiMatA' γ e J =ᶠ[𝓝 t] _ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs =>
      S.jacobiMatA'_chart hc hγ hJ hL hs
  refine ⟨(hA.congr_of_eventuallyEq evA).congr_deriv (S.jacobiMatA'_chart hc hγ hJ hL htL).symm,
    (hP.congr_of_eventuallyEq evP).congr_deriv ?_⟩
  rw [S.tidalA_chart hc hγ hL htL, S.jacobiMatA_chart hc hL htL]

/-- **Timelike Jacobi tensor along the whole space-time geodesic**: `A' = P`, `P' = −KA`,
`Kᵀ = K` on all of `I`. -/
theorem timelike_matrix_data_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0)
    (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) :
    (∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
    (∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
    (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) := by
  have hγ := hF.geod
  have hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 := fun j t ht =>
    (IsJacobiAlong.perp S hγ (hJ j) ht₀ (h0 j) (h1 j) ht).1
  have key := fun t (ht : t ∈ I) => S.matrix_data_of_local hγ hJ (e := e) (fun t ht ε hε hL => by
    have hc := chart_mem_atlas E (γ t)
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hFc := hF.chartFrame S hc hL
    have hJc := fun j => (S.isJacobiAlong_iff_chart hγ hL.isOpen hL.sub hc hL.mem).1
      fun s hs => hJ j s (hL.sub hs)
    have hpc : ∀ j, ∀ s ∈ Ioo (t - ε) (t + ε), (S.metric _ hc).g (chartAt E (γ t) (γ s))
        (deriv (fun r => chartAt E (γ t) (γ r)) s) (rep (chartAt E (γ t)) γ (J j) s) = 0 :=
      fun j s hs => by
        rw [deriv_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs),
          ← S.gA_chart hc (hL.mem s hs)]
        exact hperp j s (hL.sub hs)
    exact (S.metric _ hc).jacobi_matrix_timelike hFc hdim hJc hpc htL) ht
  refine ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2, fun t ht => ?_⟩
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  rw [S.tidalA_chart hc hγ hL htL]
  exact (S.metric _ hc).tidal_symm (hL.geodesic S hγ hc |>.mem_U t htL)

/-- **Null (screen) Jacobi tensor along the whole space-time geodesic.** -/
theorem null_matrix_data_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0)
    (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) :
    (∀ t ∈ I, HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
    (∀ t ∈ I, HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
    (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) := by
  have hγ := hF.geod
  have hperp : ∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 := fun j t ht =>
    (IsJacobiAlong.perp S hγ (hJ j) ht₀ (h0 j) (h1 j) ht).1
  have key := fun t (ht : t ∈ I) => S.matrix_data_of_local hγ hJ (e := e) (fun t ht ε hε hL => by
    have hc := chart_mem_atlas E (γ t)
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hFc := hF.chartFrame S hc hL
    have hJc := fun j => (S.isJacobiAlong_iff_chart hγ hL.isOpen hL.sub hc hL.mem).1
      fun s hs => hJ j s (hL.sub hs)
    have hpc : ∀ j, ∀ s ∈ Ioo (t - ε) (t + ε), (S.metric _ hc).g (chartAt E (γ t) (γ s))
        (deriv (fun r => chartAt E (γ t) (γ r)) s) (rep (chartAt E (γ t)) γ (J j) s) = 0 :=
      fun j s hs => by
        rw [deriv_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs),
          ← S.gA_chart hc (hL.mem s hs)]
        exact hperp j s (hL.sub hs)
    exact (S.metric _ hc).jacobi_matrix_null hFc hdim hJc hpc htL) ht
  refine ⟨fun t ht => (key t ht).1, fun t ht => (key t ht).2, fun t ht => ?_⟩
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  rw [S.tidalA_chart hc hγ hL htL]
  exact (S.metric _ hc).tidal_symm (hL.geodesic S hγ hc |>.mem_U t htL)

/-- `tr K = Ric(γ',γ')` (timelike, `d = dim − 1`). -/
theorem tidalA_trace_timelike {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) {t : ℝ}
    (ht : t ∈ I) : (S.tidalA γ e t).trace = S.ricA γ t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hF.geod ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  rw [S.tidalA_chart hc hF.geod hL htL, (S.metric _ hc).tidal_trace_timelike
    (hF.chartFrame S hc hL) hdim htL, S.ricA_chart hc (hL.mem t htL),
    deriv_chart (hF.geod.curveDiffAt S ht) hc (hL.mem t htL)]

/-- `tr K = Ric(k,k)` (null screen, `d = dim − 2`). -/
theorem tidalA_trace_null {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ}
    (ht : t ∈ I) : (S.tidalA γ e t).trace = S.ricA γ t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hF.geod ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  rw [S.tidalA_chart hc hF.geod hL htL, (S.metric _ hc).tidal_trace_null
    (hF.chartFrame S hc hL) hdim htL, S.ricA_chart hc (hL.mem t htL),
    deriv_chart (hF.geod.curveDiffAt S ht) hc (hL.mem t htL)]

theorem continuousAt_tidalA_trace {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {e : Fin d → ℝ → E} (he : ∀ i, S.IsParallelAlong γ (e i) I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (fun s => (S.tidalA γ e s).trace) t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hg := hL.geodesic S hγ hc
  have hev : (fun s => (S.tidalA γ e s).trace) =ᶠ[𝓝 t]
      fun s => ((S.metric _ hc).tidal (fun r => chartAt E (γ t) (γ r))
        (fun i => rep (chartAt E (γ t)) γ (e i)) s).trace :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs =>
      congrArg Matrix.trace (S.tidalA_chart hc hγ hL hs)
  refine ContinuousAt.congr ?_ hev.symm
  have hd : ∀ i, ContinuousAt (rep (chartAt E (γ t)) γ (e i)) t := fun i =>
    (he i t ht).1.continuousAt
  simp only [Matrix.trace, Matrix.diag, LorentzMetric.tidal]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hγc := (hg.hasDerivAt t htL).continuousAt
  have hTc := (hg.hasDerivAt_deriv t htL).continuousAt
  exact (((S.metric _ hc).contDiffAt_g (hg.mem_U t htL)).continuousAt.comp
    (f := fun r => chartAt E (γ t) (γ r)) hγc |>.clm_apply (hd i)).clm_apply
    ((S.metric _ hc).continuousAt_riem_along (hg.mem_U t htL) hγc (hd i) hTc hTc)

/-! ### Lifted focusing results on arbitrary closed segments -/

/-- **Two-branch Raychaudhuri along a whole space-time geodesic** (timelike branch). -/
theorem raychaudhuri_timelike_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : d ≠ 0)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0) {t : ℝ} (ht : t ∈ I)
    (hdet : (S.jacobiMatA γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / d) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) - S.ricA γ t) t := by
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hWt : wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
    rw [wronskian_const hF.geod.1 hF.geod.2.1 hA hP hK ht ht₀, hW]
  have := raychaudhuri (by exact_mod_cast hd) (hA t ht) (hP t ht) hdet (B_symm hWt hdet)
  rwa [S.tidalA_trace_timelike hF hdim ht] at this

/-- **Two-branch Raychaudhuri along a whole space-time geodesic** (null screen branch). -/
theorem raychaudhuri_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : d ≠ 0)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0) {t : ℝ} (ht : t ∈ I)
    (hdet : (S.jacobiMatA γ e J t).det ≠ 0) :
    HasDerivAt (fun s => theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
      (-(theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / d) -
        frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) - S.ricA γ t) t := by
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hWt : wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
    rw [wronskian_const hF.geod.1 hF.geod.2.1 hA hP hK ht ht₀, hW]
  have := raychaudhuri (by exact_mod_cast hd) (hA t ht) (hP t ht) hdet (B_symm hWt hdet)
  rwa [S.tidalA_trace_null hF hdim ht] at this

/-- **Budget focusing on an arbitrary closed segment** `[t₀,t₁] ⊆ I` of a timelike space-time
geodesic (the segment need not lie in one chart). -/
theorem focusing_timelike_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ t₁ κ : ℝ} {a : ℝ → ℝ} (hsub : Icc t₀ t₁ ⊆ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hdet : (S.jacobiMatA γ e J t₀).det ≠ 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0)
    (hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(d * κ))
    (ha : ContinuousOn a (Icc t₀ t₁)) (ha0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ S.ricA γ t) (hbudget : ∫ t in t₀..t₁, a t < κ)
    (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (S.jacobiMatA γ e J t).det = 0 := by
  by_cases hT : t₀ ≤ t₁
  swap
  · exfalso; push Not at hT
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ I := hsub ⟨le_rfl, hT⟩
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim hJ ht₀ h0 h1
  exact matrix_budget_focusing hF.geod.1 hF.geod.2.1 hd hsub hA hP hK
    (fun t ht => (S.continuousAt_tidalA_trace hF.geod hF.parallel (hsub ht)).continuousWithinAt)
    hdet hW hθ ha ha0
    (fun t ht => by rw [S.tidalA_trace_timelike hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen

/-- **Budget focusing on an arbitrary closed segment** of a null space-time geodesic (screen). -/
theorem focusing_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) (hd : 0 < d)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ t₁ κ : ℝ} {a : ℝ → ℝ} (hsub : Icc t₀ t₁ ⊆ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hdet : (S.jacobiMatA γ e J t₀).det ≠ 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0)
    (hθ : theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(d * κ))
    (ha : ContinuousOn a (Icc t₀ t₁)) (ha0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc t₀ t₁, -(d * a t) ≤ S.ricA γ t) (hbudget : ∫ t in t₀..t₁, a t < κ)
    (hlen : 1 ≤ (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀)) :
    ∃ t ∈ Ioc t₀ t₁, (S.jacobiMatA γ e J t).det = 0 := by
  by_cases hT : t₀ ≤ t₁
  swap
  · exfalso; push Not at hT
    have : (κ - ∫ t in t₀..t₁, a t) * (t₁ - t₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have ht₀ : t₀ ∈ I := hsub ⟨le_rfl, hT⟩
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ht₀ h0 h1
  exact matrix_budget_focusing hF.geod.1 hF.geod.2.1 hd hsub hA hP hK
    (fun t ht => (S.continuousAt_tidalA_trace hF.geod hF.parallel (hsub ht)).continuousWithinAt)
    hdet hW hθ ha ha0
    (fun t ht => by rw [S.tidalA_trace_null hF hdim (hsub ht)]; exact hRic t ht) hbudget hlen

/-- **Amplitude along the whole space-time geodesic** (only on the branch `det A > 0`
relative to `t₀`): `W' = Wθ/d` and `(Wθ/d)' = −(Ric(γ',γ') + ‖Σ‖²)W/d`. -/
theorem hasDerivAt_amplitude_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : d ≠ 0)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : ∀ j, S.gA γ (vel γ) (J j) t₀ = 0) (h1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0)
    (hdet : (S.jacobiMatA γ e J t₀).det ≠ 0)
    (hW : wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0) {t : ℝ} (ht : t ∈ I)
    (hpos : 0 < detRatio (S.jacobiMatA γ e J) t₀ t) :
    HasDerivAt (amplitude d (S.jacobiMatA γ e J) t₀)
        (amplitude d (S.jacobiMatA γ e J) t₀ t *
          theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) / d) t ∧
      HasDerivAt (fun s => amplitude d (S.jacobiMatA γ e J) t₀ s *
          theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s) / d)
        (-(S.ricA γ t + frobSq (shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t))) *
          amplitude d (S.jacobiMatA γ e J) t₀ t / d) t := by
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hdt : (S.jacobiMatA γ e J t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hpos
  have hWt : wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
    rw [wronskian_const hF.geod.1 hF.geod.2.1 hA hP hK ht ht₀, hW]
  refine ⟨hasDerivAt_amplitude (hA t ht) hdet hpos, ?_⟩
  have := hasDerivAt_amplitude_deriv hd (hA t ht) (hP t ht) hdet hpos (B_symm hWt hdt)
  rwa [S.tidalA_trace_timelike hF hdim ht] at this

/-! ### Conjugate points along a whole space-time geodesic -/

/-- **Conjugate points along a space-time geodesic** (intrinsic): a nontrivial Jacobi field along
`γ` on `I` vanishing at `a` and at `b > a`. -/
def IsConjugateAlong (γ : ℝ → X) (I : Set ℝ) (a b : ℝ) : Prop :=
  S.IsSpacetimeGeodesic γ I ∧ a ∈ I ∧ b ∈ I ∧ a < b ∧
    ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0

/-- The tangential field `(t − a) γ'` is a Jacobi field with `D_t = γ'`. -/
theorem IsSpacetimeGeodesic.jacobi_tangent {γ : ℝ → X} {I : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ I) (a : ℝ) :
    S.IsJacobiAlong γ (fun t => (t - a) • vel γ t) I ∧
      ∀ t ∈ I, S.covDA γ (fun t => (t - a) • vel γ t) t = vel γ t := by
  have loc : ∀ t ∈ I, S.JacobiAt γ (fun t => (t - a) • vel γ t) t ∧
      S.covDA γ (fun t => (t - a) • vel γ t) t = vel γ t := by
    intro t ht
    have hc := chart_mem_atlas E (γ t)
    obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hg := hL.geodesic S hγ hc
    have hrep : EqOn (fun s => (s - a) • deriv (fun r => chartAt E (γ t) (γ r)) s)
        (rep (chartAt E (γ t)) γ (fun t => (t - a) • vel γ t)) (Ioo (t - ε) (t + ε)) :=
      fun s hs => by
        simp only [rep, map_smul]
        rw [deriv_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs)]; rfl
    have hJc := ((S.metric _ hc).isJacobiField_tangent isOpen_Ioo hg.hasDerivAt_deriv a).congr
      isOpen_Ioo hrep
    have hJa := (S.isJacobiAlong_iff_chart hγ isOpen_Ioo hL.sub hc hL.mem).2 hJc
    refine ⟨hJa t htL, ?_⟩
    have h1 := S.rep_covDA (hγ.curveDiffAt S ht) (hJa t htL).1 hc (mem_chart_source E (γ t))
    rw [rep_chartAt, ← LorentzMetric.covD_congr Filter.EventuallyEq.rfl
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) hrep)] at h1
    rw [h1]
    have hd1 : HasDerivAt (fun s => (s - a) • deriv (fun r => chartAt E (γ t) (γ r)) s)
        ((1 : ℝ) • deriv (fun r => chartAt E (γ t) (γ r)) t + (t - a) •
          -(S.metric _ hc).Γ (chartAt E (γ t) (γ t)) (deriv (fun r => chartAt E (γ t) (γ r)) t)
            (deriv (fun r => chartAt E (γ t) (γ r)) t)) t := by
      have := ((hasDerivAt_id t).sub_const a).smul (hg.hasDerivAt_deriv t htL)
      refine this.congr_deriv ?_
      simp [add_comm]
    simp only [LorentzMetric.covD, hd1.deriv, one_smul, smul_neg, map_smul]
    rw [deriv_chart (hγ.curveDiffAt S ht) hc (mem_chart_source E (γ t)), rep_chartAt]
    abel
  exact ⟨fun t ht => (loc t ht).1, fun t ht => (loc t ht).2⟩

/-- Point-source data for an intrinsic frame. -/
theorem point_source_matricesA {γ : ℝ → X} {e J : Fin d → ℝ → E} {a : ℝ}
    (hon : ∀ i j, S.gA γ (e i) (e j) a = if i = j then 1 else 0) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) :
    S.jacobiMatA γ e J a = 0 ∧ S.jacobiMatA' γ e J a = 1 := by
  refine ⟨?_, ?_⟩
  · ext i j; simp [jacobiMatA, gA, hJa]
  · ext i j
    have := hon i j
    simp only [gA] at this
    simp [jacobiMatA', gA, hDJa, this, Matrix.one_apply]

/-- **Degenerate point-source tensor ⇒ conjugate point** along the whole space-time geodesic
(timelike branch). -/
theorem conjugate_of_det_zero_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hdet : (S.jacobiMatA γ e J b).det = 0) : S.IsConjugateAlong γ I a b := by
  have hγ := hF.geod
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  refine ⟨hγ, ha, hb, hab, fun τ => ∑ j, c j • J j τ, hJs, by simp [hJa], ?_, ?_⟩
  · rw [hDs a ha]
    simp only [hDJa]
    intro h0
    apply hc
    ext i
    have := congrArg ((S.met (γ a)).g (chartAt E (γ a) (γ a)) (e i a)) h0
    have hon := hF.orthonormal a ha i
    simp only [gA] at hon
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, hon, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact this
  · have hperp : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) b = 0 :=
      (IsJacobiAlong.perp S hγ hJs ha (by simp [gA, hJa]) (by
        rw [show S.gA γ (vel γ) (S.covDA γ fun τ => ∑ j, c j • J j τ) a =
          ∑ j, c j * S.gA γ (vel γ) (e j) a by simp [gA, hDs a ha, hDJa, map_sum]]
        simp [hF.perp a ha]) hb).1
    simp only [gA] at hperp
    show ∑ j, c j • J j b = 0
    have hon := hF.orthonormal b hb
    have hun := hF.unit b hb
    have hpe := hF.perp b hb
    simp only [gA] at hon hun hpe
    rw [(S.met (γ b)).timelike_expand (S.met_mem_U (γ b)) hun hpe hon hdim hperp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
    have h2 : (S.met (γ b)).g (chartAt E (γ b) (γ b)) (e i b) (∑ j, c j • J j b) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2, zero_smul]

/-- **Degenerate point-source screen tensor ⇒ conjugate point** along the whole null space-time
geodesic.  The tangential Jacobi field `(t−a)γ'` is subtracted, so the conjugate field is
genuinely nontrivial (not of the form `fγ'`). -/
theorem conjugate_of_det_zero_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hdet : (S.jacobiMatA γ e J b).det = 0) : S.IsConjugateAlong γ I a b := by
  have hγ := hF.geod
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  set J₀ : ℝ → E := fun τ => ∑ j, c j • J j τ
  -- `J₀(b)` lies in `span γ'(b)`
  have hperp : S.gA γ (vel γ) J₀ b = 0 :=
    (IsJacobiAlong.perp S hγ hJs ha (by simp [J₀, gA, hJa]) (by
      rw [show S.gA γ (vel γ) (S.covDA γ J₀) a = ∑ j, c j * S.gA γ (vel γ) (e j) a by
        simp [J₀, gA, hDs a ha, hDJa, map_sum]]
      simp [hF.perp_k a ha]) hb).1
  have hon := hF.orthonormal b hb
  have hnull := hF.null b hb
  have hll := hF.null_l b hb
  have hkl := hF.cross b hb
  have hke := hF.perp_k b hb
  have hle := hF.perp_l b hb
  simp only [gA] at hperp hon hnull hll hkl hke hle
  have hscreen : ∀ i, (S.met (γ b)).g (chartAt E (γ b) (γ b)) (e i b) (J₀ b) = 0 := fun i => by
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
    simp only [J₀, map_sum, map_smul, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set β := -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b) (J₀ b)
  have hJb : J₀ b = β • vel γ b := by
    rw [(S.met (γ b)).null_expand (S.met_mem_U (γ b)) hnull hll hkl hke hle hon hdim hperp,
      Finset.sum_eq_zero (fun i _ => by rw [hscreen i, zero_smul]), add_zero]
  -- subtract the tangential Jacobi field
  obtain ⟨hT, hDT⟩ := hγ.jacobi_tangent S a
  set μ := β / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  obtain ⟨hJt, hDt⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, -μ]
    (J := ![J₀, fun t => (t - a) • vel γ t]) (by
      intro j _; fin_cases j
      · exact hJs
      · exact hT)
  refine ⟨hγ, ha, hb, hab, _, hJt, by simp [J₀, hJa], ?_, ?_⟩
  · rw [hDt a ha]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      hDT a ha, hDs a ha, hDJa]
    intro h0
    apply hc
    ext i
    have := congrArg ((S.met (γ a)).g (chartAt E (γ a) (γ a)) (e i a)) h0
    have hon' := hF.orthonormal a ha i
    have hke' := hF.perp_k a ha i
    simp only [gA] at hon' hke'
    rw [(S.met (γ a)).symm (S.met_mem_U (γ a))] at hke'
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero, hon', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hke', add_zero] at this
    exact this
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [hJb, smul_smul, ← add_smul]
    have : β + -μ * (b - a) = 0 := by simp only [μ]; field_simp; ring
    rw [this, zero_smul]

/-- **Budget focusing from a point source along the whole space-time geodesic**, renormalised at
a later non-degenerate time `t₁ > a`; the segment `[t₁,t₂]` need not lie in one chart. -/
theorem conjugate_of_budget_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) (hd : 0 < d)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ} (ha : a ∈ I)
    (hat₁ : a < t₁) (hsub : Icc t₁ t₂ ⊆ I) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hθ1 : theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₁ t₂)) (hα_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t) (hbudget : ∫ t in t₁..t₂, α t < κ)
    (hlen : 1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁)) :
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b := by
  by_cases hT : t₁ ≤ t₂
  swap
  · exfalso; push Not at hT
    have : (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hγ := hF.geod
  have ht₁ : t₁ ∈ I := hsub ⟨le_rfl, hT⟩
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp a ha j
  have hperp := fun j {t : ℝ} (ht : t ∈ I) => IsJacobiAlong.perp S hγ (hJ j) ha (hp0 j) (hp1 j) ht
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  have hW1 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 := by
    rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht₁ ha, hAa, hPa]; simp [wronskian]
  obtain ⟨b, hb, hdet⟩ := S.focusing_timelike_along hF hdim hd hJ hsub
    (fun j => (hperp j ht₁).1) (fun j => (hperp j ht₁).2) h1 hW1 hθ1 hα_cont hα_nonneg
    hRic hbudget hlen
  exact ⟨b, hb, S.conjugate_of_det_zero_along hF hdim hJ ha (hsub (Ioc_subset_Icc_self hb))
    (hat₁.trans hb.1) hJa hDJa hdet⟩

/-- Null-branch version of `conjugate_of_budget_along` (screen tensor, `d = dim − 2`). -/
theorem conjugate_of_budget_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hd : 0 < d) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ}
    (ha : a ∈ I) (hat₁ : a < t₁) (hsub : Icc t₁ t₂ ⊆ I) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hθ1 : theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ))
    (hα_cont : ContinuousOn α (Icc t₁ t₂)) (hα_nonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ α t)
    (hRic : ∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t) (hbudget : ∫ t in t₁..t₂, α t < κ)
    (hlen : 1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁)) :
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b := by
  by_cases hT : t₁ ≤ t₂
  swap
  · exfalso; push Not at hT
    have : (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hγ := hF.geod
  have ht₁ : t₁ ∈ I := hsub ⟨le_rfl, hT⟩
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp_k a ha j
  have hperp := fun j {t : ℝ} (ht : t ∈ I) => IsJacobiAlong.perp S hγ (hJ j) ha (hp0 j) (hp1 j) ht
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  have hW1 : wronskian (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = 0 := by
    rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht₁ ha, hAa, hPa]; simp [wronskian]
  obtain ⟨b, hb, hdet⟩ := S.focusing_null_along hF hdim hd hJ hsub
    (fun j => (hperp j ht₁).1) (fun j => (hperp j ht₁).2) h1 hW1 hθ1 hα_cont hα_nonneg
    hRic hbudget hlen
  exact ⟨b, hb, S.conjugate_of_det_zero_null_along hF hdim hJ ha (hsub (Ioc_subset_Icc_self hb))
    (hat₁.trans hb.1) hJa hDJa hdet⟩

/-! ### Index form along a whole space-time geodesic -/

/-- Intrinsic index integrand `g(D_tX,D_tX) − g(R(X,γ')γ',X)`. -/
noncomputable def indexIntegrandA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ :=
  S.gA γ (S.covDA γ V) (S.covDA γ V) t - S.gA γ (S.riemA γ V (vel γ) (vel γ)) V t

/-- Intrinsic index form on `[a,b]` (single integral of the intrinsic integrand; no chart
decomposition, hence no junction terms). -/
noncomputable def indexA (γ : ℝ → X) (V : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, S.indexIntegrandA γ V t

/-- Frame components `g(e_i, V)` along `γ`. -/
noncomputable def compsA (γ : ℝ → X) (e : Fin d → ℝ → E) (V : ℝ → E) (t : ℝ) : Fin d → ℝ :=
  fun i => S.gA γ (e i) V t

theorem indexIntegrandA_chart {γ : ℝ → X} {I L : Set ℝ} {c : OpenPartialHomeomorph X E}
    (hc : c ∈ atlas E X) (hγ : S.IsSpacetimeGeodesic γ I) (hL : ChartPiece γ I c L)
    {V : ℝ → E} {s : ℝ} (hs : s ∈ L) (hV : DifferentiableAt ℝ (rep (chartAt E (γ s)) γ V) s) :
    S.indexIntegrandA γ V s =
      (S.metric c hc).indexIntegrandGeom (fun r => c (γ r)) (rep c γ V) s := by
  have hd := hγ.curveDiffAt S (hL.sub hs)
  simp only [indexIntegrandA, LorentzMetric.indexIntegrandGeom]
  rw [S.gA_chart hc (hL.mem s hs), S.gA_chart hc (hL.mem s hs), S.riemA_chart hc (hL.mem s hs),
    S.rep_covDA hd hV hc (hL.mem s hs), deriv_chart hd hc (hL.mem s hs)]

/-- **Negative index along the whole space-time geodesic ⇒ conjugate point** (timelike branch).
The test field is intrinsic: perpendicular to `γ'`, differentiable with continuous `D_tX` (read in
charts), vanishing at `a` and `b`; `[a,b]` need not lie in one chart. -/
theorem conjugate_of_indexA_neg {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a) {V : ℝ → E}
    (hV : ∀ t ∈ Icc a b, S.gA γ (vel γ) V t = 0)
    (hDV : ∀ t ∈ Icc a b, S.gA γ (vel γ) (S.covDA γ V) t = 0)
    (hVd : ∀ t ∈ Icc a b, DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hDVc : ∀ t ∈ Icc a b, ContinuousAt (rep (chartAt E (γ t)) γ (S.covDA γ V)) t)
    (hVa : V a = 0) (hVb : V b = 0) (hneg : S.indexA γ V a b < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t := by
  have hγ := hF.geod
  have ha : a ∈ I := hsub ⟨le_rfl, hab⟩
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp a ha j
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  -- local chart description at each `t ∈ [a,b]`
  have hloc : ∀ t ∈ Icc a b, ContinuousAt (S.tidalA γ e) t ∧
      HasVDerivAt (S.compsA γ e V) (S.compsA γ e (S.covDA γ V) t) t ∧
      ContinuousAt (S.compsA γ e (S.covDA γ V)) t ∧
      S.indexIntegrandA γ V t = indexIntegrand (S.tidalA γ e t) (S.compsA γ e V t)
        (S.compsA γ e (S.covDA γ V) t) := by
    intro t ht
    have htI := hsub ht
    have hc := chart_mem_atlas E (γ t)
    have htc := mem_chart_source E (γ t)
    obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ htI
    have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    have hg := hL.geodesic S hγ hc
    have hFc := hF.chartFrame S hc hL
    have hd := hγ.curveDiffAt S htI
    have hKev : S.tidalA γ e =ᶠ[𝓝 t] (S.metric _ hc).tidal (fun r => chartAt E (γ t) (γ r))
        (fun i => rep (chartAt E (γ t)) γ (e i)) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => S.tidalA_chart hc hγ hL hs
    have hCev : ∀ W : ℝ → E, S.compsA γ e W =ᶠ[𝓝 t] (S.metric _ hc).comps
        (fun r => chartAt E (γ t) (γ r)) (fun i => rep (chartAt E (γ t)) γ (e i))
        (rep (chartAt E (γ t)) γ W) := fun W =>
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => by
        funext i; exact S.gA_chart hc (hL.mem s hs)
    have hcov : (S.metric _ hc).covD (fun r => chartAt E (γ t) (γ r))
        (rep (chartAt E (γ t)) γ V) t = rep (chartAt E (γ t)) γ (S.covDA γ V) t :=
      (S.rep_covDA hd (hVd t ht) hc htc).symm
    have hcomp_t : S.compsA γ e (S.covDA γ V) t = (S.metric _ hc).comps
        (fun r => chartAt E (γ t) (γ r)) (fun i => rep (chartAt E (γ t)) γ (e i))
        ((S.metric _ hc).covD (fun r => chartAt E (γ t) (γ r)) (rep (chartAt E (γ t)) γ V)) t := by
      rw [(hCev _).self_of_nhds]
      funext i
      unfold LorentzMetric.comps
      rw [hcov]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ContinuousAt.congr ?_ hKev.symm
      exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
        (S.metric _ hc).continuousAt_tidal (hg.mem_U t htL) (hg.hasDerivAt t htL)
          (hg.hasDerivAt_deriv t htL).continuousAt
          (fun i => (hF.parallel i t htI).1.continuousAt) i j
    · have := (S.metric _ hc).hasVDerivAt_comps hFc htL (hVd t ht)
      rw [← hcomp_t] at this
      intro i
      exact (this i).congr_of_eventuallyEq (by
        filter_upwards [hCev V] with s hs; rw [hs])
    · refine ContinuousAt.congr ?_ (hCev _).symm
      refine continuousAt_pi.2 fun i => ?_
      have hgc : ContinuousAt (fun s => (S.metric _ hc).g (chartAt E (γ t) (γ s))) t :=
        ((S.metric _ hc).differentiableAt_g (hg.mem_U t htL)).continuousAt.comp
          (f := fun r => chartAt E (γ t) (γ r)) (hg.hasDerivAt t htL).continuousAt
      exact (hgc.clm_apply (hF.parallel i t htI).1.continuousAt).clm_apply (hDVc t ht)
    · have hpc : (S.metric _ hc).g (chartAt E (γ t) (γ t)) (deriv (fun r => chartAt E (γ t) (γ r)) t)
          (rep (chartAt E (γ t)) γ V t) = 0 := by
        rw [deriv_chart hd hc htc, ← S.gA_chart hc htc]; exact hV t ht
      have hpc' : (S.metric _ hc).g (chartAt E (γ t) (γ t)) (deriv (fun r => chartAt E (γ t) (γ r)) t)
          ((S.metric _ hc).covD (fun r => chartAt E (γ t) (γ r)) (rep (chartAt E (γ t)) γ V) t) = 0 := by
        rw [hcov, deriv_chart hd hc htc, ← S.gA_chart hc htc]; exact hDV t ht
      rw [S.indexIntegrandA_chart hc hγ hL htL (hVd t ht),
        (S.metric _ hc).index_integrand_frame hFc hdim htL hpc hpc', hKev.self_of_nhds,
        (hCev V).self_of_nhds, hcomp_t]
  have hidx : S.indexA γ V a b = indexForm (S.tidalA γ e) (S.compsA γ e V)
      (S.compsA γ e (S.covDA γ V)) a b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact (hloc t ht).2.2.2
  rw [hidx] at hneg
  obtain ⟨t, ht, hdet⟩ := det_zero_of_index_neg hγ.1 hγ.2.1 hab hsub hA hP hK
    (fun t ht => (hloc t ht).1) hAa hPa (fun t ht => (hloc t ht).2.1)
    (fun t ht => (hloc t ht).2.2.1) (by funext i; simp [compsA, gA, hVa])
    (by funext i; simp [compsA, gA, hVb]) hneg
  exact ⟨t, ht, S.conjugate_of_det_zero_along hF hdim hJ ha (hsub (Ioc_subset_Icc_self ht))
    ht.1 hJa hDJa hdet⟩

end LorentzSpacetime

end SingularityLab.Geometry
