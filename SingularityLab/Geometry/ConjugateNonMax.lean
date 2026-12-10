import SingularityLab.Geometry.NonMaximal

/-!
# SG-02 closeout 5c: smooth fields along a space-time geodesic, index-form algebra

* `SmoothAlong γ V I`: the preferred-chart representatives of `V` are `C³` at every parameter of
  `I`; it transfers to every chart (`SmoothAlong.chart`).
* Parallel fields and Jacobi fields along a space-time geodesic are `C^∞` in charts
  (`IsParallelAlong.smoothAlong`, `IsJacobiAlong.smoothAlong`), via `contDiffOn_linear`.
* `covDA_add`, `covDA_smul`: linearity / Leibniz rule of `D_t` along `γ`.
* `indexIntegrandA_add_smul`: `q(V + εW) = q(V) + 2ε B(V,W) + ε² q(W)` with the index bilinear
  integrand `B(V,W) = g(D_tV,D_tW) − g(R(V,γ')γ',W)`;
* `hasDerivAt_jacobi_pair`: for a Jacobi field `J`, `(g(D_tJ, W))' = B(J,W)` (integration by parts).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- The first-order Jacobi system holds along a chart Jacobi field. -/
theorem IsJacobiField.hasDerivAt_sys {γ J : ℝ → E} {K : Set ℝ} (hJ : M.IsJacobiField γ J K)
    {t : ℝ} (ht : t ∈ K) :
    HasDerivAt (fun s => (J s, M.covD γ J s)) (M.jacobiSys γ t (J t, M.covD γ J t)) t := by
  obtain ⟨d1, d2, heq⟩ := hJ t ht
  have e1 : deriv J t = M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t) := by simp [covD]
  have e2 : deriv (M.covD γ J) t =
      -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (M.covD γ J t) := by
    have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
        M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
    rw [eq_neg_of_add_eq_zero_left heq] at this
    linear_combination (norm := module) -this
  have := d1.hasDerivAt.prodMk d2.hasDerivAt
  rw [e1, e2] at this
  exact this

/-- Smoothness of the Jacobi system along a chart geodesic. -/
theorem contDiffOn_jacobiSys {γ : ℝ → E} {I : Set ℝ} (hγ : M.IsGeodesic γ I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (M.jacobiSys γ) I := by
  have hγs := hγ.contDiffOn
  have hT : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I :=
    hγs.deriv_of_isOpen hγ.isOpen (by simp)
  have hΓ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => M.Γ (γ t)) I := fun t ht =>
    ((M.contDiffAt_Γ (hγ.mem_U t ht)).comp t
      (hγs.contDiffAt (hγ.isOpen.mem_nhds ht))).contDiffWithinAt
  have hDΓ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => fderiv ℝ M.Γ (γ t)) I := fun t ht =>
    (((M.contDiffAt_Γ (hγ.mem_U t ht)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp t
      (hγs.contDiffAt (hγ.isOpen.mem_nhds ht))).contDiffWithinAt
  rw [contDiffOn_clm_apply]
  intro q
  simp only [jacobiSys_apply, riem]
  refine ContDiffOn.prodMk ?_ ?_
  · exact contDiffOn_const.sub ((hΓ.clm_apply hT).clm_apply contDiffOn_const)
  · refine ((((hDΓ.clm_apply contDiffOn_const).clm_apply hT).clm_apply hT).sub
      (((hDΓ.clm_apply hT).clm_apply contDiffOn_const).clm_apply hT) |>.add
      ((hΓ.clm_apply contDiffOn_const).clm_apply ((hΓ.clm_apply hT).clm_apply hT)) |>.sub
      ((hΓ.clm_apply hT).clm_apply ((hΓ.clm_apply contDiffOn_const).clm_apply hT))).neg.sub ?_
    exact (hΓ.clm_apply hT).clm_apply contDiffOn_const

/-- **Chart Jacobi fields along a geodesic are `C^∞`.** -/
theorem IsJacobiField.contDiffOn {γ J : ℝ → E} {I : Set ℝ} (hγ : M.IsGeodesic γ I)
    (hJ : M.IsJacobiField γ J I) : ContDiffOn ℝ (⊤ : ℕ∞) J I := by
  have h := contDiffOn_linear hγ.isOpen (contDiffOn_jacobiSys hγ) (x := fun s => (J s, M.covD γ J s))
    fun t ht => hJ.hasDerivAt_sys ht
  exact contDiffOn_fst.comp h fun _ _ => mem_univ _

/-- **Chart parallel fields along a geodesic are `C^∞`.** -/
theorem contDiffOn_parallel {γ V : ℝ → E} {I : Set ℝ} (hγ : M.IsGeodesic γ I)
    (hV : ∀ t ∈ I, HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) V I := by
  have hγs := hγ.contDiffOn
  have hT : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I := hγs.deriv_of_isOpen hγ.isOpen (by simp)
  have hΓ : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => M.Γ (γ t)) I := fun t ht =>
    ((M.contDiffAt_Γ (hγ.mem_U t ht)).comp t
      (hγs.contDiffAt (hγ.isOpen.mem_nhds ht))).contDiffWithinAt
  exact contDiffOn_linear hγ.isOpen (A := fun t => -M.Γ (γ t) (deriv γ t))
    (hΓ.clm_apply hT).neg fun t ht => hV t ht

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- `V` is smooth (`C³` in charts) along `γ` on `I`. -/
def SmoothAlong (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 3 (rep (chartAt E (γ t)) γ V) t

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- Smoothness of the transition derivative along a geodesic. -/
theorem contDiffAt_trD {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (hte : γ t ∈ e.source) (hte' : γ t ∈ e'.source) :
    ContDiffAt ℝ 3 (fun s => fderiv ℝ (transition e e') (e (γ s))) t := by
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) hte
  have hg := hγ.chart_Ioo S he hε hsub hse
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hγe : ContDiffAt ℝ 3 (fun s => e (γ s)) t :=
    (hg.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htL)).of_le (WithTop.coe_le_coe.2 le_top)
  have hτ : ContDiffAt ℝ 3 (fderiv ℝ (transition e e')) (e (γ t)) :=
    ((transition_contDiffAt he he' (mem_transition_source hte hte')).fderiv_right (m := 3)
      (WithTop.coe_le_coe.2 le_top))
  exact hτ.comp t hγe

/-- `SmoothAlong` transfers to every atlas chart. -/
theorem smoothAlong_chart {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {V : ℝ → E}
    (hV : SmoothAlong γ V I) {t : ℝ} (ht : t ∈ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ t ∈ e.source) : ContDiffAt ℝ 3 (rep e γ V) t := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  have h := (S.contDiffAt_trD hγ ht hc he htc hte).clm_apply (hV t ht)
  exact h.congr_of_eventuallyEq (rep_eventuallyEq (hγ.continuousAt S ht) hc he htc hte)

/-- **Parallel fields are smooth along the geodesic.** -/
theorem IsParallelAlong.smoothAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : S.IsParallelAlong γ V I) : SmoothAlong γ V I := by
  intro t ht
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have hg := hL.geodesic S hγ hc
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have h := LorentzMetric.contDiffOn_parallel hg fun s hs => by
    have := (S.parallelAt_iff_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs)).1
      (hV s (hL.sub hs))
    exact this
  exact (h.contDiffAt (isOpen_Ioo.mem_nhds htL)).of_le (WithTop.coe_le_coe.2 le_top)

/-- **Jacobi fields are smooth along the geodesic.** -/
theorem IsJacobiAlong.smoothAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) : SmoothAlong γ J I := by
  intro t ht
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have hg := hL.geodesic S hγ hc
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hJc := (S.isJacobiAlong_iff_chart hγ hL.isOpen hL.sub hc hL.mem).1 fun s hs => hJ s (hL.sub hs)
  exact ((LorentzMetric.IsJacobiField.contDiffOn hg hJc).contDiffAt
    (isOpen_Ioo.mem_nhds htL)).of_le (WithTop.coe_le_coe.2 le_top)

theorem smoothAlong_add {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E} (hV : SmoothAlong γ V I)
    (hW : SmoothAlong γ W I) : SmoothAlong γ (fun s => V s + W s) I := fun t ht => by
  have : rep (chartAt E (γ t)) γ (fun s => V s + W s) =
      fun s => rep (chartAt E (γ t)) γ V s + rep (chartAt E (γ t)) γ W s :=
    funext fun s => by simp [rep]
  rw [this]; exact (hV t ht).add (hW t ht)

theorem smoothAlong_smul {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {φ : ℝ → ℝ}
    (hV : SmoothAlong γ V I) (hφ : ContDiff ℝ 3 φ) :
    SmoothAlong γ (fun s => φ s • V s) I := fun t ht => by
  have : rep (chartAt E (γ t)) γ (fun s => φ s • V s) =
      fun s => φ s • rep (chartAt E (γ t)) γ V s := funext fun s => by simp [rep]
  rw [this]; exact hφ.contDiffAt.smul (hV t ht)

theorem smoothAlong_zero {γ : ℝ → X} {I : Set ℝ} : SmoothAlong γ (fun _ => (0 : E)) I :=
  fun t _ => by
    have : rep (chartAt E (γ t)) γ (fun _ => (0 : E)) = fun _ => 0 := funext fun r => by simp [rep]
    rw [this]; exact contDiffAt_const

/-! ### Algebra of `D_t` and of the index integrand -/

theorem covDA_add {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (hV : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hW : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ W) t) :
    S.covDA γ (fun s => V s + W s) t = S.covDA γ V t + S.covDA γ W t := by
  have h : rep (chartAt E (γ t)) γ (fun s => V s + W s) =
      fun s => rep (chartAt E (γ t)) γ V s + rep (chartAt E (γ t)) γ W s :=
    funext fun s => by simp [rep]
  simp only [covDA, LorentzMetric.covD]
  rw [h, deriv_fun_add hV hW]
  simp only [rep_chartAt, map_add]
  abel

theorem covDA_smul {γ : ℝ → X} {V : ℝ → E} {φ : ℝ → ℝ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t)
    (hV : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t) :
    S.covDA γ (fun s => φ s • V s) t = deriv φ t • V t + φ t • S.covDA γ V t := by
  have h : rep (chartAt E (γ t)) γ (fun s => φ s • V s) =
      fun s => φ s • rep (chartAt E (γ t)) γ V s := funext fun s => by simp [rep]
  simp only [covDA, LorentzMetric.covD]
  rw [h, deriv_fun_smul hφ hV]
  simp only [rep_chartAt, map_smul, smul_add]
  abel

theorem covDA_zero {γ : ℝ → X} {t : ℝ} : S.covDA γ (fun _ => (0 : E)) t = 0 := by
  have : rep (chartAt E (γ t)) γ (fun _ => (0 : E)) = fun _ => 0 := funext fun r => by simp [rep]
  simp only [covDA, this, LorentzMetric.covD, deriv_const', map_zero, add_zero]

/-- Index bilinear integrand `B(V,W) = g(D_tV,D_tW) − g(R(V,γ')γ',W)`. -/
noncomputable def indexBilinA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) : ℝ :=
  S.gA γ (S.covDA γ V) (S.covDA γ W) t - S.gA γ (S.riemA γ V (vel γ) (vel γ)) W t

theorem gA_riemA_symm {γ : ℝ → X} (V W : ℝ → E) (t : ℝ) :
    S.gA γ (S.riemA γ V (vel (E := E) γ) (vel γ)) W t =
      S.gA γ (S.riemA γ W (vel (E := E) γ) (vel γ)) V t := by
  have hU := S.met_mem_U (γ t)
  simp only [gA, riemA]
  set M := S.met (γ t)
  set x := chartAt E (γ t) (γ t)
  set T := vel (E := E) γ t
  have h1 := M.Rm_pair hU (V t) T T (W t)
  have h2 := M.Rm_antisymm₁₂ (x := x) T (W t) (V t) T
  have h3 := M.Rm_antisymm₃₄ hU (W t) T (V t) T
  simp only [LorentzMetric.Rm] at h1 h2 h3
  linarith

/-- **Quadratic expansion of the index integrand.** -/
theorem indexIntegrandA_add_smul {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (ε : ℝ)
    (hV : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hW : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ W) t) :
    S.indexIntegrandA γ (fun s => V s + ε • W s) t =
      S.indexIntegrandA γ V t + 2 * ε * S.indexBilinA γ V W t + ε ^ 2 * S.indexIntegrandA γ W t := by
  have hW' : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ fun s => ε • W s) t := by
    have h : rep (chartAt E (γ t)) γ (fun s => ε • W s) = fun s => ε • rep (chartAt E (γ t)) γ W s :=
      funext fun s => by simp [rep]
    rw [h]; exact hW.const_smul ε
  have hD : S.covDA γ (fun s => V s + ε • W s) t = S.covDA γ V t + ε • S.covDA γ W t := by
    rw [S.covDA_add hV hW']
    have := S.covDA_smul (φ := fun _ => ε) (differentiableAt_const ε) hW
    simp only [deriv_const', zero_smul, zero_add] at this
    rw [this]
  have hR : S.riemA γ (fun s => V s + ε • W s) (vel γ) (vel γ) t =
      S.riemA γ V (vel γ) (vel γ) t + ε • S.riemA γ W (vel γ) (vel γ) t := by
    simp only [riemA]
    rw [← LorentzMetric.riemL_apply, map_add, map_smul, LorentzMetric.riemL_apply,
      LorentzMetric.riemL_apply]
  have hsymmR := S.gA_riemA_symm (γ := γ) V W t
  have hU := S.met_mem_U (γ t)
  have hsym := (S.met (γ t)).symm hU (S.covDA γ V t) (S.covDA γ W t)
  simp only [indexIntegrandA, indexBilinA, gA] at *
  rw [hD, hR]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsym]
  linear_combination (norm := ring_nf) ε * hsymmR

theorem indexIntegrandA_smul {γ : ℝ → X} {W : ℝ → E} {t : ℝ} (c : ℝ)
    (hW : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ W) t) :
    S.indexIntegrandA γ (fun s => c • W s) t = c ^ 2 * S.indexIntegrandA γ W t := by
  have hD : S.covDA γ (fun s => c • W s) t = c • S.covDA γ W t := by
    have := S.covDA_smul (φ := fun _ => c) (differentiableAt_const c) hW
    simpa using this
  have hR : S.riemA γ (fun s => c • W s) (vel γ) (vel γ) t = c • S.riemA γ W (vel γ) (vel γ) t := by
    simp only [riemA]
    rw [← LorentzMetric.riemL_apply, map_smul, LorentzMetric.riemL_apply]
  simp only [indexIntegrandA, gA] at *
  rw [hD, hR]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **Integration by parts along a Jacobi field**: `(g(D_tJ, W))' = B(J,W)`. -/
theorem hasDerivAt_jacobi_pair {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J W : ℝ → E} (hJ : S.IsJacobiAlong γ J I) {t : ℝ} (ht : t ∈ I)
    (hW : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ W) t) :
    HasDerivAt (S.gA γ (S.covDA γ J) W) (S.indexBilinA γ J W t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) (hJ t ht).2.1 hW
  have hjac := eq_neg_of_add_eq_zero_left (hJ t ht).2.2
  have : S.gA γ (S.covDA γ (S.covDA γ J)) W t = -S.gA γ (S.riemA γ J (vel γ) (vel γ)) W t := by
    simp only [gA, hjac, map_neg, neg_apply]
  rw [this] at h
  convert h using 1
  simp only [indexBilinA]
  have hU := S.met_mem_U (γ t)
  simp only [gA]
  rw [(S.met (γ t)).symm hU]
  ring

/-! ### Continuity of intrinsic quantities along `γ` -/

theorem continuousAt_gA_of_rep {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {V W : ℝ → E} (hV : ContinuousAt (rep (chartAt E (γ t)) γ V) t)
    (hW : ContinuousAt (rep (chartAt E (γ t)) γ W) t) : ContinuousAt (S.gA γ V W) t := by
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  have hev := S.gA_eventuallyEq (V := V) (W := W) (hγ.continuousAt S ht) hc htc
  refine ContinuousAt.congr ?_ hev.symm
  have hγc : ContinuousAt (fun s => chartAt E (γ t) (γ s)) t :=
    (differentiableAt_chart (hγ.curveDiffAt S ht) hc htc).continuousAt
  have hg : ContinuousAt (fun s => (S.metric _ hc).g (chartAt E (γ t) (γ s))) t :=
    ContinuousAt.comp (g := (S.metric _ hc).g) (f := fun s => chartAt E (γ t) (γ s)) (x := t)
      ((S.metric _ hc).contDiffAt_g (by rw [S.domain]; exact (chartAt E (γ t)).map_source htc)).continuousAt
      hγc
  exact (hg.clm_apply hV).clm_apply hW

/-- `D_t V` of a smooth field is continuous in charts. -/
theorem continuousAt_rep_covDA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : SmoothAlong γ V I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (rep (chartAt E (γ t)) γ (S.covDA γ V)) t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hg := hL.geodesic S hγ hc
  have hd : ∀ s ∈ Ioo (t - ε) (t + ε), DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) s :=
    fun s hs => (S.smoothAlong_chart hγ hV (hL.sub hs) hc (hL.mem s hs)).differentiableAt
      (by norm_num)
  have hev := S.rep_covDA_eventuallyEq hγ isOpen_Ioo hL.sub hc hL.mem hd htL
  refine ContinuousAt.congr ?_ hev.symm
  have hVc := S.smoothAlong_chart hγ hV ht hc (mem_chart_source E (γ t))
  have hdV : ContinuousAt (deriv (rep (chartAt E (γ t)) γ V)) t := by
    have h2 := (hVc.fderiv_right (m := 2) (by norm_num)).continuousAt
    have : deriv (rep (chartAt E (γ t)) γ V) = fun s => fderiv ℝ (rep (chartAt E (γ t)) γ V) s 1 :=
      funext fun s => (fderiv_apply_one_eq_deriv).symm
    rw [this]; exact h2.clm_apply continuousAt_const
  have hγc := (hg.hasDerivAt t htL).continuousAt
  have hTc := (hg.hasDerivAt_deriv t htL).continuousAt
  have hΓ : ContinuousAt (fun s => (S.metric _ hc).Γ (chartAt E (γ t) (γ s))) t :=
    ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun s => chartAt E (γ t) (γ s)) (x := t)
      ((S.metric _ hc).differentiableAt_Γ (hg.mem_U t htL)).continuousAt hγc
  exact hdV.add ((hΓ.clm_apply hTc).clm_apply hVc.continuousAt)

/-- The curvature term of a smooth field is continuous in charts. -/
theorem continuousAt_rep_riemA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : SmoothAlong γ V I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (rep (chartAt E (γ t)) γ (S.riemA γ V (vel γ) (vel γ))) t := by
  have hc := chart_mem_atlas E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ ht
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hg := hL.geodesic S hγ hc
  have hev : rep (chartAt E (γ t)) γ (S.riemA γ V (vel γ) (vel γ)) =ᶠ[𝓝 t] fun s =>
      (S.metric _ hc).riem (chartAt E (γ t) (γ s)) (rep (chartAt E (γ t)) γ V s)
        (deriv (fun r => chartAt E (γ t) (γ r)) s) (deriv (fun r => chartAt E (γ t) (γ r)) s) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => by
      simp only [mem_ofPred_eq]
      rw [S.riemA_chart hc (hL.mem s hs), deriv_chart (hγ.curveDiffAt S (hL.sub hs)) hc (hL.mem s hs)]
  refine ContinuousAt.congr ?_ hev.symm
  have hVc := (S.smoothAlong_chart hγ hV ht hc (mem_chart_source E (γ t))).continuousAt
  have hTc := (hg.hasDerivAt_deriv t htL).continuousAt
  exact (S.metric _ hc).continuousAt_riem_along (hg.mem_U t htL) (hg.hasDerivAt t htL).continuousAt
    hVc hTc hTc

theorem continuousAt_indexIntegrandA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V : ℝ → E} (hV : SmoothAlong γ V I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (S.indexIntegrandA γ V) t := by
  have hVc := (S.smoothAlong_chart hγ hV ht (chart_mem_atlas E (γ t))
    (mem_chart_source E (γ t))).continuousAt
  exact (S.continuousAt_gA_of_rep hγ ht (S.continuousAt_rep_covDA hγ hV ht)
    (S.continuousAt_rep_covDA hγ hV ht)).sub
    (S.continuousAt_gA_of_rep hγ ht (S.continuousAt_rep_riemA hγ hV ht) hVc)

theorem continuousAt_indexBilinA {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {V W : ℝ → E} (hV : SmoothAlong γ V I) (hW : SmoothAlong γ W I) {t : ℝ} (ht : t ∈ I) :
    ContinuousAt (S.indexBilinA γ V W) t := by
  have hWc := (S.smoothAlong_chart hγ hW ht (chart_mem_atlas E (γ t))
    (mem_chart_source E (γ t))).continuousAt
  exact (S.continuousAt_gA_of_rep hγ ht (S.continuousAt_rep_covDA hγ hV ht)
    (S.continuousAt_rep_covDA hγ hW ht)).sub
    (S.continuousAt_gA_of_rep hγ ht (S.continuousAt_rep_riemA hγ hV ht) hWc)

/-! ### Interior conjugate points destroy maximality (timelike branch) -/

theorem IsJacobiAlong.zero {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) :
    S.IsJacobiAlong γ (fun _ => (0 : E)) I := by
  have h := (IsJacobiAlong.sum S hγ (∅ : Finset Unit) (fun _ => (0 : ℝ))
    (J := fun _ => fun _ => (0 : E)) (by simp)).1
  simpa using h

/-- Along a Jacobi field, `g(γ', J)` is affine with slope the constant `g(γ', D_tJ)`. -/
theorem IsJacobiAlong.affine {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = S.gA γ (vel γ) (S.covDA γ J) t₀ ∧
      S.gA γ (vel γ) J t = S.gA γ (vel γ) J t₀ + S.gA γ (vel γ) (S.covDA γ J) t₀ * (t - t₀) := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) (S.covDA γ J)) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).2.1
    have hR : S.gA γ (vel γ) (S.covDA γ (S.covDA γ J)) u = 0 := by
      have heq := eq_neg_of_add_eq_zero_left (hJ u hu).2.2
      simp only [gA, heq, map_neg, riemA, (S.met (γ u)).g_riem_tangent (S.met_mem_U (γ u)), neg_zero]
    rwa [show S.gA γ (S.covDA γ (vel γ)) (S.covDA γ J) u = 0 by simp [gA, (hv u hu).2], hR,
      add_zero] at this
  have hconst : ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = S.gA γ (vel γ) (S.covDA γ J) t₀ :=
    fun t ht => hγ.1.is_const_of_deriv_eq_zero hγ.2.1
      (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hdh u hu).deriv)
      ht ht₀
  refine fun t ht => ⟨hconst t ht, ?_⟩
  set C := S.gA γ (vel γ) (S.covDA γ J) t₀
  have hdf : ∀ u ∈ I, HasDerivAt (fun u => S.gA γ (vel γ) J u - C * u) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1
    rw [show S.gA γ (S.covDA γ (vel γ)) J u = 0 by simp [gA, (hv u hu).2], zero_add,
      hconst u hu] at this
    exact (this.sub ((hasDerivAt_id u).const_mul C)).congr_deriv (by ring)
  have := hγ.1.is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdf u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hdf u hu).deriv)
    ht ht₀
  linarith

/-- **Interior conjugate pair ⇒ non-maximality (timelike branch).**  Let `γ` be a unit
future-directed timelike space-time geodesic, `[a,b] ⊆ I` (any closed segment, no chart
condition), and let `γ(t₀)`, `γ(t₁)` be conjugate along `γ` with `a ≤ t₀ < t₁ < b` (the second
point strictly inside).  Then there is a piecewise smooth future-directed timelike curve from
`γ(a)` to `γ(b)` (three pieces `[a,t₀]`, `[t₀,t₁]`, `[t₁,b]`) with strictly larger proper time. -/
theorem not_maximal_of_conjugate_c1 {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀) (ht₁b : t₁ < b)
    (hconj : S.IsConjugateAlong γ I t₀ t₁)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ (τ : ℕ → ℝ) (σ : ℕ → ℝ → X), τ 0 = a ∧ τ 3 = b ∧ (∀ k < 3, τ k ≤ τ (k + 1)) ∧
      (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
      (∀ k < 3, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        ContinuousAt (σ k) t ∧ ContDiffAt ℝ 1 (fun t' => chartAt E (σ k t) (σ k t')) t) ∧
      σ 0 (τ 0) = γ a ∧ σ 2 (τ 3) = γ b ∧
      (∀ k, k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) ∧
      S.properTime γ a b < ∑ k ∈ Finset.range 3, S.properTime (σ k) (τ k) (τ (k + 1)) := by
  classical
  obtain ⟨-, ht₀I, ht₁I, ht₀₁, J, hJ, hJ0, hDJ0, hJ1⟩ := hconj
  -- `J ⊥ γ'` and `D_tJ ⊥ γ'` everywhere
  have haff := IsJacobiAlong.affine S hγ hJ ht₀I
  have hC : S.gA γ (vel γ) (S.covDA γ J) t₀ = 0 := by
    have h := (haff t₁ ht₁I).2
    simp only [gA, hJ0, hJ1, map_zero] at h
    have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht₀₁.ne'
    have : S.gA γ (vel γ) (S.covDA γ J) t₀ * (t₁ - t₀) = 0 := by simpa [gA] using h.symm
    exact (mul_eq_zero.1 this).resolve_right hne
  have hperpJ : ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = 0 := fun t ht => (haff t ht).1.trans hC
  -- `D_tJ(t₁) ≠ 0`
  have hDJ1 : S.covDA γ J t₁ ≠ 0 := by
    intro h
    have hz := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJ (IsJacobiAlong.zero S hγ) ht₁I hJ1
      (by rw [h, S.covDA_zero])
    have hev : J =ᶠ[𝓝 t₀] fun _ => (0 : E) := Filter.mem_of_superset (hγ.1.mem_nhds ht₀I) hz
    exact hDJ0 ((S.covDA_congr hev).trans S.covDA_zero)
  -- `α = g(D_tJ(t₁), D_tJ(t₁)) > 0`
  set α := S.gA γ (S.covDA γ J) (S.covDA γ J) t₁
  have hαpos : 0 < α := by
    have hU := S.met_mem_U (γ t₁)
    have hL := (S.met (γ t₁)).lorentz _ hU
    have hT : (S.met (γ t₁)).g (chartAt E (γ t₁) (γ t₁)) (vel γ t₁) (vel γ t₁) < 0 := by
      have := hunit t₁ ⟨by linarith, ht₁b.le⟩; simp only [gA] at this; rw [this]; norm_num
    have hp := hperpJ t₁ ht₁I
    simp only [gA] at hp
    exact hL.pos_of_perp_timelike hT hp hDJ1
  -- the parallel field `P` with `P(t₁) = −D_tJ(t₁)`
  obtain ⟨P, hP, hP1⟩ := S.exists_parallelAlong hγ ht₁I (-S.covDA γ J t₁)
  have hPperp : ∀ t ∈ I, S.gA γ (vel γ) P t = 0 := fun t ht => by
    rw [IsParallelAlong.gA_const S hγ (hγ.parallel_vel S) hP ht ht₁I]
    have h := hperpJ t₁ ht₁I
    simp only [gA] at h ⊢
    rw [hP1, map_neg, h, neg_zero]
  -- the cut-off `φ` and the corrector `W = φ P`
  set φ : ℝ → ℝ := fun t => (t - t₀) * (b - t) / ((t₁ - t₀) * (b - t₁))
  have hφs : ContDiff ℝ 3 φ := by fun_prop
  have hden : (t₁ - t₀) * (b - t₁) ≠ 0 := mul_ne_zero (sub_ne_zero.2 ht₀₁.ne') (sub_ne_zero.2 ht₁b.ne')
  have hφ0 : φ t₀ = 0 := by simp [φ]
  have hφ1 : φ t₁ = 1 := by simp only [φ]; exact div_self hden
  have hφb : φ b = 0 := by simp [φ]
  set W : ℝ → E := fun s => φ s • P s
  have hJs := IsJacobiAlong.smoothAlong S hγ hJ
  have hPs := IsParallelAlong.smoothAlong S hγ hP
  have hWs : SmoothAlong γ W I := smoothAlong_smul hPs hφs
  have hdiff : ∀ {V : ℝ → E}, SmoothAlong γ V I → ∀ t ∈ I,
      DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t := fun hV t ht =>
    (hV t ht).differentiableAt (by norm_num)
  have hcovW : ∀ t ∈ I, S.covDA γ W t = deriv φ t • P t := fun t ht => by
    rw [S.covDA_smul (hφs.differentiable (by norm_num) t) (hdiff hPs t ht), (hP t ht).2, smul_zero,
      add_zero]
  -- index computations
  have hItg : ∀ {V : ℝ → E}, SmoothAlong γ V I → ∀ {α' β' : ℝ}, Icc α' β' ⊆ I → α' ≤ β' →
      IntervalIntegrable (S.indexIntegrandA γ V) volume α' β' := fun hV α' β' hs hle =>
    ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexIntegrandA hγ hV
      (hs (by rwa [uIcc_of_le hle] at ht))).continuousWithinAt
  have hBtg : ∀ {α' β' : ℝ}, Icc α' β' ⊆ I → α' ≤ β' →
      IntervalIntegrable (S.indexBilinA γ J W) volume α' β' := fun hs hle =>
    ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexBilinA hγ hJs hWs
      (hs (by rwa [uIcc_of_le hle] at ht))).continuousWithinAt
  have hsub01 : Icc t₀ t₁ ⊆ I := (Icc_subset_Icc hat₀ ht₁b.le).trans hsub
  have hsub1b : Icc t₁ b ⊆ I := (Icc_subset_Icc (hat₀.trans ht₀₁.le) le_rfl).trans hsub
  have hIBP : ∀ {V : ℝ → E}, SmoothAlong γ V I →
      ∫ t in t₀..t₁, S.indexBilinA γ J V t =
        S.gA γ (S.covDA γ J) V t₁ - S.gA γ (S.covDA γ J) V t₀ := fun hV => by
    refine integral_eq_sub_of_hasDerivAt (fun t ht => S.hasDerivAt_jacobi_pair hγ hJ
      (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)) (hdiff hV t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht))))
      ?_
    exact ContinuousOn.intervalIntegrable fun t ht => (S.continuousAt_indexBilinA hγ hJs hV
      (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht))).continuousWithinAt
  have hIJ : S.indexA γ J t₀ t₁ = 0 := by
    have := hIBP hJs
    simp only [indexA, show S.indexIntegrandA γ J = S.indexBilinA γ J J from rfl, this, gA, hJ0, hJ1,
      map_zero, sub_zero]
  have hIJW : ∫ t in t₀..t₁, S.indexBilinA γ J W t = -α := by
    rw [hIBP hWs]
    simp only [gA, W, hφ0, hφ1, zero_smul, one_smul, map_zero, sub_zero, hP1, map_neg]
    rfl
  set β := S.indexA γ W t₀ t₁ + S.indexA γ W t₁ b
  set ε : ℝ := α / (|β| + 1)
  have hεpos : 0 < ε := div_pos hαpos (by positivity)
  -- the three pieces
  set τ : ℕ → ℝ := fun k => if k = 0 then a else if k = 1 then t₀ else if k = 2 then t₁ else b
  set V : ℕ → ℝ → E := fun k => if k = 0 then (fun _ => 0) else if k = 1 then
    (fun s => J s + ε • W s) else (fun s => ε • W s)
  have hτ0 : τ 0 = a := rfl
  have hτ1 : τ 1 = t₀ := rfl
  have hτ2 : τ 2 = t₁ := rfl
  have hτ3 : τ 3 = b := rfl
  have hV0 : V 0 = fun _ => 0 := rfl
  have hV1 : V 1 = fun s => J s + ε • W s := rfl
  have hV2 : V 2 = fun s => ε • W s := rfl
  have hVs : ∀ k < 3, SmoothAlong γ (V k) I := by
    intro k hk
    interval_cases k
    · rw [hV0]; exact smoothAlong_zero
    · rw [hV1]; exact smoothAlong_add hJs (smoothAlong_smul hWs contDiff_const)
    · rw [hV2]; exact smoothAlong_smul hWs contDiff_const
  have hpieces : ∀ k < 3, Icc (τ k) (τ (k + 1)) ⊆ Icc a b := by
    intro k hk
    interval_cases k
    · show Icc a t₀ ⊆ Icc a b; exact Icc_subset_Icc le_rfl (ht₀₁.le.trans ht₁b.le)
    · show Icc t₀ t₁ ⊆ Icc a b; exact Icc_subset_Icc hat₀ ht₁b.le
    · show Icc t₁ b ⊆ Icc a b; exact Icc_subset_Icc (hat₀.trans ht₀₁.le) le_rfl
  have hcovV : ∀ k < 3, ∀ t ∈ I, S.gA γ (S.covDA γ (V k)) (vel γ) t = 0 := by
    intro k hk t ht
    have hsym := (S.met (γ t)).symm (S.met_mem_U (γ t))
    have hW1 : S.gA γ (S.covDA γ W) (vel γ) t = 0 := by
      rw [show S.gA γ (S.covDA γ W) (vel γ) t = (S.met (γ t)).g _ (S.covDA γ W t) (vel γ t) from rfl,
        hcovW t ht, map_smul, smul_apply, hsym]
      have := hPperp t ht; simp only [gA] at this; rw [this, smul_zero]
    have hsW : ∀ c : ℝ, S.covDA γ (fun s => c • W s) t = c • S.covDA γ W t := fun c => by
      have := S.covDA_smul (φ := fun _ => c) (differentiableAt_const c) (hdiff hWs t ht)
      simpa using this
    interval_cases k
    · show (S.met (γ t)).g _ (S.covDA γ (V 0) t) (vel γ t) = 0
      rw [hV0, S.covDA_zero]; simp
    · show (S.met (γ t)).g _ (S.covDA γ (V 1) t) (vel γ t) = 0
      rw [hV1, S.covDA_add (hdiff hJs t ht) ?_, hsW, map_add, map_smul, add_apply, smul_apply]
      · simp only [gA] at hW1 ⊢
        rw [hW1, smul_zero, add_zero, hsym]
        have := hperpJ t ht; simp only [gA] at this; exact this
      · have h : rep (chartAt E (γ t)) γ (fun s => ε • W s) = fun s => ε • rep (chartAt E (γ t)) γ W s :=
          funext fun s => by simp [rep]
        rw [h]; exact (hdiff hWs t ht).const_smul ε
    · show (S.met (γ t)).g _ (S.covDA γ (V 2) t) (vel γ t) = 0
      rw [hV2, hsW, map_smul, smul_apply]
      simp only [gA] at hW1 ⊢; rw [hW1, smul_zero]
  -- the index of the broken field
  have hq0 : ∀ t, S.indexIntegrandA γ (fun _ => (0 : E)) t = 0 := fun t => by
    simp only [indexIntegrandA, gA, S.covDA_zero, riemA, map_zero, sub_self]
  have hI0 : S.indexA γ (fun _ => (0 : E)) a t₀ = 0 := by simp [indexA, hq0]
  have hI1 : S.indexA γ (V 1) t₀ t₁ = -(2 * ε * α) + ε ^ 2 * S.indexA γ W t₀ t₁ := by
    rw [hV1]
    simp only [indexA]
    rw [integral_congr (g := fun t => S.indexIntegrandA γ J t + 2 * ε * S.indexBilinA γ J W t +
        ε ^ 2 * S.indexIntegrandA γ W t) fun t ht => S.indexIntegrandA_add_smul ε
        (hdiff hJs t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)))
        (hdiff hWs t (hsub01 (by rwa [uIcc_of_le ht₀₁.le] at ht)))]
    rw [integral_add ((hItg hJs hsub01 ht₀₁.le).add ((hBtg hsub01 ht₀₁.le).const_mul _))
      ((hItg hWs hsub01 ht₀₁.le).const_mul _), integral_add (hItg hJs hsub01 ht₀₁.le)
      ((hBtg hsub01 ht₀₁.le).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hIJW]
    have := hIJ; simp only [indexA] at this; rw [this]
    ring
  have hI2 : S.indexA γ (V 2) t₁ b = ε ^ 2 * S.indexA γ W t₁ b := by
    rw [hV2]
    simp only [indexA]
    rw [integral_congr (g := fun t => ε ^ 2 * S.indexIntegrandA γ W t) fun t ht =>
      S.indexIntegrandA_smul ε (hdiff hWs t (hsub1b (by rwa [uIcc_of_le ht₁b.le] at ht)))]
    rw [intervalIntegral.integral_const_mul]
  have hsum : ∑ k ∈ Finset.range 3, S.indexA γ (V k) (τ k) (τ (k + 1)) =
      -(2 * ε * α) + ε ^ 2 * β := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    show S.indexA γ (V 0) a t₀ + S.indexA γ (V 1) t₀ t₁ + S.indexA γ (V 2) t₁ b = _
    rw [hV0, hI0, hI1, hI2]
    simp only [β]; ring
  have hneg : ∑ k ∈ Finset.range 3, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0 := by
    rw [hsum]
    have hβ : ε ^ 2 * β ≤ ε ^ 2 * |β| := mul_le_mul_of_nonneg_left (le_abs_self β) (by positivity)
    have hε2 : ε * |β| < α := by
      simp only [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg β]
    nlinarith
  -- apply the piecewise second-variation theorem
  have hτmono : ∀ k < 3, τ k ≤ τ (k + 1) := by
    intro k hk
    interval_cases k
    · exact hat₀
    · exact ht₀₁.le
    · exact ht₁b.le
  obtain ⟨s, hs0, hfutk, hc1k, hstart, hend, hjunck, hlonger⟩ := S.exists_longer_pw_c1 hγ (n := 3) (τ := τ)
    (V := V) hτmono hsub (fun t ht => hunit t ht) (fun t ht => hfut t ht)
    (fun k hk t ht => hVs k hk t (hsub (hpieces k hk ht)))
    (fun k hk t ht => hcovV k hk t (hsub (hpieces k hk ht)))
    (fun k hk => by
      have hk2 : k < 2 := by omega
      interval_cases k
      · show (0 : E) = J t₀ + ε • (φ t₀ • P t₀); rw [hJ0, hφ0]; simp
      · show J t₁ + ε • (φ t₁ • P t₁) = ε • (φ t₁ • P t₁); rw [hJ1, zero_add])
    rfl (by show ε • (φ b • P b) = 0; rw [hφb]; simp) hneg
  exact ⟨τ, fun k t => S.expVar γ (V k) (fun _ => 0) (s, t), hτ0, hτ3, hτmono, hfutk, hc1k, hstart,
    hend, hjunck, hlonger⟩

/-- **Interior conjugate pair ⇒ non-maximality (timelike branch).**  Let `γ` be a unit
future-directed timelike space-time geodesic, `[a,b] ⊆ I` (any closed segment, no chart
condition), and let `γ(t₀)`, `γ(t₁)` be conjugate along `γ` with `a ≤ t₀ < t₁ < b` (the second
point strictly inside).  Then there is a piecewise smooth future-directed timelike curve from
`γ(a)` to `γ(b)` (three pieces `[a,t₀]`, `[t₀,t₁]`, `[t₁,b]`) with strictly larger proper time. -/
theorem not_maximal_of_conjugate {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {a b t₀ t₁ : ℝ} (hsub : Icc a b ⊆ I) (hat₀ : a ≤ t₀) (ht₁b : t₁ < b)
    (hconj : S.IsConjugateAlong γ I t₀ t₁)
    (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVec (γ t) (vel γ t)) :
    ∃ (τ : ℕ → ℝ) (σ : ℕ → ℝ → X), τ 0 = a ∧ τ 3 = b ∧ (∀ k < 3, τ k ≤ τ (k + 1)) ∧
      (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
      σ 0 (τ 0) = γ a ∧ σ 2 (τ 3) = γ b ∧
      (∀ k, k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) ∧
      S.properTime γ a b < ∑ k ∈ Finset.range 3, S.properTime (σ k) (τ k) (τ (k + 1)) := by
  obtain ⟨τ, σ, h0, h3, hm, hf, -, hs, he, hj, hl⟩ :=
    S.not_maximal_of_conjugate_c1 hγ hsub hat₀ ht₁b hconj hunit hfut
  exact ⟨τ, σ, h0, h3, hm, hf, hs, he, hj, hl⟩

end LorentzSpacetime

end SingularityLab.Geometry
