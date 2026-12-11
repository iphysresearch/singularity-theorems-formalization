import SingularityLab.Geometry.HyperFocal

/-!
# SG-02 closeout 7f: remaining lifts to arbitrary closed segments

* null branch of the point-to-point index criterion along a whole space-time geodesic
  (`conjugate_of_indexA_neg_null`) and the null amplitude (`hasDerivAt_amplitude_null_along`);
* spacelike hypersurfaces (timelike normal) along the space-time normal geodesic, across charts:
  adapted frame data `HyperData`, initial Jacobi tensor (`HyperData.init_data`: `A(0) = I`,
  `A'(0)_{ij} = −II(u_j,u_i)`, zero Wronskian, `θ(0) = −Σ II(u_j,u_j)`), focal points ⇔
  `det A = 0` (`HyperData.isFocalAlong_iff_det`), budget focusing (`HyperData.focalAlong_of_budget`),
  index form with the boundary term `−II(w,w)` (`HyperData.focalAlong_of_index_neg`), and the
  boundary term from the real second variation of energy (`HyperData.surface_energy_variation`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {Fs : Type*} [NormedAddCommGroup Fs] [NormedSpace ℝ Fs]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X) {d : ℕ}

/-- **Timelike-frame description of the index integrand and its ingredients** at one parameter
(chart-local, any closed segment). -/
theorem index_frame_timelike_local {γ : ℝ → X} {I : Set ℝ} {e : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) {V : ℝ → E} {t : ℝ}
    (htI : t ∈ I) (hV : S.gA γ (vel γ) V t = 0) (hDV : S.gA γ (vel γ) (S.covDA γ V) t = 0)
    (hVd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hDVc : ContinuousAt (rep (chartAt E (γ t)) γ (S.covDA γ V)) t) :
    ContinuousAt (S.tidalA γ e) t ∧
      HasVDerivAt (S.compsA γ e V) (S.compsA γ e (S.covDA γ V) t) t ∧
      ContinuousAt (S.compsA γ e (S.covDA γ V)) t ∧
      S.indexIntegrandA γ V t = indexIntegrand (S.tidalA γ e t) (S.compsA γ e V t)
        (S.compsA γ e (S.covDA γ V) t) := by
  have hγ := hF.geod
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
    (S.rep_covDA hd hVd hc htc).symm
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
  · have := (S.metric _ hc).hasVDerivAt_comps hFc htL hVd
    rw [← hcomp_t] at this
    intro i
    exact (this i).congr_of_eventuallyEq (by
      filter_upwards [hCev V] with s hs; rw [hs])
  · refine ContinuousAt.congr ?_ (hCev _).symm
    refine continuousAt_pi.2 fun i => ?_
    have hgc : ContinuousAt (fun s => (S.metric _ hc).g (chartAt E (γ t) (γ s))) t :=
      ((S.metric _ hc).differentiableAt_g (hg.mem_U t htL)).continuousAt.comp
        (f := fun r => chartAt E (γ t) (γ r)) (hg.hasDerivAt t htL).continuousAt
    exact (hgc.clm_apply (hF.parallel i t htI).1.continuousAt).clm_apply hDVc
  · have hpc : (S.metric _ hc).g (chartAt E (γ t) (γ t)) (deriv (fun r => chartAt E (γ t) (γ r)) t)
        (rep (chartAt E (γ t)) γ V t) = 0 := by
      rw [deriv_chart hd hc htc, ← S.gA_chart hc htc]; exact hV
    have hpc' : (S.metric _ hc).g (chartAt E (γ t) (γ t)) (deriv (fun r => chartAt E (γ t) (γ r)) t)
        ((S.metric _ hc).covD (fun r => chartAt E (γ t) (γ r)) (rep (chartAt E (γ t)) γ V) t) = 0 := by
      rw [hcov, deriv_chart hd hc htc, ← S.gA_chart hc htc]; exact hDV
    rw [S.indexIntegrandA_chart hc hγ hL htL hVd,
      (S.metric _ hc).index_integrand_frame hFc hdim htL hpc hpc', hKev.self_of_nhds,
      (hCev V).self_of_nhds, hcomp_t]


/-- **Null amplitude along the whole space-time geodesic** (branch `det A > 0`):
`W' = Wθ/d`, `(Wθ/d)' = −(Ric(k,k) + ‖Σ‖²)W/d`. -/
theorem hasDerivAt_amplitude_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hd : d ≠ 0) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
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
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ht₀ h0 h1
  have hdt : (S.jacobiMatA γ e J t).det ≠ 0 := by
    intro h; simp [detRatio, h] at hpos
  have hWt : wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0 := by
    rw [wronskian_const hF.geod.1 hF.geod.2.1 hA hP hK ht ht₀, hW]
  refine ⟨hasDerivAt_amplitude (hA t ht) hdet hpos, ?_⟩
  have := hasDerivAt_amplitude_deriv hd (hA t ht) (hP t ht) hdet hpos (B_symm hWt hdt)
  rwa [S.tidalA_trace_null hF hdim ht] at this

/-- **Negative screen index ⇒ conjugate point**, along the whole null space-time geodesic
(no chart condition on `[a,b]`). -/
theorem conjugate_of_indexA_neg_null {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) {V : ℝ → E}
    (hV : ∀ t ∈ Icc a b, S.gA γ (vel γ) V t = 0)
    (hDV : ∀ t ∈ Icc a b, S.gA γ (vel γ) (S.covDA γ V) t = 0)
    (hVd : ∀ t ∈ Icc a b, DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hDVc : ∀ t ∈ Icc a b, ContinuousAt (rep (chartAt E (γ t)) γ (S.covDA γ V)) t)
    (hVa : V a = 0) (hVb : V b = 0) (hneg : S.indexA γ V a b < 0) :
    ∃ t ∈ Ioc a b, S.IsConjugateAlong γ I a t := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := hF.geod
  have ha : a ∈ I := hsub ⟨le_rfl, hab⟩
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, hJa]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, hDJa]]
    exact hF.perp_k a ha j
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim hJ ha hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a ha) hJa hDJa
  have hloc := fun t (ht : t ∈ Icc a b) => S.index_frame_null_local hγ hF (hsub ht) (hV t ht)
    (hDV t ht) (hVd t ht) (hDVc t ht)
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
  exact ⟨t, ht, S.conjugate_of_det_zero_null_along hF hdim hJ ha (hsub (Ioc_subset_Icc_self ht))
    ht.1 hJa hDJa hdet⟩


section hyper

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  (Hs : (S.metric e he).HypersurfacePatch Fs)

/-- **Adapted frame data along the space-time normal geodesic** of a smooth spacelike
hypersurface: a parallel orthonormal frame of `γ'⊥` with `e_j(0) = Dφ(u_j)`, `(u_j)` orthonormal for
the induced metric. -/
structure HyperData (y₀ : Fs) (u : Fin 3 → Fs) (f : Fin 3 → ℝ → E) : Prop where
  mem : y₀ ∈ Hs.V
  smooth_φ : ContDiffOn ℝ (⊤ : ℕ∞) Hs.φ Hs.V
  smooth_N : ContDiffOn ℝ (⊤ : ℕ∞) Hs.N Hs.V
  frame : S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f (S.surfDom e Hs.φ Hs.N y₀)
  init : ∀ j, rep e (S.surfGeod e Hs.φ Hs.N y₀) (f j) 0 = fderiv ℝ Hs.φ y₀ (u j)
  orth : ∀ i j, (S.metric e he).g (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ (u i)) (fderiv ℝ Hs.φ y₀ (u j)) =
    if i = j then 1 else 0

theorem finrank_three_of_patch (Hs' : (S.metric e he).HypersurfacePatch Fs) :
    Module.finrank ℝ Fs = 3 := by
  have h1 := Hs'.codim_one
  have h4 : Module.finrank ℝ E = 4 := Fact.out
  omega

theorem exists_hyperData {y₀ : Fs} (hy₀ : y₀ ∈ Hs.V) (hφs : ContDiffOn ℝ (⊤ : ℕ∞) Hs.φ Hs.V)
    (hNs : ContDiffOn ℝ (⊤ : ℕ∞) Hs.N Hs.V) : ∃ u f, S.HyperData Hs y₀ u f := by
  classical
  have := Hs.finiteDimensional
  set x := Hs.φ y₀
  have hxU : x ∈ (S.metric e he).U := Hs.mem_U y₀ hy₀
  have hb := (S.metric e he).lorentz x hxU
  have hNN : (S.metric e he).g x (Hs.N y₀) (Hs.N y₀) = -1 := Hs.unit y₀ hy₀
  set D := fderiv ℝ Hs.φ y₀
  set W : Submodule ℝ E := LinearMap.range (D : Fs →ₗ[ℝ] E)
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < (S.metric e he).g x w w := by
    rintro w ⟨v, rfl⟩ hw
    exact hb.pos_of_perp_timelike (by rw [hNN]; norm_num) (Hs.normal y₀ hy₀ v) hw
  have hWdim : Module.finrank ℝ W = 3 := by
    rw [LinearMap.finrank_range_of_inj (Hs.immersion y₀ hy₀), S.finrank_three_of_patch Hs]
  obtain ⟨fe, hfeW, hfe⟩ := (S.metric e he).exists_orthonormal_of_posDef hxU W hWpos hWdim
  choose u hu using fun j => (hfeW j : fe j ∈ LinearMap.range (D : Fs →ₗ[ℝ] E))
  have hDu : ∀ j, D (u j) = fe j := fun j => hu j
  have hkf : ∀ j, (S.metric e he).g x (Hs.N y₀) (fe j) = 0 := fun j => by
    rw [← hDu]; exact Hs.normal y₀ hy₀ _
  have ht := HypersurfacePatch.mem_target S he Hs hy₀
  have hγ := S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀
  obtain ⟨h0, hsrc, hpos, hvel⟩ := S.surfGeod_zero he (N := Hs.N) ht
  set γ := S.surfGeod e Hs.φ Hs.N y₀
  set c₀ := chartAt E (γ 0)
  have hc₀ : c₀ ∈ atlas E X := chart_mem_atlas E (γ 0)
  have hsc₀ : γ 0 ∈ c₀.source := mem_chart_source E (γ 0)
  set T := trD e c₀ (γ 0)
  have hg : ∀ a b : E, (S.met (γ 0)).g (c₀ (γ 0)) (T a) (T b) = (S.metric e he).g x a b :=
    fun a b => by
      rw [show x = e (γ 0) from hpos.symm]; exact (S.g_trD he hc₀ hsrc hsc₀ a b).symm
  have hvel' : vel γ 0 = T (Hs.N y₀) := by
    rw [show Hs.N y₀ = rep e γ (vel γ) 0 from hvel.symm]; exact (pref_rep he hsrc).symm
  choose f hf using fun j => S.exists_parallelAlong hγ h0 (T (fe j))
  have hv := hγ.parallel_vel S
  have hunit0 : S.gA γ (vel γ) (vel γ) 0 = -1 := by
    show (S.met (γ 0)).g _ (vel γ 0) (vel γ 0) = -1
    rw [hvel', hg]; exact hNN
  refine ⟨u, f, hy₀, hφs, hNs, ⟨hγ, fun i => (hf i).1,
    fun t ht => (hγ.gA_vel_const S ht h0).trans hunit0, fun t ht i => ?_, fun t ht i j => ?_⟩,
    fun j => ?_, fun i j => by rw [hDu, hDu]; exact hfe i j⟩
  · rw [IsParallelAlong.gA_const S hγ hv (hf i).1 ht h0]
    show (S.met (γ 0)).g _ (vel γ 0) (f i 0) = 0
    rw [(hf i).2, hvel', hg]; exact hkf i
  · rw [IsParallelAlong.gA_const S hγ (hf i).1 (hf j).1 ht h0]
    show (S.met (γ 0)).g _ (f i 0) (f j 0) = _
    rw [(hf i).2, (hf j).2, hg]; exact hfe i j
  · show trD c₀ e (γ 0) (f j 0) = D (u j)
    rw [(hf j).2, hDu]
    exact trD_inv he hc₀ hsrc hsc₀ (fe j)

variable {Hs} {y₀ : Fs} {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E}

theorem HyperData.target (_hD : S.HyperData Hs y₀ u f) : ∀ y ∈ Hs.V, Hs.φ y ∈ e.target :=
  fun _ hy => HypersurfacePatch.mem_target S he Hs hy

theorem HyperData.zero (hD : S.HyperData Hs y₀ u f) :
    (0 : ℝ) ∈ S.surfDom e Hs.φ Hs.N y₀ ∧ S.surfGeod e Hs.φ Hs.N y₀ 0 ∈ e.source ∧
      e (S.surfGeod e Hs.φ Hs.N y₀ 0) = Hs.φ y₀ ∧
      rep e (S.surfGeod e Hs.φ Hs.N y₀) (vel (S.surfGeod e Hs.φ Hs.N y₀)) 0 = Hs.N y₀ :=
  S.surfGeod_zero he (HyperData.target S hD y₀ hD.mem)

theorem HyperData.gA0 (hD : S.HyperData Hs y₀ u f) (X Y : ℝ → E) :
    S.gA (S.surfGeod e Hs.φ Hs.N y₀) X Y 0 = (S.metric e he).g (Hs.φ y₀)
      (rep e (S.surfGeod e Hs.φ Hs.N y₀) X 0) (rep e (S.surfGeod e Hs.φ Hs.N y₀) Y 0) := by
  obtain ⟨-, hsrc, hpos, -⟩ := HyperData.zero S hD
  rw [S.gA_chart he hsrc, hpos]

/-- **Initial data of the hypersurface Jacobi tensor** along the space-time normal geodesic. -/
theorem HyperData.init_data (hD : S.HyperData Hs y₀ u f) :
    (∀ j, S.gA (S.surfGeod e Hs.φ Hs.N y₀) (vel (S.surfGeod e Hs.φ Hs.N y₀))
      (varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 = 0) ∧
    (∀ j, S.gA (S.surfGeod e Hs.φ Hs.N y₀) (vel (S.surfGeod e Hs.φ Hs.N y₀))
      (S.covDA (S.surfGeod e Hs.φ Hs.N y₀) (varField (S.surfFam e Hs.φ Hs.N y₀ (u j)))) 0 = 0) ∧
    S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
      (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 = 1 ∧
    S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
      (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 =
      Matrix.of (fun i j => -Hs.secondFF y₀ (u j) (u i)) ∧
    wronskian (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
        (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0)
      (S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
        (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0) = 0 ∧
    theta (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
        (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0)
      (S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
        (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0) =
      -∑ j, Hs.secondFF y₀ (u j) (u j) := by
  have hy₀ := hD.mem
  obtain ⟨-, -, -, hvel⟩ := HyperData.zero S hD
  have hJ := fun j => S.surfJac_spec he Hs.isOpen_V hD.smooth_φ hD.smooth_N
    (HyperData.target S hD) hy₀ (u j)
  have hsym := (S.metric e he).symm (Hs.mem_U y₀ hy₀)
  have hA : S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
      (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 = 1 := by
    ext i j
    simp only [jacobiMatA, HyperData.gA0 S hD, hD.init, (hJ j).2.1, hD.orth, Matrix.one_apply]
  have hP : S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
      (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 =
      Matrix.of (fun i j => -Hs.secondFF y₀ (u j) (u i)) := by
    ext i j
    simp only [jacobiMatA', HyperData.gA0 S hD, hD.init, (hJ j).2.2, Matrix.of_apply]
    rw [hsym]
    exact Hs.weingarten_secondFF hy₀ (u j) (u i)
  refine ⟨fun j => ?_, fun j => ?_, hA, hP, ?_, ?_⟩
  · rw [HyperData.gA0 S hD, hvel, (hJ j).2.1]; exact Hs.normal y₀ hy₀ _
  · rw [HyperData.gA0 S hD, hvel, (hJ j).2.2]; exact Hs.weingarten_perp hy₀ _
  · rw [hA, hP]
    ext i j
    simp [wronskian, Matrix.sub_apply, Hs.secondFF_symm hy₀]
  · rw [hA, hP, theta, expTensor, inv_one, Matrix.mul_one, Matrix.trace]
    simp [Matrix.diag]

/-- An orthonormal triple of the induced metric spans the parameter space. -/
theorem expand_orthonormal_hyper {y₀ : Fs} {u : Fin 3 → Fs}
    (hon : ∀ i j, (S.metric e he).g (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ (u i)) (fderiv ℝ Hs.φ y₀ (u j)) =
      if i = j then 1 else 0) (v : Fs) :
    v = ∑ j, (S.metric e he).g (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ v) (fderiv ℝ Hs.φ y₀ (u j)) • u j := by
  classical
  have := Hs.finiteDimensional
  set D := fderiv ℝ Hs.φ y₀
  set b := (S.metric e he).g (Hs.φ y₀)
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun x => b (D x) (D (u i))) hc
    simp [map_smul, hon] at this
    fin_cases i <;> simpa using this
  set B := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin, S.finrank_three_of_patch Hs])
  have hB : ∀ j, B j = u j := fun j => by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hv := B.sum_repr v
  have hc : ∀ i, B.repr v i = b (D v) (D (u i)) := by
    intro i
    conv_rhs => rw [← hv]
    simp [map_smul, hB, hon]
  conv_lhs => rw [← hv]
  simp [hB, hc]

/-- **Focal points of the hypersurface are exactly the degeneracies of its Jacobi tensor**, along
the space-time normal geodesic (no chart condition on `[0,b]`). -/
theorem HyperData.isFocalAlong_iff_det (hD : S.HyperData Hs y₀ u f) {b : ℝ}
    (hb : b ∈ S.surfDom e Hs.φ Hs.N y₀) (hb0 : 0 < b) :
    S.IsFocalAlong he Hs y₀ b ↔
      (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
        (fun j => varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) b).det = 0 := by
  classical
  have hy₀ := hD.mem
  have hγ := S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀
  obtain ⟨h0, hsrc, -, -⟩ := HyperData.zero S hD
  obtain ⟨hp0, hp1, -, -, -, -⟩ := HyperData.init_data S hD
  have hJ := fun j => S.surfJac_spec he Hs.isOpen_V hD.smooth_φ hD.smooth_N
    (HyperData.target S hD) hy₀ (u j)
  set γ := S.surfGeod e Hs.φ Hs.N y₀
  set J := fun j => varField (E := E) (S.surfFam e Hs.φ Hs.N y₀ (u j))
  have hF := hD.frame
  have hinj := trD_injective (chart_mem_atlas E (γ 0)) he (mem_chart_source E _) hsrc
  have hdim : Module.finrank ℝ E = 3 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hrep0 : ∀ j, trD (chartAt E (γ 0)) e (γ 0) (J j 0) = fderiv ℝ Hs.φ y₀ (u j) :=
    fun j => (hJ j).2.1
  have hrep1 : ∀ j, trD (chartAt E (γ 0)) e (γ 0) (S.covDA γ (J j) 0) = Hs.weingarten y₀ (u j) :=
    fun j => (hJ j).2.2
  -- a combination of the normal Jacobi fields
  have hcomb : ∀ c : Fin 3 → ℝ,
      S.IsJacobiAlong γ (fun τ => ∑ j, c j • J j τ) (S.surfDom e Hs.φ Hs.N y₀) ∧
      rep e γ (fun τ => ∑ j, c j • J j τ) 0 = fderiv ℝ Hs.φ y₀ (∑ j, c j • u j) ∧
      rep e γ (S.covDA γ (fun τ => ∑ j, c j • J j τ)) 0 = Hs.weingarten y₀ (∑ j, c j • u j) ∧
      (∀ i, S.gA γ (f i) (fun τ => ∑ j, c j • J j τ) b =
        ((S.jacobiMatA γ f J b).mulVec c) i) := fun c => by
    obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => (hJ j).1
    refine ⟨hJs, ?_, ?_, fun i => ?_⟩
    · simp only [rep, map_sum, map_smul, hrep0]
    · simp only [rep]
      rw [hDs 0 h0]
      simp only [map_sum, map_smul, LorentzMetric.HypersurfacePatch.weingarten_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (hrep1 j)
    · simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · rintro ⟨-, -, -, Jf, w, hJf, h0J, h1J, hne, hJb⟩
    set c : Fin 3 → ℝ := fun j =>
      (S.metric e he).g (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ w) (fderiv ℝ Hs.φ y₀ (u j))
    have hwexp : w = ∑ j, c j • u j := S.expand_orthonormal_hyper hD.orth w
    obtain ⟨hJs, hr0, hr1, hAc⟩ := hcomb c
    have heq := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJf hJs h0
      (hinj (by rw [show trD _ e (γ 0) (Jf 0) = rep e γ Jf 0 from rfl, h0J, hwexp]; exact hr0.symm))
      (hinj (by
        rw [show trD _ e (γ 0) (S.covDA γ Jf 0) = rep e γ (S.covDA γ Jf) 0 from rfl, h1J, hwexp]
        exact hr1.symm))
    have hc : c ≠ 0 := by
      intro hc0
      apply hne
      apply hinj
      rw [show trD _ e (γ 0) (Jf 0) = rep e γ Jf 0 from rfl, h0J, hwexp, map_zero]
      simp [hc0]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, ?_⟩
    ext i
    rw [← hAc i, Pi.zero_apply]
    simp only [gA, ← heq hb, hJb, map_zero]
  · intro hdet
    obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨hJs, hr0, hr1, hAci⟩ := hcomb c
    obtain ⟨-, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => (hJ j).1
    have hDw : fderiv ℝ Hs.φ y₀ (∑ j, c j • u j) ≠ 0 := by
      intro h0w
      apply hc
      funext i
      have := congrArg (fun x => (S.metric e he).g (Hs.φ y₀) x (fderiv ℝ Hs.φ y₀ (u i))) h0w
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hD.orth, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero, zero_apply]
        at this
      exact this
    have hp0' : ∀ j, (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (vel γ 0) (J j 0) = 0 := hp0
    have hp1' : ∀ j, (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (vel γ 0) (S.covDA γ (J j) 0) = 0 :=
      hp1
    have hperp := (IsJacobiAlong.perp S hγ hJs h0 (by
      simp only [gA, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hp0' j)) (by
      simp only [gA]
      rw [hDs 0 h0]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hp1' j)) hb).1
    simp only [gA] at hperp
    refine ⟨hy₀, hb0, hb, fun τ => ∑ j, c j • J j τ, ∑ j, c j • u j, hJs, hr0, hr1, ?_, ?_⟩
    · intro h0J
      apply hDw
      rw [← hr0]
      simp only [rep, h0J, map_zero]
    · show ∑ j, c j • J j b = 0
      have hon := hF.orthonormal b hb
      have hun := hF.unit b hb
      have hpe := hF.perp b hb
      simp only [gA] at hon hun hpe
      rw [(S.met (γ b)).timelike_expand (S.met_mem_U (γ b)) hun hpe hon hdim hperp]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h2 := (hAci i).trans (congrFun hAc i)
      simp only [gA, Pi.zero_apply] at h2
      rw [h2, zero_smul]

/-- **Budget focusing for the space-time normal geodesic of a spacelike hypersurface**, on any
closed segment `[0,t₁]` of its domain (across charts): with expansion
`θ(0) = −Σ_j II(u_j,u_j) = −3κ` and `Ric(γ',γ') ≥ −3a`, there is a focal point in `(0,t₁]`. -/
theorem HyperData.focalAlong_of_budget (hD : S.HyperData Hs y₀ u f) {t₁ κ : ℝ} {a : ℝ → ℝ}
    (hsub : Icc 0 t₁ ⊆ S.surfDom e Hs.φ Hs.N y₀) (hθ : ∑ j, Hs.secondFF y₀ (u j) (u j) = 3 * κ)
    (ha : ContinuousOn a (Icc 0 t₁)) (ha0 : ∀ t ∈ Icc 0 t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc 0 t₁, -(3 * a t) ≤ S.ricA (S.surfGeod e Hs.φ Hs.N y₀) t)
    (hbudget : ∫ t in (0 : ℝ)..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0 : ℝ)..t₁, a t) * (t₁ - 0)) :
    ∃ b ∈ Ioc 0 t₁, S.IsFocalAlong he Hs y₀ b := by
  have hdim : Module.finrank ℝ E = 3 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨hp0, hp1, hA, -, hW, hth⟩ := HyperData.init_data S hD
  obtain ⟨b, hb, hdet⟩ := S.focusing_timelike_along hD.frame hdim (by norm_num)
    (fun j => (S.surfJac_spec he Hs.isOpen_V hD.smooth_φ hD.smooth_N (HyperData.target S hD)
      hD.mem (u j)).1) hsub hp0 hp1 (by rw [hA]; simp) hW
    (by rw [hth, hθ]; push_cast; ring) ha ha0 (by exact_mod_cast hRic) hbudget hlen
  exact ⟨b, hb, (HyperData.isFocalAlong_iff_det S hD (hsub (Ioc_subset_Icc_self hb)) hb.1).2 hdet⟩

theorem secondFF_sum_hyper (Hs' : (S.metric e he).HypersurfacePatch Fs) (y : Fs)
    (c : Fin 3 → ℝ) (u : Fin 3 → Fs) :
    Hs'.secondFF y (∑ j, c j • u j) (∑ j, c j • u j) =
      ∑ i, ∑ j, c i * c j * Hs'.secondFF y (u i) (u j) := by
  simp only [LorentzMetric.HypersurfacePatch.secondFF, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, map_add]
  simp only [Fin.sum_univ_three]
  ring

/-- **Index form of the hypersurface with the boundary term**, along the space-time normal geodesic:
if `I(V) − II(w,w) < 0` for a field `V ⊥ γ'` (with `D_tV ⊥ γ'`) starting tangentially to the
hypersurface, `V(0) = Dφ(w)`, and vanishing at `b`, there is a focal point in `(0,b]`. -/
theorem HyperData.focalAlong_of_index_neg (hD : S.HyperData Hs y₀ u f) {b : ℝ} (hb0 : 0 < b)
    (hsub : Icc 0 b ⊆ S.surfDom e Hs.φ Hs.N y₀) {V : ℝ → E}
    (hVs : SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) V (S.surfDom e Hs.φ Hs.N y₀))
    (hV : ∀ t ∈ Icc 0 b, S.gA (S.surfGeod e Hs.φ Hs.N y₀) (vel (S.surfGeod e Hs.φ Hs.N y₀)) V t = 0)
    (hDV : ∀ t ∈ Icc 0 b, S.gA (S.surfGeod e Hs.φ Hs.N y₀) (vel (S.surfGeod e Hs.φ Hs.N y₀))
      (S.covDA (S.surfGeod e Hs.φ Hs.N y₀) V) t = 0)
    {w : Fs} (hV0 : rep e (S.surfGeod e Hs.φ Hs.N y₀) V 0 = fderiv ℝ Hs.φ y₀ w) (hVb : V b = 0)
    (hneg : S.indexA (S.surfGeod e Hs.φ Hs.N y₀) V 0 b - Hs.secondFF y₀ w w < 0) :
    ∃ t ∈ Ioc 0 b, S.IsFocalAlong he Hs y₀ t := by
  classical
  by_contra hno
  push Not at hno
  have hy₀ := hD.mem
  have hγ := S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀
  set γ := S.surfGeod e Hs.φ Hs.N y₀
  set I := S.surfDom e Hs.φ Hs.N y₀
  set J := fun j => varField (E := E) (S.surfFam e Hs.φ Hs.N y₀ (u j))
  have hdim : Module.finrank ℝ E = 3 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨hp0, hp1, hA0, hP0, hW0, -⟩ := HyperData.init_data S hD
  obtain ⟨h0I, -, -, -⟩ := HyperData.zero S hD
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hD.frame hdim
    (fun j => (S.surfJac_spec he Hs.isOpen_V hD.smooth_φ hD.smooth_N (HyperData.target S hD)
      hy₀ (u j)).1) h0I hp0 hp1
  have hdet : ∀ t ∈ Icc 0 b, (S.jacobiMatA γ f J t).det ≠ 0 := by
    intro t ht hz
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [hA0] at hz; simp at hz
    · exact hno t ⟨h, ht.2⟩ ((HyperData.isFocalAlong_iff_det S hD (hsub ht) h).2 hz)
  have hW : ∀ t ∈ I, wronskian (S.jacobiMatA γ f J t) (S.jacobiMatA' γ f J t) = 0 :=
    fun t ht => by rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht h0I, hW0]
  have hloc := fun t (ht : t ∈ Icc 0 b) => S.index_frame_timelike_local hD.frame hdim (hsub ht)
    (hV t ht) (hDV t ht) ((hVs t (hsub ht)).differentiableAt (by norm_num))
    (S.continuousAt_rep_covDA hγ hVs (hsub ht))
  have hnn := index_focal_nonneg (A := S.jacobiMatA γ f J) (P := S.jacobiMatA' γ f J)
    (K := S.tidalA γ f) (V := S.compsA γ f V) (V' := S.compsA γ f (S.covDA γ V)) hb0.le hsub hA hP
    (fun t ht => (hloc t ht).1) (fun t ht => B_symm (hW t (hsub ht)) (hdet t ht)) hdet
    (fun t ht => (hloc t ht).2.1) (fun t ht => (hloc t ht).2.2.1)
    (by funext i; simp [compsA, gA, hVb])
  have hidx : indexForm (S.tidalA γ f) (S.compsA γ f V) (S.compsA γ f (S.covDA γ V)) 0 b =
      S.indexA γ V 0 b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hb0.le] at ht
    exact ((hloc t ht).2.2.2).symm
  have hc0 : ∀ j, S.compsA γ f V 0 j =
      (S.metric e he).g (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ w) (fderiv ℝ Hs.φ y₀ (u j)) := fun j => by
    simp only [compsA]
    rw [HyperData.gA0 S hD, hD.init, hV0, (S.metric e he).symm (Hs.mem_U y₀ hy₀)]
  have hwexp := S.expand_orthonormal_hyper hD.orth w
  have hbd : (expTensor (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0)).mulVec (S.compsA γ f V 0) ⬝ᵥ
      S.compsA γ f V 0 = -Hs.secondFF y₀ w w := by
    rw [expTensor, hA0, inv_one, Matrix.mul_one, hP0]
    conv_rhs => rw [hwexp]
    rw [S.secondFF_sum_hyper Hs y₀ _ u, ← Finset.sum_neg_distrib]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hc0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hs.secondFF_symm hy₀ (u j) (u i)]
    ring
  rw [hidx, hbd] at hnn
  linarith

/-- **The boundary term from the real second variation**: for `V(0) = Dφ(w)`, `Z(0) = accel(w)`
(the covariant acceleration of `s ↦ φ(y₀ + s w)`), `V(b) = Z(b) = 0`, the energy of the exponential
variation of the normal geodesic satisfies `E'(0) = 0`, `E''(0) = 2(I(V) − II(w,w))`.  As in the
codimension-two case, the initial curve `s ↦ c(s,0)` only matches the surface curve to second order
(same point, velocity and covariant acceleration; it need not lie on the hypersurface) — only this
2-jet enters the boundary term; the hypersurface analogue of `surface_osculation` is not stated
separately. -/
theorem HyperData.surface_energy_variation (hD : S.HyperData Hs y₀ u f) {b : ℝ} (hb0 : 0 < b)
    (hsub : Icc 0 b ⊆ S.surfDom e Hs.φ Hs.N y₀) {V Z : ℝ → E}
    (hVs : SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) V (S.surfDom e Hs.φ Hs.N y₀))
    (hZs : SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) Z (S.surfDom e Hs.φ Hs.N y₀)) {w : Fs}
    (hV0 : rep e (S.surfGeod e Hs.φ Hs.N y₀) V 0 = fderiv ℝ Hs.φ y₀ w)
    (hZ0 : rep e (S.surfGeod e Hs.φ Hs.N y₀) Z 0 = fderiv ℝ (fderiv ℝ Hs.φ) y₀ w w +
      (S.metric e he).Γ (Hs.φ y₀) (fderiv ℝ Hs.φ y₀ w) (fderiv ℝ Hs.φ y₀ w))
    (hVb : V b = 0) (hZb : Z b = 0) :
    ∃ δ > 0, ∃ E₁ : ℝ → ℝ,
      (∀ s ∈ Ioo (-δ) δ, HasDerivAt
        (fun s => ∫ t in (0 : ℝ)..b, S.energyV (S.expVar (S.surfGeod e Hs.φ Hs.N y₀) V Z) (s, t))
          (E₁ s) s) ∧
      E₁ 0 = 0 ∧
      HasDerivAt E₁ (2 * (S.indexA (S.surfGeod e Hs.φ Hs.N y₀) V 0 b - Hs.secondFF y₀ w w)) 0 := by
  have hy₀ := hD.mem
  obtain ⟨δ, hδ, E₁, hE, hE0, hE1⟩ := S.energy_variation
    (S.surfGeod_isGeodesic (e := e) (φ := Hs.φ) (N := Hs.N) y₀) hb0.le hsub hVs hZs
  obtain ⟨-, -, -, hvel⟩ := HyperData.zero S hD
  have hsym := (S.metric e he).symm (Hs.mem_U y₀ hy₀)
  have hVvel0 : S.gA (S.surfGeod e Hs.φ Hs.N y₀) V (vel (S.surfGeod e Hs.φ Hs.N y₀)) 0 = 0 := by
    rw [HyperData.gA0 S hD, hV0, hvel, hsym]; exact Hs.normal y₀ hy₀ w
  have hZvel0 : S.gA (S.surfGeod e Hs.φ Hs.N y₀) Z (vel (S.surfGeod e Hs.φ Hs.N y₀)) 0 =
      Hs.secondFF y₀ w w := by
    rw [HyperData.gA0 S hD, hZ0, hvel, hsym]; rfl
  have hVb' : S.gA (S.surfGeod e Hs.φ Hs.N y₀) V (vel (S.surfGeod e Hs.φ Hs.N y₀)) b = 0 := by
    simp [gA, hVb]
  have hZb' : S.gA (S.surfGeod e Hs.φ Hs.N y₀) Z (vel (S.surfGeod e Hs.φ Hs.N y₀)) b = 0 := by
    simp [gA, hZb]
  refine ⟨δ, hδ, E₁, hE, by rw [hE0, hVb', hVvel0]; ring, ?_⟩
  rw [hZb', hZvel0] at hE1
  convert hE1 using 2; ring

end hyper

end LorentzSpacetime

end SingularityLab.Geometry
