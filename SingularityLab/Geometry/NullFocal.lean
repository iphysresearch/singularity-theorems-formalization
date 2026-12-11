import SingularityLab.Geometry.NullSurface
import SingularityLab.Geometry.IndexFormExtra

/-!
# SG-02 closeout 7b: null normal geodesic families of a spacelike 2-surface, focal points

`P` is a `NullNormalPatch` in an atlas chart `e` of the space-time.  For `y₀ ∈ P.V` and a
direction `v`, the **normal family** `c_v(s,t) = geodAt(φ(y₀ + s v), k(y₀ + s v))(t)` is a real
smooth geodesic family (`GeodesicFamily`), defined along the whole maximal null normal geodesic
`γ = normalGeod P y₀` (across charts).  Its variation field `normalJac P y₀ v` is a Jacobi field
with `J(0) = Dφ(v)`, `D_tJ(0) = ∇_v k` (`normalJac_spec`) — the latter may have a component along
`k`; only the screen part enters below.

* `IsNullFocal P y₀ b`: some nonzero direction `v` whose normal-family variation field becomes
  tangential (`∈ span γ'`) at `b` — a focal point of the surface along the null normal geodesic.
* screen frame adapted to the surface (`exists_screenFrame`): `e_j(0) = Dφ(u_j)`, `(u_j)`
  orthonormal for the induced metric, `l(0)` the second null normal;
* Jacobi tensor `A_{ij} = g(e_i, J_{u_j})`: `A(0) = I`, `P(0)_{ij} = −II_k(u_j,u_i)` symmetric,
  zero initial Wronskian, `θ(0) = −Σ_j II_k(u_j,u_j)` (the null expansion of the surface along `k`);
* **bridge** `isNullFocal_iff_det`: focal points are exactly the zeros of `det A`;
* **budget focusing** `nullFocal_of_budget`; **index form with boundary term**
  `nullFocal_of_index_neg` (`I(X) − II_k(w,w) < 0` ⇒ focal point in `(0,b]`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- Null parallel frame along a space-time geodesic with prescribed initial data. -/
theorem exists_nullFrameAlong_of {d : ℕ} {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {l₀ : E} {f₀ : Fin d → E}
    (hnull : S.gA γ (vel γ) (vel γ) t₀ = 0)
    (hll : (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0)
    (hkl : (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1)
    (hke : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (f₀ i) = 0)
    (hle : ∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (f₀ i) = 0)
    (hee : ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (f₀ i) (f₀ j) =
      if i = j then 1 else 0) :
    ∃ (l : ℝ → E) (f : Fin d → ℝ → E), S.IsNullFrameAlong γ l f I ∧ l t₀ = l₀ ∧
      ∀ i, f i t₀ = f₀ i := by
  obtain ⟨l, hl⟩ := S.exists_parallelAlong hγ ht₀ l₀
  choose f hf using fun i => S.exists_parallelAlong hγ ht₀ (f₀ i)
  have hv := hγ.parallel_vel S
  refine ⟨l, f, ⟨hγ, hl.1, fun i => (hf i).1, fun t ht => (hγ.gA_vel_const S ht ht₀).trans hnull,
    fun t ht => ?_, fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩,
    hl.2, fun i => (hf i).2⟩
  · rw [IsParallelAlong.gA_const S hγ hl.1 hl.1 ht ht₀]; simpa [gA, hl.2] using hll
  · rw [IsParallelAlong.gA_const S hγ hv hl.1 ht ht₀]; simpa [gA, hl.2] using hkl
  · rw [IsParallelAlong.gA_const S hγ hv (hf i).1 ht ht₀]; simpa [gA, (hf i).2] using hke i
  · rw [IsParallelAlong.gA_const S hγ hl.1 (hf i).1 ht ht₀]
    simpa [gA, hl.2, (hf i).2] using hle i
  · rw [IsParallelAlong.gA_const S hγ (hf i).1 (hf j).1 ht ht₀]
    simpa [gA, (hf i).2, (hf j).2] using hee i j

/-- **Null-frame description of the index integrand and its ingredients** at one parameter
(chart-local, any closed segment). -/
theorem index_frame_null_local {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {l : ℝ → E} {f : Fin 2 → ℝ → E} (hF : S.IsNullFrameAlong γ l f I) {V : ℝ → E} {t : ℝ}
    (htI : t ∈ I) (hV : S.gA γ (vel γ) V t = 0) (hDV : S.gA γ (vel γ) (S.covDA γ V) t = 0)
    (hVd : DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t)
    (hDVc : ContinuousAt (rep (chartAt E (γ t)) γ (S.covDA γ V)) t) :
    ContinuousAt (S.tidalA γ f) t ∧
      HasVDerivAt (S.compsA γ f V) (S.compsA γ f (S.covDA γ V) t) t ∧
      ContinuousAt (S.compsA γ f (S.covDA γ V)) t ∧
      S.indexIntegrandA γ V t = indexIntegrand (S.tidalA γ f t) (S.compsA γ f V t)
        (S.compsA γ f (S.covDA γ V) t) := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hc := chart_mem_atlas E (γ t)
  have htc := mem_chart_source E (γ t)
  obtain ⟨ε, hε, hL⟩ := S.exists_chartPiece hγ htI
  have htL : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hg := hL.geodesic S hγ hc
  have hFc := hF.chartFrame S hc hL
  have hd := hγ.curveDiffAt S htI
  have hKev : S.tidalA γ f =ᶠ[𝓝 t] (S.metric _ hc).tidal (fun r => chartAt E (γ t) (γ r))
      (fun i => rep (chartAt E (γ t)) γ (f i)) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => S.tidalA_chart hc hγ hL hs
  have hCev : ∀ W : ℝ → E, S.compsA γ f W =ᶠ[𝓝 t] (S.metric _ hc).comps
      (fun r => chartAt E (γ t) (γ r)) (fun i => rep (chartAt E (γ t)) γ (f i))
      (rep (chartAt E (γ t)) γ W) := fun W =>
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds htL) fun s hs => by
      funext i; exact S.gA_chart hc (hL.mem s hs)
  have hcov : (S.metric _ hc).covD (fun r => chartAt E (γ t) (γ r))
      (rep (chartAt E (γ t)) γ V) t = rep (chartAt E (γ t)) γ (S.covDA γ V) t :=
    (S.rep_covDA hd hVd hc htc).symm
  have hcomp_t : S.compsA γ f (S.covDA γ V) t = (S.metric _ hc).comps
      (fun r => chartAt E (γ t) (γ r)) (fun i => rep (chartAt E (γ t)) γ (f i))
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
  · have := (S.metric _ hc).hasVDerivAt_comps_null hFc htL hVd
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
      (S.metric _ hc).index_integrand_frame_null hFc hdim htL hpc hpc', hKev.self_of_nhds,
      (hCev V).self_of_nhds, hcomp_t]

section patch

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

/-- Normal initial data along the surface line `s ↦ y₀ + s v`. -/
noncomputable def normalData (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂) (s : ℝ) :
    E × E := (P.φ (y₀ + s • v), P.k (y₀ + s • v))

/-- The normal geodesic family in direction `v`. -/
noncomputable def normalFam (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂) :
    ℝ × ℝ → X := fun q =>
  S.geodAt (dataP e (S.normalData P y₀ v) q.1) (dataV e (S.normalData P y₀ v) q.1) q.2

/-- The null normal geodesic from `φ(y₀)` with initial velocity `k(y₀)`. -/
noncomputable def normalGeod (P : (S.metric e he).NullNormalPatch F₂) (y₀ : F₂) : ℝ → X :=
  S.geodAt (e.symm (P.φ y₀)) (trD e (chartAt E (e.symm (P.φ y₀))) (e.symm (P.φ y₀)) (P.k y₀))

/-- Its maximal parameter interval. -/
noncomputable def normalDom (P : (S.metric e he).NullNormalPatch F₂) (y₀ : F₂) : Set ℝ :=
  S.geodDom (e.symm (P.φ y₀)) (trD e (chartAt E (e.symm (P.φ y₀))) (e.symm (P.φ y₀)) (P.k y₀))

/-- The variation field of the normal family (a normal Jacobi field). -/
noncomputable def normalJac (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂) : ℝ → E :=
  varField (S.normalFam P y₀ v)

variable (P : (S.metric e he).NullNormalPatch F₂)

theorem normalData_zero (y₀ v : F₂) : S.normalData P y₀ v 0 = (P.φ y₀, P.k y₀) := by
  simp [normalData]

theorem dataP_normal (y₀ v : F₂) : dataP e (S.normalData P y₀ v) 0 = e.symm (P.φ y₀) := by
  simp [dataP, S.normalData_zero]

theorem dataV_normal (y₀ v : F₂) :
    dataV e (S.normalData P y₀ v) 0 =
      trD e (chartAt E (e.symm (P.φ y₀))) (e.symm (P.φ y₀)) (P.k y₀) := by
  simp [dataV, S.dataP_normal, S.normalData_zero]

theorem φ_mem_target {y : F₂} (hy : y ∈ P.V) : P.φ y ∈ e.target := by
  have := P.mem_U y hy; rwa [S.domain] at this

theorem normalGeod_isGeodesic (y₀ : F₂) :
    S.IsSpacetimeGeodesic (S.normalGeod P y₀) (S.normalDom P y₀) :=
  S.geodAt_isGeodesic _ _

/-- **Normal Jacobi fields from the real normal family**: Jacobi along the whole null normal
geodesic, with `J(0) = Dφ v` and `D_tJ(0) = ∇_v k` (in the patch chart). -/
theorem normalJac_spec {y₀ : F₂} (hy₀ : y₀ ∈ P.V) (v : F₂) :
    S.IsJacobiAlong (S.normalGeod P y₀) (S.normalJac P y₀ v) (S.normalDom P y₀) ∧
      rep e (S.normalGeod P y₀) (S.normalJac P y₀ v) 0 = fderiv ℝ P.φ y₀ v ∧
      rep e (S.normalGeod P y₀) (S.covDA (S.normalGeod P y₀) (S.normalJac P y₀ v)) 0 =
        P.weingarten y₀ v := by
  set U₀ : Set ℝ := {s | y₀ + s • v ∈ P.V}
  have hline : Continuous fun s : ℝ => y₀ + s • v := by fun_prop
  have hU₀ : IsOpen U₀ := P.isOpen_V.preimage hline
  have h0U : (0 : ℝ) ∈ U₀ := by simp [U₀, hy₀]
  have hz : ContDiffOn ℝ (⊤ : ℕ∞) (S.normalData P y₀ v) U₀ := by
    have hl : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => y₀ + s • v) U₀ := by fun_prop
    exact (P.smooth_φ.comp hl fun s hs => hs).prodMk (P.smooth_k.comp hl fun s hs => hs)
  have hzt : ∀ s ∈ U₀, (S.normalData P y₀ v s).1 ∈ e.target := fun s hs => S.φ_mem_target P hs
  obtain ⟨hJ, h1, h2⟩ := S.geodFamily_jacobi he hU₀ h0U hz hzt
  simp only [S.dataP_normal, S.dataV_normal] at hJ h1 h2
  have hφd : HasDerivAt (fun s : ℝ => P.φ (y₀ + s • v)) (fderiv ℝ P.φ y₀ v) 0 := by
    have := ((P.contDiffAt_φ hy₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀) (by simp)
    simp only [id, one_smul] at this
    exact this
  have hkd : HasDerivAt (fun s : ℝ => P.k (y₀ + s • v)) (fderiv ℝ P.k y₀ v) 0 := by
    have := ((P.contDiffAt_k hy₀).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀) (by simp)
    simp only [id, one_smul] at this
    exact this
  refine ⟨hJ, ?_, ?_⟩
  · exact h1.trans hφd.deriv
  · refine h2.trans ?_
    simp only [LorentzMetric.covD, LorentzMetric.NullNormalPatch.weingarten, normalData]
    rw [hkd.deriv, hφd.deriv]
    simp

theorem normalGeod_zero {y₀ : F₂} (hy₀ : y₀ ∈ P.V) :
    (0 : ℝ) ∈ S.normalDom P y₀ ∧ S.normalGeod P y₀ 0 ∈ e.source ∧
      e (S.normalGeod P y₀ 0) = P.φ y₀ ∧ rep e (S.normalGeod P y₀) (vel (S.normalGeod P y₀)) 0 = P.k y₀ := by
  have h := S.data_spec he (z := S.normalData P y₀ 0) (s := 0) (S.φ_mem_target P (by simpa using hy₀))
  simp only [S.dataP_normal, S.dataV_normal, S.normalData_zero] at h
  obtain ⟨h0, hsrc, hpos, hvel⟩ := h
  refine ⟨h0, hsrc, hpos, ?_⟩
  rw [← deriv_chart ((S.normalGeod_isGeodesic P y₀).curveDiffAt S h0) he hsrc]
  exact hvel

/-- **Linearity of normal Jacobi fields in the direction.** -/
theorem normalJac_sum {y₀ : F₂} (hy₀ : y₀ ∈ P.V) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → F₂) :
    EqOn (S.normalJac P y₀ (∑ i ∈ s, c i • u i)) (fun t => ∑ i ∈ s, c i • S.normalJac P y₀ (u i) t)
      (S.normalDom P y₀) := by
  have hγ := S.normalGeod_isGeodesic P y₀
  obtain ⟨h0, hsrc, -, -⟩ := S.normalGeod_zero P hy₀
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ s c fun i _ => (S.normalJac_spec P hy₀ (u i)).1
  obtain ⟨hJv, hv1, hv2⟩ := S.normalJac_spec P hy₀ (∑ i ∈ s, c i • u i)
  have hc := chart_mem_atlas E (S.normalGeod P y₀ 0)
  have hcs := mem_chart_source E (S.normalGeod P y₀ 0)
  refine IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJv hJs h0 ?_ ?_
  · apply trD_injective hc he hcs hsrc
    show rep e _ (S.normalJac P y₀ _) 0 = rep e _ (fun t => ∑ i ∈ s, c i • S.normalJac P y₀ (u i) t) 0
    rw [hv1]
    simp only [rep, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (S.normalJac_spec P hy₀ (u i)).2.1]; rfl
  · apply trD_injective hc he hcs hsrc
    show rep e _ (S.covDA _ (S.normalJac P y₀ _)) 0 =
      rep e _ (S.covDA _ (fun t => ∑ i ∈ s, c i • S.normalJac P y₀ (u i) t)) 0
    rw [hv2]
    simp only [rep, hDs 0 h0, map_sum, map_smul, P.weingarten_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (S.normalJac_spec P hy₀ (u i)).2.2]; rfl

/-- **Screen frame adapted to the surface**: an orthonormal basis `Dφ(u_j)` of the tangent plane
is transported to a parallel screen along the null normal geodesic, together with the second null
normal `l` (`g(k,l) = −1`, `l ⊥ TP`). -/
theorem exists_screenFrame {y₀ : F₂} (hy₀ : y₀ ∈ P.V) :
    ∃ (u : Fin 2 → F₂) (l : ℝ → E) (f : Fin 2 → ℝ → E),
      S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀) ∧
      (∀ j, rep e (S.normalGeod P y₀) (f j) 0 = fderiv ℝ P.φ y₀ (u j)) ∧
      ∀ i j, (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ (u i)) (fderiv ℝ P.φ y₀ (u j)) =
        if i = j then 1 else 0 := by
  classical
  have := P.finiteDimensional
  set x := P.φ y₀
  set k₀ := P.k y₀
  have hxU : x ∈ (S.metric e he).U := P.mem_U y₀ hy₀
  have hb := (S.metric e he).lorentz x hxU
  set D := fderiv ℝ P.φ y₀
  -- an orthonormal basis of the tangent plane
  set W : Submodule ℝ E := LinearMap.range (D : F₂ →ₗ[ℝ] E)
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < (S.metric e he).g x w w := by
    rintro w ⟨u, rfl⟩ hw
    exact P.spacelike y₀ hy₀ u (fun h => hw (by simp [h]))
  have hWdim : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj (P.immersion y₀ hy₀), P.dim_two]
  obtain ⟨fe, hfeW, hfe⟩ := (S.metric e he).exists_orthonormal_of_posDef hxU W hWpos hWdim
  choose u hu using fun j => (hfeW j : fe j ∈ LinearMap.range (D : F₂ →ₗ[ℝ] E))
  have hDu : ∀ j, D (u j) = fe j := fun j => hu j
  -- the second null normal
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨l', -, hl'l', hkl', -, -, -⟩ := (S.metric e he).exists_null_frame_at hxU (P.null y₀ hy₀)
    (P.ne_zero y₀ hy₀) (d := 2) hdim
  set a : Fin 2 → ℝ := fun j => (S.metric e he).g x l' (fe j)
  set c : ℝ := -(a 0 ^ 2 + a 1 ^ 2) / 2
  set lv : E := l' - (a 0 • fe 0 + a 1 • fe 1) + c • k₀
  have hsym := (S.metric e he).symm hxU
  have hkf : ∀ j, (S.metric e he).g x k₀ (fe j) = 0 := fun j => by rw [← hDu]; exact P.normal y₀ hy₀ _
  have hkk : (S.metric e he).g x k₀ k₀ = 0 := P.null y₀ hy₀
  have h00 := hfe 0 0
  have h01 := hfe 0 1
  have h10 := hfe 1 0
  have h11 := hfe 1 1
  simp only [Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, one_ne_zero]
    at h00 h01 h10 h11
  have hlf : ∀ j, (S.metric e he).g x lv (fe j) = 0 := fun j => by
    fin_cases j <;> simp [lv, a, map_add, map_sub, map_smul, h00, h01, h10, h11, hkf]
  have hkl'' : (S.metric e he).g x k₀ l' = -1 := hkl'
  have hkl : (S.metric e he).g x k₀ lv = -1 := by
    simp only [lv, map_add, map_sub, map_smul, smul_eq_mul, hkf, hkk, mul_zero, add_zero,
      sub_zero]
    exact hkl''
  have hlk : (S.metric e he).g x l' k₀ = -1 := by rw [hsym]; exact hkl''
  have hfl : ∀ j, (S.metric e he).g x (fe j) l' = a j := fun j => hsym _ _
  have hfk : ∀ j, (S.metric e he).g x (fe j) k₀ = 0 := fun j => by rw [hsym]; exact hkf j
  have hll' : (S.metric e he).g x l' l' = 0 := hl'l'
  have hll : (S.metric e he).g x lv lv = 0 := by
    simp only [lv, map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, hll', hlk, hkl'', hkf, hkk, hfl, hfk, h00, h01, h10, h11]
    simp only [a, c]
    ring
  -- transport to the preferred chart at `γ 0` and along the geodesic
  have hγ := S.normalGeod_isGeodesic P y₀
  obtain ⟨h0, hsrc, hpos, hvel⟩ := S.normalGeod_zero P hy₀
  set γ := S.normalGeod P y₀
  set c₀ := chartAt E (γ 0)
  have hc₀ : c₀ ∈ atlas E X := chart_mem_atlas E (γ 0)
  have hsc₀ : γ 0 ∈ c₀.source := mem_chart_source E (γ 0)
  set T := trD e c₀ (γ 0)
  have hg : ∀ a b : E, (S.met (γ 0)).g (c₀ (γ 0)) (T a) (T b) = (S.metric e he).g x a b := fun a b => by
    rw [show x = e (γ 0) from hpos.symm]; exact (S.g_trD he hc₀ hsrc hsc₀ a b).symm
  have hvel' : vel γ 0 = T k₀ := by
    rw [show k₀ = rep e γ (vel γ) 0 from hvel.symm]; exact (pref_rep he hsrc).symm
  obtain ⟨l, f, hF, hl0, hf0⟩ := S.exists_nullFrameAlong_of (d := 2) hγ h0 (l₀ := T lv)
    (f₀ := fun j => T (fe j)) (by
      show (S.met (γ 0)).g _ (vel γ 0) (vel γ 0) = 0
      rw [hvel', hg]; exact hkk) (by rw [hg]; exact hll) (by rw [hvel', hg]; exact hkl)
    (fun i => by rw [hvel', hg]; exact hkf i) (fun i => by rw [hg]; exact hlf i)
    (fun i j => by rw [hg]; exact hfe i j)
  refine ⟨u, l, f, hF, fun j => ?_, fun i j => by rw [hDu, hDu]; exact hfe i j⟩
  show trD c₀ e (γ 0) (f j 0) = D (u j)
  rw [hf0 j, hDu]
  exact trD_inv he hc₀ hsrc hsc₀ (fe j)

/-- **Focal point of the surface along the null normal geodesic**: some nonzero direction whose
normal-family variation field (a real variation through null normal geodesics) is tangential
(`∈ span γ'`) at `b`. -/
def IsNullFocal (y₀ : F₂) (b : ℝ) : Prop :=
  y₀ ∈ P.V ∧ 0 < b ∧ b ∈ S.normalDom P y₀ ∧ ∃ v : F₂, v ≠ 0 ∧ ∃ μ : ℝ,
    S.normalJac P y₀ v b = μ • vel (S.normalGeod P y₀) b

/-- An orthonormal pair of the induced metric spans the parameter space (expansion
`v = Σ_j g(Dφ v, Dφ u_j) u_j`). -/
theorem expand_orthonormal {y₀ : F₂} {u : Fin 2 → F₂}
    (hon : ∀ i j, (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ (u i)) (fderiv ℝ P.φ y₀ (u j)) =
      if i = j then 1 else 0) (v : F₂) :
    v = ∑ j, (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ v) (fderiv ℝ P.φ y₀ (u j)) • u j := by
  classical
  have := P.finiteDimensional
  set D := fderiv ℝ P.φ y₀
  set b := (S.metric e he).g (P.φ y₀)
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun x => b (D x) (D (u i))) hc
    simp [map_smul, hon] at this
    fin_cases i <;> simpa using this
  set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [P.dim_two])
  have hB : ∀ j, B j = u j := fun j => by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hv := B.sum_repr v
  have hc : ∀ i, B.repr v i = b (D v) (D (u i)) := by
    intro i
    conv_rhs => rw [← hv]
    simp [map_smul, hB, hon]
    fin_cases i <;> simp
  conv_lhs => rw [← hv]
  simp [hB, hc]

/-- Adapted screen-frame data along the null normal geodesic (as produced by
`exists_screenFrame`). -/
structure ScreenData (y₀ : F₂) (u : Fin 2 → F₂) (l : ℝ → E) (f : Fin 2 → ℝ → E) : Prop where
  mem : y₀ ∈ P.V
  frame : S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀)
  init : ∀ j, rep e (S.normalGeod P y₀) (f j) 0 = fderiv ℝ P.φ y₀ (u j)
  orth : ∀ i j, (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ (u i)) (fderiv ℝ P.φ y₀ (u j)) =
    if i = j then 1 else 0

theorem exists_screenData {y₀ : F₂} (hy₀ : y₀ ∈ P.V) :
    ∃ u l f, S.ScreenData P y₀ u l f := by
  obtain ⟨u, l, f, h1, h2, h3⟩ := S.exists_screenFrame P hy₀
  exact ⟨u, l, f, hy₀, h1, h2, h3⟩

variable {P} {y₀ : F₂} {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E}

theorem ScreenData.gA0 (hD : S.ScreenData P y₀ u l f) (X Y : ℝ → E) :
    S.gA (S.normalGeod P y₀) X Y 0 = (S.metric e he).g (P.φ y₀)
      (rep e (S.normalGeod P y₀) X 0) (rep e (S.normalGeod P y₀) Y 0) := by
  obtain ⟨-, hsrc, hpos, -⟩ := S.normalGeod_zero P hD.mem
  rw [S.gA_chart he hsrc, hpos]

/-- **Initial data of the screen Jacobi tensor**: `J ⊥ k`, `D_tJ ⊥ k`, `A(0) = I`,
`P(0)_{ij} = −II_k(u_j,u_i)`, zero Wronskian, `θ(0) = −Σ_j II_k(u_j,u_j)`. -/
theorem ScreenData.init_data (hD : S.ScreenData P y₀ u l f) :
    (∀ j, S.gA (S.normalGeod P y₀) (vel (S.normalGeod P y₀)) (S.normalJac P y₀ (u j)) 0 = 0) ∧
    (∀ j, S.gA (S.normalGeod P y₀) (vel (S.normalGeod P y₀))
      (S.covDA (S.normalGeod P y₀) (S.normalJac P y₀ (u j))) 0 = 0) ∧
    S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 = 1 ∧
    S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 =
      Matrix.of (fun i j => -P.secondFF y₀ (u j) (u i)) ∧
    wronskian (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0)
      (S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0) = 0 ∧
    theta (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0)
      (S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0) =
      -∑ j, P.secondFF y₀ (u j) (u j) := by
  have hy₀ := hD.mem
  obtain ⟨-, -, -, hvel⟩ := S.normalGeod_zero P hy₀
  have hJ := fun j => S.normalJac_spec P hy₀ (u j)
  have hsym := (S.metric e he).symm (P.mem_U y₀ hy₀)
  have hA : S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 = 1 := by
    ext i j
    simp only [jacobiMatA, hD.gA0, hD.init, (hJ j).2.1, hD.orth, Matrix.one_apply]
  have hP : S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 =
      Matrix.of (fun i j => -P.secondFF y₀ (u j) (u i)) := by
    ext i j
    simp only [jacobiMatA', hD.gA0, hD.init, (hJ j).2.2, Matrix.of_apply]
    rw [hsym, P.weingarten_secondFF hy₀]
  refine ⟨fun j => ?_, fun j => ?_, hA, hP, ?_, ?_⟩
  · rw [hD.gA0, hvel, (hJ j).2.1]; exact P.normal y₀ hy₀ _
  · rw [hD.gA0, hvel, (hJ j).2.2]; exact P.weingarten_perp hy₀ _
  · rw [hA, hP]
    ext i j
    simp [wronskian, Matrix.sub_apply, P.secondFF_symm hy₀]
  · rw [hA, hP, theta, expTensor, inv_one, Matrix.mul_one, Matrix.trace]
    simp [Matrix.diag]

/-- **Focal points are exactly the degeneracies of the screen Jacobi tensor.** -/
theorem ScreenData.isNullFocal_iff_det (hD : S.ScreenData P y₀ u l f) {b : ℝ}
    (hb : b ∈ S.normalDom P y₀) (hb0 : 0 < b) :
    S.IsNullFocal P y₀ b ↔
      (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) b).det = 0 := by
  classical
  have hy₀ := hD.mem
  have hγ := S.normalGeod_isGeodesic P y₀
  obtain ⟨h0, -, -, -⟩ := S.normalGeod_zero P hy₀
  obtain ⟨hp0, hp1, -, -, -, -⟩ := ScreenData.init_data S hD
  set γ := S.normalGeod P y₀
  set J := fun j => S.normalJac P y₀ (u j)
  have hF := hD.frame
  constructor
  · rintro ⟨-, -, -, v, hv, μ, hμ⟩
    set c : Fin 2 → ℝ := fun j => (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ v) (fderiv ℝ P.φ y₀ (u j))
    have hvexp : v = ∑ j, c j • u j := S.expand_orthonormal P hD.orth v
    have hJv : S.normalJac P y₀ v b = ∑ j, c j • J j b := by
      have := S.normalJac_sum P hy₀ Finset.univ c u hb
      rw [← hvexp] at this; exact this
    have hc : c ≠ 0 := by
      intro hc0
      apply hv
      rw [hvexp]; simp [hc0]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, ?_⟩
    ext i
    have h1 : S.gA γ (f i) (S.normalJac P y₀ v) b = 0 := by
      simp only [gA, hμ, map_smul, smul_eq_mul]
      have := hF.perp_k b hb i
      simp only [gA] at this
      rw [(S.met (γ b)).symm (S.met_mem_U (γ b)), this, mul_zero]
    simp only [gA, hJv, map_sum, map_smul, smul_eq_mul] at h1
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro hdet
    obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    set v := ∑ j, c j • u j
    have hJv := S.normalJac_sum P hy₀ Finset.univ c u
    -- `v ≠ 0`
    have hv : v ≠ 0 := by
      intro hv0
      apply hc
      funext i
      have := congrArg (fun x => (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ x)
        (fderiv ℝ P.φ y₀ (u i))) hv0
      simp only [v, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hD.orth, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero, zero_apply] at this
      exact this
    -- `J_v(b) ⊥ k` and `J_v(b) ⊥ e_i`
    obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => (S.normalJac_spec P hy₀ (u j)).1
    have hp0' : ∀ j, (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (vel γ 0) (J j 0) = 0 := hp0
    have hp1' : ∀ j, (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (vel γ 0) (S.covDA γ (J j) 0) = 0 := hp1
    have hperp := (IsJacobiAlong.perp S hγ hJs h0 (by
      simp only [gA, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hp0' j)) (by
      simp only [gA]
      rw [hDs 0 h0]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hp1' j)) hb).1
    have hscreen : ∀ i, S.gA γ (f i) (fun τ => ∑ j, c j • J j τ) b = 0 := fun i => by
      have h1 := congrFun hAc i
      simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
      simp only [gA, map_sum, map_smul, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    have hexp := (S.met (γ b)).null_expand (S.met_mem_U (γ b)) (hF.null b hb) (hF.null_l b hb)
      (hF.cross b hb) (hF.perp_k b hb) (hF.perp_l b hb) (hF.orthonormal b hb) hdim hperp
    refine ⟨hy₀, hb0, hb, v, hv, -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b)
      (∑ j, c j • J j b), ?_⟩
    rw [hJv hb]
    have hscreen' : ∀ i, (S.met (γ b)).g (chartAt E (γ b) (γ b)) (f i b) (∑ j, c j • J j b) = 0 :=
      hscreen
    conv_lhs => rw [hexp]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hscreen' i, zero_smul]), add_zero]

/-- **Budget focusing for the null normal geodesic of a spacelike 2-surface.**  With null
expansion `θ_k(y₀) = −Σ_j II_k(u_j,u_j) = −2κ` and `Ric(k,k) ≥ −2a` with the budget conditions on
`[0,t₁]` (any closed segment of the normal geodesic, across charts), there is a focal point of the
surface in `(0,t₁]`. -/
theorem ScreenData.nullFocal_of_budget (hD : S.ScreenData P y₀ u l f) {t₁ κ : ℝ} {a : ℝ → ℝ}
    (hsub : Icc 0 t₁ ⊆ S.normalDom P y₀) (hθ : ∑ j, P.secondFF y₀ (u j) (u j) = 2 * κ)
    (ha : ContinuousOn a (Icc 0 t₁)) (ha0 : ∀ t ∈ Icc 0 t₁, 0 ≤ a t)
    (hRic : ∀ t ∈ Icc 0 t₁, -(2 * a t) ≤ S.ricA (S.normalGeod P y₀) t)
    (hbudget : ∫ t in (0 : ℝ)..t₁, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0 : ℝ)..t₁, a t) * (t₁ - 0)) :
    ∃ b ∈ Ioc 0 t₁, S.IsNullFocal P y₀ b := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨hp0, hp1, hA, -, hW, hth⟩ := ScreenData.init_data S hD
  obtain ⟨b, hb, hdet⟩ := S.focusing_null_along hD.frame hdim (by norm_num)
    (fun j => (S.normalJac_spec P hD.mem (u j)).1) hsub hp0 hp1 (by rw [hA]; simp) hW
    (by rw [hth, hθ]; push_cast; ring) ha ha0 (by exact_mod_cast hRic) hbudget hlen
  exact ⟨b, hb, (ScreenData.isNullFocal_iff_det S hD (hsub (Ioc_subset_Icc_self hb)) hb.1).2 hdet⟩

theorem secondFF_sum (P : (S.metric e he).NullNormalPatch F₂) (y : F₂) (c : Fin 2 → ℝ)
    (u : Fin 2 → F₂) :
    P.secondFF y (∑ j, c j • u j) (∑ j, c j • u j) =
      ∑ i, ∑ j, c i * c j * P.secondFF y (u i) (u j) := by
  simp only [LorentzMetric.NullNormalPatch.secondFF, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, map_add]
  simp only [Fin.sum_univ_two]
  ring

/-- **Index form of the surface with the boundary term**: if
`I(V) − II_k(w,w) < 0` for a field `V ⊥ k` (with `D_tV ⊥ k`) starting tangentially to the surface,
`V(0) = Dφ(w)`, and vanishing at `b`, then there is a focal point of the surface in `(0,b]`.  The
boundary term is the one produced by the second variation of energy (`accel_secondFF`,
`EnergyVariation`). -/
theorem ScreenData.nullFocal_of_index_neg (hD : S.ScreenData P y₀ u l f) {b : ℝ} (hb0 : 0 < b)
    (hsub : Icc 0 b ⊆ S.normalDom P y₀) {V : ℝ → E}
    (hVs : SmoothAlong (S.normalGeod P y₀) V (S.normalDom P y₀))
    (hV : ∀ t ∈ Icc 0 b, S.gA (S.normalGeod P y₀) (vel (S.normalGeod P y₀)) V t = 0)
    (hDV : ∀ t ∈ Icc 0 b, S.gA (S.normalGeod P y₀) (vel (S.normalGeod P y₀))
      (S.covDA (S.normalGeod P y₀) V) t = 0)
    {w : F₂} (hV0 : rep e (S.normalGeod P y₀) V 0 = fderiv ℝ P.φ y₀ w) (hVb : V b = 0)
    (hneg : S.indexA (S.normalGeod P y₀) V 0 b - P.secondFF y₀ w w < 0) :
    ∃ t ∈ Ioc 0 b, S.IsNullFocal P y₀ t := by
  classical
  by_contra hno
  push Not at hno
  have hy₀ := hD.mem
  have hγ := S.normalGeod_isGeodesic P y₀
  set γ := S.normalGeod P y₀
  set I := S.normalDom P y₀
  set J := fun j => S.normalJac P y₀ (u j)
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨hp0, hp1, hA0, hP0, hW0, -⟩ := ScreenData.init_data S hD
  obtain ⟨h0I, -, -, -⟩ := S.normalGeod_zero P hy₀
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hD.frame hdim
    (fun j => (S.normalJac_spec P hy₀ (u j)).1) h0I hp0 hp1
  have hdet : ∀ t ∈ Icc 0 b, (S.jacobiMatA γ f J t).det ≠ 0 := by
    intro t ht hz
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; rw [hA0] at hz; simp at hz
    · exact hno t ⟨h, ht.2⟩ ((ScreenData.isNullFocal_iff_det S hD (hsub ht) h).2 hz)
  have hW : ∀ t ∈ I, wronskian (S.jacobiMatA γ f J t) (S.jacobiMatA' γ f J t) = 0 := fun t ht => by
    rw [wronskian_const hγ.1 hγ.2.1 hA hP hK ht h0I, hW0]
  have hloc := fun t (ht : t ∈ Icc 0 b) => S.index_frame_null_local hγ hD.frame (hsub ht) (hV t ht)
    (hDV t ht) ((hVs t (hsub ht)).differentiableAt (by norm_num))
    (S.continuousAt_rep_covDA hγ hVs (hsub ht))
  have hnn := index_focal_nonneg (A := S.jacobiMatA γ f J) (P := S.jacobiMatA' γ f J)
    (K := S.tidalA γ f) (V := S.compsA γ f V) (V' := S.compsA γ f (S.covDA γ V)) hb0.le hsub hA hP
    (fun t ht => (hloc t ht).1) (fun t ht => B_symm (hW t (hsub ht)) (hdet t ht)) hdet
    (fun t ht => (hloc t ht).2.1) (fun t ht => (hloc t ht).2.2.1)
    (by funext i; simp [compsA, gA, hVb])
  -- identify the two terms
  have hidx : indexForm (S.tidalA γ f) (S.compsA γ f V) (S.compsA γ f (S.covDA γ V)) 0 b =
      S.indexA γ V 0 b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hb0.le] at ht
    exact ((hloc t ht).2.2.2).symm
  have hc0 : ∀ j, S.compsA γ f V 0 j =
      (S.metric e he).g (P.φ y₀) (fderiv ℝ P.φ y₀ w) (fderiv ℝ P.φ y₀ (u j)) := fun j => by
    simp only [compsA]
    rw [ScreenData.gA0 S hD, hD.init, hV0, (S.metric e he).symm (P.mem_U y₀ hy₀)]
  have hwexp := S.expand_orthonormal P hD.orth w
  have hbd : (expTensor (S.jacobiMatA γ f J 0) (S.jacobiMatA' γ f J 0)).mulVec (S.compsA γ f V 0) ⬝ᵥ
      S.compsA γ f V 0 = -P.secondFF y₀ w w := by
    rw [expTensor, hA0, inv_one, Matrix.mul_one, hP0]
    conv_rhs => rw [hwexp]
    rw [S.secondFF_sum P y₀ _ u]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hc0, Fin.sum_univ_two]
    rw [P.secondFF_symm hy₀ (u 0) (u 1)]
    ring
  rw [hidx, hbd] at hnn
  linarith

end patch

end LorentzSpacetime

end SingularityLab.Geometry
