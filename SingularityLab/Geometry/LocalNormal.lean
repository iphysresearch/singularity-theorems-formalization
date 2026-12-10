import SingularityLab.Geometry.CausalBridge

/-!
# SG-03 A4: radial geodesics and the Gauss lemma in a chart

For a chart metric `M` (a `LorentzMetric E`):

* `mem_maxG_of_flowDom`, `expC_smul_of_mem`, `flowDom_smul`: rescaling of maximal geodesics;
  the radial curve `s ↦ expC x (s • w)` is the maximal geodesic with data `(x, w)`, and its domain
  contains `[0,1]` as soon as `expC x w` is defined.
* `hasDerivAt_radial`: the velocity of the radial geodesic at `s = 1` is `D expC_x(w) w`.
* `gauss`: **Gauss lemma** `g_{exp_x w}(D exp_x(w) u, D exp_x(w) w) = g_x(u, w)`, proved from the
  real geodesic variation `(s,t) ↦ expC x (t • (w + s • u))`: the function
  `t ↦ g(∂_s F, ∂_t F)(0,t)` has derivative `g(D_t ∂_s F, ∂_t F) = g(D_s ∂_t F, ∂_t F)
  = ½ ∂_s g(∂_t F, ∂_t F) = g_x(w, u)` (energy is constant along each geodesic slice), and
  vanishes at `t = 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- Rescaling: if `expC x (t • v)` is defined then `t` is in the domain of the maximal geodesic
with data `(x, v)`. -/
theorem mem_maxG_of_flowDom {x v : E} {t : ℝ} (h : ((1 : ℝ), (x, t • v)) ∈ M.flowDom) :
    t ∈ (M.maxG (x, v)).2 := by
  have hx : x ∈ M.U := h.1
  rcases eq_or_ne t 0 with rfl | ht
  · exact (M.maxG_spec (z := (x, v)) hx).1
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, t • v)) hx
  obtain ⟨hτ, hτd⟩ := hσ.comp_affine (inv_ne_zero ht) 0
  have hm0 : (0 : ℝ) ∈ (fun s => t⁻¹ * s + 0) ⁻¹' (M.maxG (x, t • v)).2 := by simpa using h0
  obtain ⟨-, -, -, -, hmax⟩ := M.maxG_spec (z := (x, v)) hx
  have e1 : (fun s => (M.maxG (x, t • v)).1 (t⁻¹ * s + 0)) 0 = x := by simpa using hx0
  have e2 : deriv (fun s => (M.maxG (x, t • v)).1 (t⁻¹ * s + 0)) 0 = v := by
    rw [hτd 0 hm0]; simp [hv0, smul_smul, inv_mul_cancel₀ ht]
  obtain ⟨hsub, -⟩ := hmax _ _ hτ hm0 e1 e2
  apply hsub
  show t⁻¹ * t + 0 ∈ (M.maxG (x, t • v)).2
  rw [inv_mul_cancel₀ ht, add_zero]; exact h.2

/-- On the domain of the maximal geodesic, the radial curve is that geodesic. -/
theorem expC_smul_of_mem {x w : E} (hx : x ∈ M.U) {r : ℝ} (hr : r ∈ (M.maxG (x, w)).2) :
    ((1 : ℝ), (x, r • w)) ∈ M.flowDom ∧ M.expC x (r • w) = (M.maxG (x, w)).1 r := by
  obtain ⟨h0, hx0, hv0, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  by_cases hr0 : r = 0
  · subst hr0; rw [zero_smul, expC_zero hx, hx0]; exact ⟨(flowDom_one_zero hx).1, rfl⟩
  · obtain ⟨hτ, hτd⟩ := hσ.comp_affine hr0 0
    have hm0 : (0 : ℝ) ∈ (fun u => r * u + 0) ⁻¹' (M.maxG (x, w)).2 := by simpa using h0
    have hm1 : (1 : ℝ) ∈ (fun u => r * u + 0) ⁻¹' (M.maxG (x, w)).2 := by simpa using hr
    obtain ⟨hd, he⟩ := flowGeod_eq hτ hm0 hm1
    have e1 : (M.maxG (x, w)).1 (r * 0 + 0) = x := by simpa using hx0
    have e2 : deriv (fun u => (M.maxG (x, w)).1 (r * u + 0)) 0 = r • w := by
      rw [hτd 0 hm0]; simp [hv0]
    rw [e1, e2] at hd he
    refine ⟨hd, ?_⟩
    show (M.flowGeod (1, (x, r • w))).1 = _
    rw [he]; simp

theorem flowDom_iff_mem_maxG {x w : E} (hx : x ∈ M.U) {r : ℝ} :
    ((1 : ℝ), (x, r • w)) ∈ M.flowDom ↔ r ∈ (M.maxG (x, w)).2 :=
  ⟨mem_maxG_of_flowDom, fun h => (expC_smul_of_mem hx h).1⟩

theorem flowDom_smul {x w : E} (h : ((1 : ℝ), (x, w)) ∈ M.flowDom) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ((1 : ℝ), (x, s • w)) ∈ M.flowDom := by
  have hx : x ∈ M.U := h.1
  obtain ⟨h0, -, -, ⟨hσ, -⟩, -⟩ := M.maxG_spec (z := (x, w)) hx
  have h1 : (1 : ℝ) ∈ (M.maxG (x, w)).2 := h.2
  exact (flowDom_iff_mem_maxG hx).2 (hσ.isPreconnected.Icc_subset h0 h1 hs)

/-- The radial curve agrees with the maximal geodesic near every point of its domain. -/
theorem radial_eventuallyEq {x w : E} (hx : x ∈ M.U) {r : ℝ} (hr : r ∈ (M.maxG (x, w)).2) :
    (fun s => M.expC x (s • w)) =ᶠ[𝓝 r] (M.maxG (x, w)).1 := by
  have hσ := (M.maxG_spec (z := (x, w)) hx).2.2.2.1.1
  filter_upwards [hσ.isOpen.mem_nhds hr] with s hs
  exact (expC_smul_of_mem hx hs).2

theorem radial_isGeodesic {x w : E} (hx : x ∈ M.U) :
    M.IsGeodesic (fun s => M.expC x (s • w)) (M.maxG (x, w)).2 := by
  have hσ := (M.maxG_spec (z := (x, w)) hx).2.2.2.1.1
  exact hσ.congr fun s hs => (expC_smul_of_mem hx hs).2.symm

/-- Velocity of the radial curve. -/
theorem hasDerivAt_radial {x w : E} {s : ℝ} (h : ((1 : ℝ), (x, s • w)) ∈ M.flowDom) :
    HasDerivAt (fun r => M.expC x (r • w)) (fderiv ℝ (M.expC x) (s • w) w) s := by
  have hd := differentiableAt_expC_right h
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq s ((hasDerivAt_id s).smul_const w) (by simp)
  simpa [Function.comp_def] using this

/-- The variation `(σ,τ) ↦ expC x (τ • (w + σ • u))` behind the Gauss lemma. -/
noncomputable def gaussVar (M : LorentzMetric E) (x w u : E) (q : ℝ × ℝ) : E :=
  M.expC x (q.2 • (w + q.1 • u))

theorem gaussVar_isGeodesicVariation (x w u : E) :
    M.IsGeodesicVariation (M.gaussVar x w u)
      {q : ℝ × ℝ | ((1 : ℝ), (x, q.2 • (w + q.1 • u))) ∈ M.flowDom} := by
  have hcont : Continuous fun q : ℝ × ℝ => ((1 : ℝ), (x, q.2 • (w + q.1 • u))) := by fun_prop
  refine ⟨M.isOpen_flowDom.preimage hcont, fun q hq => ?_, fun q hq => expC_mem_U hq,
    fun q hq => ?_⟩
  · have h1 := contDiffAt_expC hq
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (x, q.2 • (w + q.1 • u))) q := by fun_prop
    exact (h1.comp q h2).of_le (WithTop.coe_le_coe.2 le_top)
  · -- the `τ`-slice is the maximal geodesic with data `(x, w + σ u)` near `q.2`
    have hx : x ∈ M.U := hq.1
    have hmem : q.2 ∈ (M.maxG (x, w + q.1 • u)).2 := mem_maxG_of_flowDom hq
    have hev : (fun τ' => M.gaussVar x w u (q.1, τ')) =ᶠ[𝓝 q.2] (M.maxG (x, w + q.1 • u)).1 :=
      radial_eventuallyEq (w := w + q.1 • u) hx hmem
    have hσ := (M.maxG_spec (z := (x, w + q.1 • u)) hx).2.2.2.1.1
    have hd : ∀ᶠ τ in 𝓝 q.2, deriv (fun τ' => M.gaussVar x w u (q.1, τ')) τ =
        deriv (M.maxG (x, w + q.1 • u)).1 τ :=
      (Filter.Eventually.eventually_nhds hev).mono fun τ hτ => Filter.EventuallyEq.deriv_eq hτ
    have hg := hσ.hasDerivAt_deriv q.2 hmem
    rw [← hd.self_of_nhds, ← hev.self_of_nhds] at hg
    exact hg.congr_of_eventuallyEq hd

/-- The derivative computation behind the Gauss lemma, for an abstract geodesic variation whose
slices have energy `g_x(w + σ u, w + σ u)`. -/
theorem hasDerivAt_gauss_aux {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)} (hF : M.IsGeodesicVariation F O)
    {x w u : E} (hx : x ∈ M.U) {t : ℝ} (ht : ((0 : ℝ), t) ∈ O)
    (hen : (fun σ => M.g (F (σ, t)) (deriv (fun τ => F (σ, τ)) t) (deriv (fun τ => F (σ, τ)) t))
      =ᶠ[𝓝 0] fun σ : ℝ => M.g x (w + σ • u) (w + σ • u)) :
    HasDerivAt (fun τ => M.g (F (0, τ)) (deriv (fun σ => F (σ, τ)) 0)
      (deriv (fun τ' => F (0, τ')) τ)) (M.g x w u) t := by
  have hU : F (0, t) ∈ M.U := hF.mem_U _ ht
  have hγd : DifferentiableAt ℝ (fun τ => F (0, τ)) t :=
    (hasDerivAt_slice_snd (hF.differentiableAt ht)).differentiableAt
  obtain ⟨hJd, -, -⟩ := hF.jacobi ht
  have hTd : HasDerivAt (fun τ => deriv (fun τ' => F (0, τ')) τ)
      (-M.Γ (F (0, t)) (deriv (fun τ' => F (0, τ')) t) (deriv (fun τ' => F (0, τ')) t)) t :=
    hF.geodesic _ ht
  have h1 := M.hasDerivAt_g_along (γ := fun τ => F (0, τ)) hU hγd hJd hTd.differentiableAt
  have hcovT : M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun τ' => F (0, τ')) τ) t = 0 := by
    simp only [covD, hTd.deriv]; abel
  rw [hcovT, map_zero, add_zero, hF.covD_variation_symm ht] at h1
  have hβd : DifferentiableAt ℝ (fun σ => F (σ, t)) 0 :=
    (hasDerivAt_slice_fst (hF.differentiableAt ht)).differentiableAt
  have hNd : DifferentiableAt ℝ (fun σ => deriv (fun τ => F (σ, τ)) t) 0 := by
    have hev : (fun σ => deriv (fun τ => F (σ, τ)) t) =ᶠ[𝓝 0] fun σ => fderiv ℝ F (σ, t) (0, 1) :=
      (hF.eventually_mem_fst ht).mono fun σ hσ => hF.deriv_snd hσ
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact (hasDerivAt_slice_fst (G := fun r => fderiv ℝ F r (0, 1)) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)).differentiableAt
  have h2 := M.hasDerivAt_g_along (γ := fun σ => F (σ, t)) hU hβd hNd hNd
  have h3 : HasDerivAt (fun σ : ℝ => M.g x (w + σ • u) (w + σ • u)) (M.g x u w + M.g x w u) 0 := by
    have hl : HasDerivAt (fun σ : ℝ => w + σ • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have := ((hasDerivAt_const (0 : ℝ) (M.g x)).clm_apply hl).clm_apply hl
    simpa using this
  have huniq := (h2.congr_of_eventuallyEq hen.symm).unique h3
  set D := M.covD (fun σ => F (σ, t)) (fun σ => deriv (fun τ => F (σ, τ)) t) 0
  set T := deriv (fun τ => F (0, τ)) t
  have hsym1 := M.symm hU T D
  have hsym2 := M.symm hx u w
  have hval : M.g (F (0, t)) D T = M.g x w u := by
    have : M.g (F (0, t)) D T + M.g (F (0, t)) T D = M.g x u w + M.g x w u := huniq
    rw [hsym1, hsym2] at this
    linarith
  rw [hval] at h1
  exact h1

/-- **Gauss lemma.** -/
theorem gauss {x w : E} (h : ((1 : ℝ), (x, w)) ∈ M.flowDom) (u : E) :
    M.g (M.expC x w) (fderiv ℝ (M.expC x) w u) (fderiv ℝ (M.expC x) w w) = M.g x w u := by
  have hx : x ∈ M.U := h.1
  have hF : M.IsGeodesicVariation (M.gaussVar x w u)
      {q : ℝ × ℝ | ((1 : ℝ), (x, q.2 • (w + q.1 • u))) ∈ M.flowDom} :=
    gaussVar_isGeodesicVariation x w u
  have hO01 : ∀ t ∈ Icc (0 : ℝ) 1,
      ((0 : ℝ), t) ∈ {q : ℝ × ℝ | ((1 : ℝ), (x, q.2 • (w + q.1 • u))) ∈ M.flowDom} :=
    fun t ht => by
      show ((1 : ℝ), (x, t • (w + (0 : ℝ) • u))) ∈ M.flowDom
      simpa using flowDom_smul h ht
  -- energy of the slices
  have hen : ∀ t ∈ Icc (0 : ℝ) 1,
      (fun σ => M.g (M.gaussVar x w u (σ, t)) (deriv (fun τ => M.gaussVar x w u (σ, τ)) t)
        (deriv (fun τ => M.gaussVar x w u (σ, τ)) t)) =ᶠ[𝓝 0]
        fun σ : ℝ => M.g x (w + σ • u) (w + σ • u) := by
    intro t ht
    filter_upwards [hF.eventually_mem_fst (hO01 t ht)] with σ hσ
    have hmem : t ∈ (M.maxG (x, w + σ • u)).2 := mem_maxG_of_flowDom hσ
    obtain ⟨h0, hx0, hv0, ⟨hgeo, -⟩, -⟩ := M.maxG_spec (z := (x, w + σ • u)) hx
    have hev : (fun τ => M.gaussVar x w u (σ, τ)) =ᶠ[𝓝 t] (M.maxG (x, w + σ • u)).1 :=
      radial_eventuallyEq (w := w + σ • u) hx hmem
    have hβ : M.gaussVar x w u (σ, t) = (M.maxG (x, w + σ • u)).1 t := hev.self_of_nhds
    rw [hβ, hev.deriv_eq, hgeo.g_velocity_const hmem h0, hx0, hv0]
  set k : ℝ → ℝ := fun τ => M.g (M.gaussVar x w u (0, τ))
    (deriv (fun σ => M.gaussVar x w u (σ, τ)) 0) (deriv (fun τ' => M.gaussVar x w u (0, τ')) τ)
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt k (M.g x w u) t := fun t ht =>
    hasDerivAt_gauss_aux hF hx (hO01 t ht) (hen t ht)
  have hk0 : k 0 = 0 := by
    have hfun : (fun σ => M.gaussVar x w u (σ, 0)) = fun _ => x := funext fun σ => by
      simp [gaussVar, expC_zero hx]
    simp only [k, hfun, deriv_const, map_zero, zero_apply]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, k t - M.g x w u * t = k 0 - M.g x w u * 0 := by
    refine constant_of_has_deriv_right_zero (f := fun t => k t - M.g x w u * t) ?_ ?_
    · exact fun t ht => ((hk t ht).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro t ht
      have h' := (hk t (Ico_subset_Icc_self ht)).sub ((hasDerivAt_id t).const_mul (M.g x w u))
      rw [mul_one, sub_self] at h'
      exact h'.hasDerivWithinAt
  have hk1 : k 1 = M.g x w u := by
    have := hconst 1 ⟨zero_le_one, le_rfl⟩
    rw [hk0] at this; linarith
  have hγ1 : M.gaussVar x w u (0, 1) = M.expC x w := by simp [gaussVar]
  have hJ1 : deriv (fun σ => M.gaussVar x w u (σ, 1)) 0 = fderiv ℝ (M.expC x) w u := by
    have hd := differentiableAt_expC_right h
    have hl : HasDerivAt (fun σ : ℝ => w + σ • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
    have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hfun : (fun σ => M.gaussVar x w u (σ, 1)) = fun σ => M.expC x (w + σ • u) :=
      funext fun σ => by simp [gaussVar]
    rw [hfun]
    exact this.deriv
  have hT1 : deriv (fun τ' => M.gaussVar x w u (0, τ')) 1 = fderiv ℝ (M.expC x) w w := by
    have hfun : (fun τ' => M.gaussVar x w u (0, τ')) = fun r => M.expC x (r • w) :=
      funext fun r => by simp [gaussVar]
    rw [hfun]
    have := (hasDerivAt_radial (M := M) (x := x) (w := w) (s := 1) (by simpa using h)).deriv
    simpa using this
  have := hk1
  simp only [k, hγ1, hJ1, hT1] at this
  exact this

/-! ### Uniform normal neighbourhoods -/

/-- **Uniform normal data** at `x₀` for the chart metric `M`: every `x` near `x₀` has its
exponential map defined and injective (with injective differential) on the ball `B(0,ρ)`, and any
two points `x, y` of `W = B(x₀, r)` are joined by the radial geodesic `expC x (s • Φ x y)`,
`Φ` being smooth on `W × W`. -/
structure UNData (M : LorentzMetric E) (x₀ : E) where
  ρ : ℝ
  ρ_pos : 0 < ρ
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ ρ
  dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ, ((1 : ℝ), (x, w)) ∈ M.flowDom
  inj : ∀ x ∈ Metric.ball x₀ ρ, InjOn (M.expC x) (Metric.ball (0 : E) ρ)
  dinj : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball (0 : E) ρ,
    Function.Injective (fderiv ℝ (M.expC x) w)
  Φ : E → E → E
  Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball (0 : E) ρ
  exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × E => Φ q.1 q.2)
    (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)

theorem hasFDerivAt_expC_pair {q : E × E} (hq : ((1 : ℝ), q) ∈ M.flowDom) :
    HasFDerivAt (fun q : E × E => M.expC q.1 q.2) (fderiv ℝ (fun q : E × E => M.expC q.1 q.2) q) q :=
  ((contDiffAt_expC hq).differentiableAt (by simp)).hasFDerivAt

/-- The partial derivative in `w` of `(x,w) ↦ expC x w`. -/
theorem fderiv_expC_pair_inr {q : E × E} (hq : ((1 : ℝ), q) ∈ M.flowDom) (η : E) :
    fderiv ℝ (fun q : E × E => M.expC q.1 q.2) q (0, η) = fderiv ℝ (M.expC q.1) q.2 η := by
  have h := (hasFDerivAt_expC_pair hq).comp q.2 ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) q.2))
  have h2 := differentiableAt_expC_right (M := M) (x := q.1) (w := q.2) hq
  rw [h2.hasFDerivAt.unique h]
  simp

theorem fderiv_expC_zero_pair {x₀ : E} (hx₀ : x₀ ∈ M.U) :
    fderiv ℝ (fun q : E × E => M.expC q.1 q.2) (x₀, 0) =
      ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
  have hq := (flowDom_one_zero hx₀).1
  have hG := hasFDerivAt_expC_pair hq
  set D := fderiv ℝ (fun q : E × E => M.expC q.1 q.2) (x₀, 0)
  -- along the first factor `G (x, 0) = x`
  have h1 : ∀ ξ, D (ξ, 0) = ξ := by
    intro ξ
    have hc := hG.comp x₀ ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x₀))
    have hev : (fun x => M.expC (x, (0 : E)).1 (x, (0 : E)).2) =ᶠ[𝓝 x₀] id :=
      Filter.mem_of_superset (M.isOpen_U.mem_nhds hx₀) fun x hx => expC_zero hx
    have hid := (hasFDerivAt_id (𝕜 := ℝ) x₀).congr_of_eventuallyEq hev
    have := congrArg (fun L : E →L[ℝ] E => L ξ) (hc.unique hid)
    simpa using this
  have h2 : ∀ η, D (0, η) = η := fun η => by
    rw [fderiv_expC_pair_inr hq]; exact fderiv_expC_zero hx₀ η
  refine ContinuousLinearMap.ext fun ⟨ξ, η⟩ => ?_
  have : ((ξ, η) : E × E) = (ξ, 0) + (0, η) := by simp
  rw [this, map_add, h1, h2]
  simp

/-- The linear equivalence `(ξ, η) ↦ (ξ, ξ + η)`. -/
noncomputable def shearL : (E × E) ≃L[ℝ] (E × E) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E))
    ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E))
    (fun q => by simp) (fun q => by simp)

theorem exists_UNData {x₀ : E} (hx₀ : x₀ ∈ M.U) : Nonempty (UNData M x₀) := by
  classical
  set F₀ : E × E → E × E := fun q => (q.1, M.expC q.1 q.2)
  have hq₀ := (flowDom_one_zero hx₀).1
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) F₀ (x₀, 0) := contDiffAt_fst.prodMk (contDiffAt_expC hq₀)
  have hderiv : ∀ q, ((1 : ℝ), q) ∈ M.flowDom →
      HasFDerivAt F₀ ((ContinuousLinearMap.fst ℝ E E).prod
        (fderiv ℝ (fun q : E × E => M.expC q.1 q.2) q)) q := fun q hq =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_expC_pair hq)
  have hL : HasFDerivAt F₀ ((shearL : (E × E) ≃L[ℝ] (E × E)) : E × E →L[ℝ] E × E) (x₀, 0) := by
    have := hderiv _ hq₀
    rw [fderiv_expC_zero_pair hx₀] at this
    exact this
  set Ψ := hc.toOpenPartialHomeomorph F₀ hL (by simp)
  have hΨc : (Ψ : E × E → E × E) = F₀ := rfl
  -- the region where the differential of `F₀` is invertible
  have hinv : ∀ᶠ q in 𝓝 ((x₀, 0) : E × E),
      fderiv ℝ F₀ q ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
        ((E × E) ≃L[ℝ] (E × E)) → (E × E →L[ℝ] E × E)) := by
    have hcont : ContinuousAt (fderiv ℝ F₀) (x₀, 0) :=
      (hc.fderiv_right (m := 0) (by simp)).continuousAt
    have hmem : fderiv ℝ F₀ (x₀, 0) ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
        ((E × E) ≃L[ℝ] (E × E)) → (E × E →L[ℝ] E × E)) := ⟨shearL, hL.fderiv.symm⟩
    exact hcont.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  have hall : ∀ᶠ q in 𝓝 ((x₀, 0) : E × E), q ∈ Ψ.source ∧ ((1 : ℝ), q) ∈ M.flowDom ∧
      fderiv ℝ F₀ q ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
        ((E × E) ≃L[ℝ] (E × E)) → (E × E →L[ℝ] E × E)) :=
    Filter.Eventually.and (Ψ.open_source.mem_nhds (hc.mem_toOpenPartialHomeomorph_source hL
      (by simp))) ((expC_nhds hx₀).and hinv)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  set Ψ' := Ψ.restrOpen (Metric.ball ((x₀, 0) : E × E) ρ) Metric.isOpen_ball
  have hsrc : Ψ'.source = Metric.ball ((x₀, 0) : E × E) ρ := by
    simp only [Ψ', OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 fun q hq => (hball q hq).1
  have hΨ'c : (Ψ' : E × E → E × E) = F₀ := rfl
  have htgt : F₀ (x₀, 0) ∈ Ψ'.target := by
    rw [← hΨ'c]; exact Ψ'.map_source (by rw [hsrc]; exact Metric.mem_ball_self hρ)
  have hF₀ : F₀ (x₀, 0) = (x₀, x₀) := by simp [F₀, expC_zero hx₀]
  rw [hF₀] at htgt
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.isOpen_iff.1 Ψ'.open_target _ htgt
  set r := min r₁ ρ
  have hr : 0 < r := lt_min hr₁ hρ
  have hWW : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, (x, y) ∈ Ψ'.target := by
    intro x hx y hy
    apply hr₁b
    rw [← ball_prod_same]
    exact ⟨Metric.ball_subset_ball (min_le_left _ _) hx,
      Metric.ball_subset_ball (min_le_left _ _) hy⟩
  have hprod : ∀ x w, (x, w) ∈ Metric.ball ((x₀, 0) : E × E) ρ ↔
      x ∈ Metric.ball x₀ ρ ∧ w ∈ Metric.ball (0 : E) ρ := fun x w => by
    rw [← ball_prod_same]; rfl
  have hsymm_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      Ψ'.symm (x, y) ∈ Metric.ball ((x₀, 0) : E × E) ρ := fun x hx y hy => by
    rw [← hsrc]; exact Ψ'.map_target (hWW x hx y hy)
  have hsymm_eq : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      F₀ (Ψ'.symm (x, y)) = (x, y) := fun x hx y hy => by
    rw [← hΨ'c]; exact Ψ'.right_inv (hWW x hx y hy)
  have hfst : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, (Ψ'.symm (x, y)).1 = x :=
    fun x hx y hy => congrArg Prod.fst (hsymm_eq x hx y hy)
  refine ⟨⟨ρ, hρ, r, hr, min_le_right _ _,
    fun x hx w hw => (hball (x, w) ((hprod x w).2 ⟨hx, hw⟩)).2.1, ?_, ?_,
    fun x y => (Ψ'.symm (x, y)).2, fun x hx y hy => ((hprod _ _).1 (hsymm_mem x hx y hy)).2,
    ?_, ?_⟩⟩
  · intro x hx w₁ hw₁ w₂ hw₂ heq
    have h1 : (x, w₁) ∈ Ψ'.source := by rw [hsrc]; exact (hprod x w₁).2 ⟨hx, hw₁⟩
    have h2 : (x, w₂) ∈ Ψ'.source := by rw [hsrc]; exact (hprod x w₂).2 ⟨hx, hw₂⟩
    have := Ψ'.injOn h1 h2 (by rw [hΨ'c]; simp [F₀, heq])
    exact congrArg Prod.snd this
  · intro x hx w hw η₁ η₂ heq
    have hq : (x, w) ∈ Metric.ball ((x₀, 0) : E × E) ρ := (hprod x w).2 ⟨hx, hw⟩
    obtain ⟨-, hfl, L, hLq⟩ := hball _ hq
    have hLeq : (L : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod
        (fderiv ℝ (fun q : E × E => M.expC q.1 q.2) (x, w)) := hLq.trans (hderiv _ hfl).fderiv
    have hinj := L.injective
    have h1 : (L : E × E →L[ℝ] E × E) (0, η₁) = (L : E × E →L[ℝ] E × E) (0, η₂) := by
      rw [hLeq]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst']
      rw [fderiv_expC_pair_inr hfl, fderiv_expC_pair_inr hfl]
      exact congrArg _ heq
    have := hinj h1
    exact congrArg Prod.snd this
  · intro x hx y hy
    have := congrArg Prod.snd (hsymm_eq x hx y hy)
    simp only [F₀] at this
    rw [hfst x hx y hy] at this
    exact this
  · intro q hq
    have hq' : q ∈ Ψ'.target := hWW q.1 hq.1 q.2 hq.2
    have hmem := hsymm_mem q.1 hq.1 q.2 hq.2
    obtain ⟨-, hfl, L, hLq⟩ := hball _ hmem
    have hd : HasFDerivAt F₀ (L : E × E →L[ℝ] E × E) (Ψ'.symm q) := by
      rw [hLq.trans (hderiv _ hfl).fderiv]; exact hderiv _ hfl
    have hcs : ContDiffAt ℝ (⊤ : ℕ∞) Ψ'.symm q := by
      refine Ψ'.contDiffAt_symm hq' (f₀' := L) hd ?_
      exact contDiffAt_fst.prodMk (contDiffAt_expC hfl)
    exact (contDiffAt_snd.comp q hcs).contDiffWithinAt

end LorentzMetric

end SingularityLab.Geometry
