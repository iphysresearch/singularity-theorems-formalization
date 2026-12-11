import SingularityLab.Geometry.Curve
import SingularityLab.Analysis.Partial

/-!
# SG-02 B: Jacobi fields and geodesic variations

* `IsJacobiField γ J I`: `D_t² J + R(J, γ') γ' = 0` on `I`, with `D_t = covD γ` built from the same
  Levi-Civita `Γ` and `R = riem` (frozen convention `R(X,Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y]Z`).
* `IsGeodesicVariation F O`: a `C³` two-parameter map `F(s,t)` on an open `O ⊆ ℝ²` all of whose
  `t`-slices satisfy the geodesic equation (`C³` is used to commute third partial derivatives; with
  the smooth metric of this development this is the natural smooth-version hypothesis, stronger than
  the `C²` setting of Hawking–Penrose).
* **`IsGeodesicVariation.jacobi`**: the variation field `J(t) = ∂_s F(0,t)` of a geodesic variation
  is a Jacobi field along `γ(t) = F(0,t)` — the Jacobi equation is *derived* (commuting third
  partials, differentiated geodesic equation, torsion freeness), not assumed.
* `covD_variation_symm`: `D_t ∂_s F = D_s ∂_t F` (used for submanifold boundary conditions).
* `exists_jacobi`: solutions of the Jacobi equation with arbitrary initial data
  `(J(t₀), D_t J(t₀))` exist on compact subintervals (linear ODE on `E × E`).  This is an existence
  statement for the equation; it is **not** claimed that every such solution is the variation field
  of an explicitly constructed geodesic variation (that converse needs smooth dependence of geodesics
  on initial data, not formalised here).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- Jacobi fields along `γ` on `I`. -/
def IsJacobiField (γ J : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ (M.covD γ J) t ∧
    M.covD γ (M.covD γ J) t + M.riem (γ t) (J t) (deriv γ t) (deriv γ t) = 0

/-- A geodesic variation: every `t`-slice of the `C³` map `F` satisfies the geodesic equation. -/
structure IsGeodesicVariation (F : ℝ × ℝ → E) (O : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q
  mem_U : ∀ q ∈ O, F q ∈ M.U
  geodesic : ∀ q ∈ O, HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
    (-M.Γ (F q) (deriv (fun τ' => F (q.1, τ')) q.2) (deriv (fun τ' => F (q.1, τ')) q.2)) q.2

variable {M}

namespace IsGeodesicVariation

variable {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)} (hF : M.IsGeodesicVariation F O)
include hF

theorem differentiableAt {q : ℝ × ℝ} (hq : q ∈ O) : DifferentiableAt ℝ F q :=
  (hF.contDiffAt q hq).differentiableAt (by norm_num)

theorem differentiableAt_fderiv {q : ℝ × ℝ} (hq : q ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ F) q :=
  ((hF.contDiffAt q hq).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)

theorem differentiableAt_fderiv2 {q : ℝ × ℝ} (hq : q ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q :=
  (((hF.contDiffAt q hq).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)

/-- The slice `τ ↦ (s,τ)` stays in `O` near a point of `O`. -/
theorem eventually_mem_snd {s t : ℝ} (h : (s, t) ∈ O) : ∀ᶠ τ in 𝓝 t, (s, τ) ∈ O :=
  ((continuous_const.prodMk continuous_id).continuousAt (x := t)).preimage_mem_nhds
    (hF.isOpen.mem_nhds h)

theorem eventually_mem_fst {s t : ℝ} (h : (s, t) ∈ O) : ∀ᶠ σ in 𝓝 s, (σ, t) ∈ O :=
  ((continuous_id.prodMk continuous_const).continuousAt (x := s)).preimage_mem_nhds
    (hF.isOpen.mem_nhds h)

/-- Slice derivative in `t` is the partial derivative `∂_t F`. -/
theorem deriv_snd {s t : ℝ} (h : (s, t) ∈ O) :
    deriv (fun τ => F (s, τ)) t = fderiv ℝ F (s, t) (0, 1) :=
  (hasDerivAt_slice_snd (hF.differentiableAt h)).deriv

theorem deriv_fst {s t : ℝ} (h : (s, t) ∈ O) :
    deriv (fun σ => F (σ, t)) s = fderiv ℝ F (s, t) (1, 0) :=
  (hasDerivAt_slice_fst (hF.differentiableAt h)).deriv

/-- The geodesic equation in partial-derivative form: `∂_t² F = −Γ(F)(∂_t F, ∂_t F)`. -/
theorem geodesic_fderiv {s t : ℝ} (h : (s, t) ∈ O) :
    fderiv ℝ (fderiv ℝ F) (s, t) (0, 1) (0, 1) =
      -M.Γ (F (s, t)) (fderiv ℝ F (s, t) (0, 1)) (fderiv ℝ F (s, t) (0, 1)) := by
  have hev : (fun τ => deriv (fun τ' => F (s, τ')) τ) =ᶠ[𝓝 t]
      (fun τ => fderiv ℝ F (s, τ) (0, 1)) :=
    (hF.eventually_mem_snd h).mono fun τ hτ => hF.deriv_snd hτ
  have h1 := (hF.geodesic (s, t) h).congr_of_eventuallyEq hev.symm
  rw [hF.deriv_snd h] at h1
  have h2 := hasDerivAt_slice_snd (G := fun r => fderiv ℝ F r (0, 1)) (s := s) (t := t)
    (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv h) _)
  rw [fderiv_fderiv_apply (hF.differentiableAt_fderiv h)] at h2
  exact h2.unique h1

/-- **Geodesic variations produce Jacobi fields.**  With `γ t = F(0,t)` and
`J t = ∂_s F(0,t)` (the variation field), `D_t² J + R(J,γ')γ' = 0` wherever `(0,t) ∈ O`. -/
theorem jacobi {t : ℝ} (ht : ((0 : ℝ), t) ∈ O) :
    DifferentiableAt ℝ (fun τ => deriv (fun σ => F (σ, τ)) 0) t ∧
    DifferentiableAt ℝ (M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0)) t ∧
    M.covD (fun τ => F (0, τ))
        (M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0)) t +
      M.riem (F (0, t)) (deriv (fun σ => F (σ, t)) 0) (deriv (fun τ => F (0, τ)) t)
        (deriv (fun τ => F (0, τ)) t) = 0 := by
  set p : ℝ × ℝ := (0, t)
  set e₁ : ℝ × ℝ := (1, 0)
  set e₂ : ℝ × ℝ := (0, 1)
  set D := fderiv ℝ F
  set H := fderiv ℝ (fderiv ℝ F)
  set K3 := fderiv ℝ (fderiv ℝ (fderiv ℝ F))
  set γ : ℝ → E := fun τ => F (0, τ)
  set J : ℝ → E := fun τ => deriv (fun σ => F (σ, τ)) 0
  have hFp := hF.contDiffAt p ht
  have hUp := hF.mem_U p ht
  have hΓd := M.differentiableAt_Γ hUp
  -- eventual descriptions along the slice `s = 0`
  have hevO := hF.eventually_mem_snd ht
  have hJ_ev : J =ᶠ[𝓝 t] fun τ => D (0, τ) e₁ := hevO.mono fun τ hτ => hF.deriv_fst hτ
  have hγ'_ev : deriv γ =ᶠ[𝓝 t] fun τ => D (0, τ) e₂ := hevO.mono fun τ hτ => hF.deriv_snd hτ
  -- one-variable derivatives in `t`
  have dF_t : HasDerivAt γ (D p e₂) t := hasDerivAt_slice_snd (hF.differentiableAt ht)
  have dD1_t : HasDerivAt (fun τ => D (0, τ) e₁) (H p e₂ e₁) t := by
    have h := hasDerivAt_slice_snd (G := fun r => D r e₁) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dD2_t : HasDerivAt (fun τ => D (0, τ) e₂) (H p e₂ e₂) t := by
    have h := hasDerivAt_slice_snd (G := fun r => D r e₂) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dH21_t : HasDerivAt (fun τ => H (0, τ) e₂ e₁) (K3 p e₂ e₂ e₁) t := by
    have h := hasDerivAt_slice_snd (G := fun r => H r e₂ e₁) (s := 0) (t := t)
      (differentiableAt_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht) _ _)
    rwa [fderiv_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht)] at h
  have dΓ_t : HasDerivAt (fun τ => M.Γ (F (0, τ))) (fderiv ℝ M.Γ (F p) (D p e₂)) t := by
    have h := hΓd.hasFDerivAt.comp_hasDerivAt t dF_t
    exact h
  -- one-variable derivatives in `s`
  have dF_s : HasDerivAt (fun σ => F (σ, t)) (D p e₁) 0 :=
    hasDerivAt_slice_fst (hF.differentiableAt ht)
  have dD2_s : HasDerivAt (fun σ => D (σ, t) e₂) (H p e₁ e₂) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => D r e₂) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have dH22_s : HasDerivAt (fun σ => H (σ, t) e₂ e₂) (K3 p e₁ e₂ e₂) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => H r e₂ e₂) (s := 0) (t := t)
      (differentiableAt_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht) _ _)
    rwa [fderiv_fderiv_fderiv_apply (hF.differentiableAt_fderiv2 ht)] at h
  have dΓ_s : HasDerivAt (fun σ => M.Γ (F (σ, t))) (fderiv ℝ M.Γ (F p) (D p e₁)) 0 := by
    have h := hΓd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dF_s
    exact h
  -- (∗) differentiate the geodesic equation in `s`
  have hzero : (fun σ => H (σ, t) e₂ e₂ + M.Γ (F (σ, t)) (D (σ, t) e₂) (D (σ, t) e₂))
      =ᶠ[𝓝 0] fun _ => 0 :=
    (hF.eventually_mem_fst ht).mono fun σ hσ => by
      simp only [H, D, e₂, hF.geodesic_fderiv hσ, neg_add_cancel]
  have hstar := (dH22_s.add ((dΓ_s.clm_apply dD2_s).clm_apply dD2_s)).congr_of_eventuallyEq
    hzero.symm |>.unique (hasDerivAt_const (0 : ℝ) (0 : E))
  simp only [_root_.add_apply] at hstar
  -- symmetries of mixed partials
  have hH12 : H p e₁ e₂ = H p e₂ e₁ := fderiv_fderiv_symm hFp (by norm_num) _ _
  have hK : K3 p e₂ e₂ e₁ = K3 p e₁ e₂ e₂ := by
    rw [fderiv3_symm₂₃ hFp, fderiv3_symm₁₂ hFp]
  have hgeo : H p e₂ e₂ = -M.Γ (F p) (D p e₂) (D p e₂) := hF.geodesic_fderiv ht
  -- `D_t J` near `t`
  have hcovJ_ev : M.covD γ J =ᶠ[𝓝 t]
      fun τ => H (0, τ) e₂ e₁ + M.Γ (F (0, τ)) (D (0, τ) e₂) (D (0, τ) e₁) := by
    filter_upwards [hevO, hJ_ev, hγ'_ev] with τ hτ hJτ hγτ
    have hJd : deriv J τ = H (0, τ) e₂ e₁ := by
      have hJ_ev' : J =ᶠ[𝓝 τ] fun τ' => D (0, τ') e₁ :=
        (hF.eventually_mem_snd hτ).mono fun τ' hτ' => hF.deriv_fst hτ'
      rw [hJ_ev'.deriv_eq]
      have h := hasDerivAt_slice_snd (G := fun r => D r e₁) (s := 0) (t := τ)
        (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv hτ) _)
      rw [fderiv_fderiv_apply (hF.differentiableAt_fderiv hτ)] at h
      exact h.deriv
    simp only [covD, hJd, hJτ, hγτ, γ]
  have dcovJ : HasDerivAt (M.covD γ J)
      (K3 p e₂ e₂ e₁ + ((fderiv ℝ M.Γ (F p) (D p e₂) (D p e₂) + M.Γ (F p) (H p e₂ e₂))
        (D p e₁) + M.Γ (F p) (D p e₂) (H p e₂ e₁))) t := by
    have h := dH21_t.add ((dΓ_t.clm_apply dD2_t).clm_apply dD1_t)
    exact h.congr_of_eventuallyEq hcovJ_ev
  have hJd : HasDerivAt J (H p e₂ e₁) t := dD1_t.congr_of_eventuallyEq hJ_ev
  refine ⟨hJd.differentiableAt, dcovJ.differentiableAt, ?_⟩
  have hJt : J t = D p e₁ := hJ_ev.self_of_nhds
  have hγt : deriv γ t = D p e₂ := hγ'_ev.self_of_nhds
  have hcovJt : M.covD γ J t = H p e₂ e₁ + M.Γ (F p) (D p e₂) (D p e₁) :=
    hcovJ_ev.self_of_nhds
  have hJ0 : deriv (fun σ => F (σ, t)) 0 = D p e₁ := hJt
  rw [show M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t + M.Γ (γ t) (deriv γ t)
      (M.covD γ J t) from rfl, dcovJ.deriv, hcovJt, hγt, hJ0]
  have hpe : ((0 : ℝ), t) = p := rfl
  rw [hpe] at hstar
  rw [show γ t = F p from rfl, hK, hgeo]
  rw [hH12] at hstar
  set x := F p
  set T := D p e₂
  set Jv := D p e₁
  set J' := H p e₂ e₁
  have s1 := M.Γ_symm hUp J' T
  have s2 : M.Γ x T (M.Γ x T Jv) = M.Γ x T (M.Γ x Jv T) := by rw [M.Γ_symm hUp T Jv]
  have s3 := M.Γ_symm hUp (M.Γ x T T) Jv
  have s4 := M.DΓ_symm hUp T T Jv
  simp only [riem, map_neg, neg_apply, map_add, _root_.add_apply]
  linear_combination (norm := module) hstar - s1 + s4 - s3 + s2

/-- **`D_t ∂_s F = D_s ∂_t F`** at `s = 0`: the covariant `t`-derivative of the variation field
equals the covariant `s`-derivative (along `σ ↦ F(σ,t)`) of the tangent field `∂_t F`. -/
theorem covD_variation_symm {t : ℝ} (ht : ((0 : ℝ), t) ∈ O) :
    M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0) t =
      M.covD (fun σ => F (σ, t)) (fun σ => deriv (fun τ => F (σ, τ)) t) 0 := by
  have hFp := hF.contDiffAt _ ht
  have hUp := hF.mem_U _ ht
  have hJ_ev : (fun τ => deriv (fun σ => F (σ, τ)) 0) =ᶠ[𝓝 t]
      fun τ => fderiv ℝ F (0, τ) (1, 0) :=
    (hF.eventually_mem_snd ht).mono fun τ hτ => hF.deriv_fst hτ
  have hN_ev : (fun σ => deriv (fun τ => F (σ, τ)) t) =ᶠ[𝓝 0]
      fun σ => fderiv ℝ F (σ, t) (0, 1) :=
    (hF.eventually_mem_fst ht).mono fun σ hσ => hF.deriv_snd hσ
  have d1 : HasDerivAt (fun τ => fderiv ℝ F (0, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (0, t) (0, 1) (1, 0)) t := by
    have h := hasDerivAt_slice_snd (G := fun r => fderiv ℝ F r (1, 0)) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  have d2 : HasDerivAt (fun σ => fderiv ℝ F (σ, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (0, t) (1, 0) (0, 1)) 0 := by
    have h := hasDerivAt_slice_fst (G := fun r => fderiv ℝ F r (0, 1)) (s := 0) (t := t)
      (differentiableAt_fderiv_apply (hF.differentiableAt_fderiv ht) _)
    rwa [fderiv_fderiv_apply (hF.differentiableAt_fderiv ht)] at h
  simp only [covD]
  rw [hJ_ev.deriv_eq, hN_ev.deriv_eq, d1.deriv, d2.deriv, hF.deriv_snd ht, hF.deriv_fst ht,
    fderiv_fderiv_symm hFp (by norm_num) (0, 1) (1, 0), M.Γ_symm hUp]

/-- The variation field is a Jacobi field along the central geodesic on `{t | (0,t) ∈ O}`. -/
theorem isJacobiField :
    M.IsJacobiField (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0)
      {t | ((0 : ℝ), t) ∈ O} := fun _ ht => hF.jacobi ht

end IsGeodesicVariation

variable (M)

theorem continuousAt_fderiv_Γ {x : E} (hx : x ∈ M.U) : ContinuousAt (fderiv ℝ M.Γ) x :=
  ((M.contDiffAt_Γ hx).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).continuousAt

/-- Continuity of the curvature along continuous data. -/
theorem continuousAt_riem_along {x u v w : ℝ → E} {t : ℝ} (hx : x t ∈ M.U)
    (hxc : ContinuousAt x t) (hu : ContinuousAt u t) (hv : ContinuousAt v t)
    (hw : ContinuousAt w t) :
    ContinuousAt (fun s => M.riem (x s) (u s) (v s) (w s)) t := by
  have hD : ContinuousAt (fun s => fderiv ℝ M.Γ (x s)) t :=
    (M.continuousAt_fderiv_Γ hx).comp hxc
  have hG : ContinuousAt (fun s => M.Γ (x s)) t :=
    (M.differentiableAt_Γ hx).continuousAt.comp hxc
  simp only [riem]
  exact ((((hD.clm_apply hu).clm_apply hv).clm_apply hw).sub
    (((hD.clm_apply hv).clm_apply hu).clm_apply hw)).add
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hv).clm_apply hw)) |>.sub
      ((hG.clm_apply hv).clm_apply ((hG.clm_apply hu).clm_apply hw))

/-- `u ↦ R(u,v)w` as a continuous linear map (finite dimension). -/
noncomputable def riemL (x v w : E) : E →L[ℝ] E := LinearMap.toContinuousLinearMap (M.riemOp x v w)

@[simp] theorem riemL_apply (x v w u : E) : M.riemL x v w u = M.riem x u v w := rfl

/-- **Existence of Jacobi fields** with prescribed `J(t₀)` and `D_t J(t₀)` on a compact
subinterval `[c,d]` of a geodesic's interval. -/
theorem exists_jacobi {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (j p : E) :
    ∃ J : ℝ → E, J t₀ = j ∧ M.covD γ J t₀ = p ∧ M.IsJacobiField γ J (Icc c d) := by
  -- enlarge `[c,d]` inside the open interval `I`
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 h.isOpen d hd
  have hc' : c - ε₁ / 2 ∈ I := h₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hd' : d + ε₂ / 2 ∈ I := h₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  set G : ℝ → E →L[ℝ] E := fun t => M.Γ (γ t) (deriv γ t)
  set R : ℝ → E →L[ℝ] E := fun t => M.riemL (γ t) (deriv γ t) (deriv γ t)
  set A : ℝ → (E × E) →L[ℝ] (E × E) := fun t =>
    (ContinuousLinearMap.snd ℝ E E - G t ∘L ContinuousLinearMap.fst ℝ E E).prod
      (-(R t ∘L ContinuousLinearMap.fst ℝ E E) - G t ∘L ContinuousLinearMap.snd ℝ E E)
  have hA_apply : ∀ t (q : E × E), A t q =
      (q.2 - M.Γ (γ t) (deriv γ t) q.1, -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) -
        M.Γ (γ t) (deriv γ t) q.2) := by
    intro t q; rfl
  have hAc : ContinuousOn A I := by
    rw [continuousOn_clm_apply]
    intro q t ht
    have hγc : ContinuousAt γ t := (h.hasDerivAt t ht).continuousAt
    have hTc : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
    have hG : ContinuousAt (fun s => M.Γ (γ s)) t :=
      (M.differentiableAt_Γ (h.mem_U t ht)).continuousAt.comp hγc
    simp only [hA_apply]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
    · exact continuousAt_const.sub ((hG.clm_apply hTc).clm_apply continuousAt_const)
    · exact (M.continuousAt_riem_along (h.mem_U t ht) hγc continuousAt_const hTc hTc).neg.sub
        ((hG.clm_apply hTc).clm_apply continuousAt_const)
  obtain ⟨α, hα0, hα⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hAc hc' hd'
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (j, p)
  set J : ℝ → E := fun t => (α t).1
  set P : ℝ → E := fun t => (α t).2
  have hJd : ∀ t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2),
      HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t := fun t ht => by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
    rw [hA_apply] at h1
    exact h1
  have hPd : ∀ t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2),
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) -
        M.Γ (γ t) (deriv γ t) (P t)) t := fun t ht => by
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
    rw [hA_apply] at h1
    exact h1
  have hcovJ : ∀ t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2), M.covD γ J t = P t := fun t ht => by
    simp [covD, (hJd t ht).deriv]
  have hsub : ∀ t ∈ Icc c d, Icc (c - ε₁ / 2) (d + ε₂ / 2) ∈ 𝓝 t := fun t ht =>
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have ht₀' : t₀ ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) :=
    ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  refine ⟨J, by simp [J, hα0], by rw [hcovJ t₀ ht₀']; simp [P, hα0], fun t ht => ?_⟩
  have ht' : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hev : M.covD γ J =ᶠ[𝓝 t] P := Filter.mem_of_superset (hsub t ht) hcovJ
  refine ⟨(hJd t ht').differentiableAt, ((hPd t ht').congr_of_eventuallyEq hev).differentiableAt,
    ?_⟩
  simp only [covD] at hev ⊢
  rw [hev.deriv_eq, (hPd t ht').deriv, show deriv J t + M.Γ (γ t) (deriv γ t) (J t) = P t from
    by rw [(hJd t ht').deriv]; abel]
  abel

end LorentzMetric

end SingularityLab.Geometry
