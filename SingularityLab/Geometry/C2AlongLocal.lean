import SingularityLab.Geometry.C2AlongDefs
import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic
import SingularityLab.Geometry.C2Chart
import SingularityLab.Analysis.LinearODE
import SingularityLab.Geometry.AlongODE

/-!
# SG-20 (chart level): curvature algebra and linear transport ODEs of an actual `C²` metric

For an arbitrary `M : LorentzMetricC2 E` (only `g ∈ C²`, hence `Γ ∈ C¹`, `riem` continuous):

* curvature algebra of the same constructed `riem`: `riem_antisymm`, `riem_self`, `DΓ_symm`,
  `bianchi`, `compat_deriv` (differentiated metric compatibility: one derivative of `Dg`, i.e. the
  second derivative of `g`, symmetric since `g` is `C²`), `g_riem_antisymm`, `riem_pair`.
  No second derivative of `Γ` and no derivative of `riem` is used.
* continuity of `riem` along continuous data, `riemL`;
* the true first-order Jacobi system (`jacobiSys`) with continuous coefficients, its
  identification with Jacobi fields (`IsJacobiField.hasDerivAt_sys`, `isJacobiField_of_sys`), local
  uniqueness (`IsJacobiField.eventuallyEq`), linear combinations;
* chart-local parallel transport and Jacobi existence on compact subintervals via the continuous
  coefficient linear ODE `Analysis.exists_linearODE` (no differentiability of the coefficients).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-! ### Curvature algebra -/

theorem riem_antisymm (u v w : E) : M.riem x u v w = -M.riem x v u w := by
  simp only [riem]
  abel

theorem riem_self (u w : E) : M.riem x u u w = 0 := by
  simp only [riem]
  abel

/-- `DΓ` is symmetric in its last two slots. -/
theorem DΓ_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.Γ x z u v = fderiv ℝ M.Γ x z v u := by
  have h : (fun y => M.Γ y u v) =ᶠ[𝓝 x] (fun y => M.Γ y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.Γ_symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_Γ hx), fderiv_apply₂ (M.differentiableAt_Γ hx)] at h2

/-- **First Bianchi identity** for the actual `C²` curvature. -/
theorem bianchi (hx : x ∈ M.U) (u v w : E) :
    M.riem x u v w + M.riem x v w u + M.riem x w u v = 0 := by
  simp only [riem]
  rw [M.DΓ_symm hx v w u, M.DΓ_symm hx w v u, M.DΓ_symm hx u w v, M.Γ_symm hx w u,
    M.Γ_symm hx v u, M.Γ_symm hx w v]
  abel

/-- Differentiated metric compatibility (uses `D²g`, which exists since `g` is `C²`). -/
theorem compat_deriv (hx : x ∈ M.U) (e a b c : E) :
    fderiv ℝ (fderiv ℝ M.g) x e a b c =
      fderiv ℝ M.g x e (M.Γ x a b) c + M.g x (fderiv ℝ M.Γ x e a b) c +
        (fderiv ℝ M.g x e b (M.Γ x a c) + M.g x b (fderiv ℝ M.Γ x e a c)) := by
  have hg := M.differentiableAt_g hx
  have hg' := (M.contDiffAt_fderiv_g hx).differentiableAt (by simp)
  have hΓ := M.differentiableAt_Γ hx
  have dg := hasDerivAt_lineC3 hg e
  have dDg := hasDerivAt_lineC3 hg' e
  have dΓab := hasDerivAt_lineC3 (hΓ.clm_apply (differentiableAt_const a) |>.clm_apply
    (differentiableAt_const b)) e
  have dΓac := hasDerivAt_lineC3 (hΓ.clm_apply (differentiableAt_const a) |>.clm_apply
    (differentiableAt_const c)) e
  rw [fderiv_apply₂ hΓ] at dΓab dΓac
  have L1 := ((dDg.clm_apply (hasDerivAt_const (0 : ℝ) a)).clm_apply
    (hasDerivAt_const (0 : ℝ) b)).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have L2 := (dg.clm_apply dΓab).clm_apply (hasDerivAt_const (0 : ℝ) c)
  have L3 := (dg.clm_apply (hasDerivAt_const (0 : ℝ) b)).clm_apply dΓac
  have L := (L1.sub L2).sub L3
  have hzero : (fun s : ℝ => fderiv ℝ M.g (x + s • e) a b c -
      M.g (x + s • e) (M.Γ (x + s • e) a b) c - M.g (x + s • e) b (M.Γ (x + s • e) a c))
        =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • e) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hU : (fun s : ℝ => x + s • e) ⁻¹' M.U ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (by simpa using M.isOpen_U.mem_nhds hx)
    filter_upwards [hU] with s hs
    rw [M.compat hs]
    ring
  have h0 := L.congr_of_eventuallyEq hzero.symm
  have := h0.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp only [zero_smul, add_zero, map_zero, _root_.add_apply] at this
  linarith

/-- **Metric antisymmetry**: `g(R(u,v)w,z) + g(w,R(u,v)z) = 0`. -/
theorem g_riem_antisymm (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 := by
  have hsym : fderiv ℝ (fderiv ℝ M.g) x u v w z = fderiv ℝ (fderiv ℝ M.g) x v u w z := by
    rw [(M.contDiffAt_g hx).isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v]
  have cduv := M.compat_deriv hx u v w z
  have cdvu := M.compat_deriv hx v u w z
  have c1 := M.compat hx u (M.Γ x v w) z
  have c2 := M.compat hx u w (M.Γ x v z)
  have c3 := M.compat hx v (M.Γ x u w) z
  have c4 := M.compat hx v w (M.Γ x u z)
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  linear_combination (-1 : ℝ) * cduv + cdvu + hsym - c1 - c2 + c3 + c4

/-- **Pair symmetry** `g(R(u,v)w,z) = g(R(w,z)u,v)`. -/
theorem riem_pair (hx : x ∈ M.U) (u v w z : E) :
    M.g x (M.riem x u v w) z = M.g x (M.riem x w z u) v := by
  set R : E → E → E → E → ℝ := fun u v w z => M.g x (M.riem x u v w) z with hR
  have a1 : ∀ u v w z, R u v w z = -R v u w z := fun u v w z => by
    simp only [hR, M.riem_antisymm u v w, map_neg, _root_.neg_apply]
  have a2 : ∀ u v w z, R u v w z = -R u v z w := fun u v w z => by
    have h := M.g_riem_antisymm hx u v w z
    simp only [hR]
    rw [M.symm hx w] at h
    linarith
  have bi : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0 := fun u v w z => by
    have h := congrArg (fun y => M.g x y z) (M.bianchi hx u v w)
    simp only [map_add, _root_.add_apply, map_zero, _root_.zero_apply] at h
    simpa [hR] using h
  show R u v w z = R w z u v
  have b1 := bi u v w z
  have b2 := bi v w z u
  have b3 := bi w z u v
  have b4 := bi z u v w
  linarith [a1 v w u z, a1 w u v z, a1 z v w u, a1 w z v u, a1 z u w v, a1 u w z v,
    a1 u v z w, a1 v z u w, a2 v w z u, a2 w z v u, a2 z v w u, a2 z u w v, a2 u w z v,
    a2 w z u v, a2 u v z w, a2 v z u w, a2 u v w z, a1 u v w z, a2 z u v w, a2 w u v z,
    a1 v u w z, a2 v w u z, a1 z w u v]

/-- `g(T, R(v,T)T) = 0`. -/
theorem g_riem_tangent (hx : x ∈ M.U) (v T : E) : M.g x T (M.riem x v T T) = 0 := by
  have h := M.g_riem_antisymm hx v T T T
  rw [M.symm hx (M.riem x v T T)] at h
  linarith

/-- `R(Σ c_j v_j, T) T = Σ c_j R(v_j, T) T`. -/
theorem riem_sum (x T : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T := by
  have h := map_sum (M.riemOp x T T) (fun j => c j • v j) s
  simp only [riemOp_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := (M.riemOp x T T).map_smul (c j) (v j)
  simp only [riemOp_apply] at h2
  exact h2

/-! ### Continuity along curves -/

/-- Continuity of the curvature along continuous data. -/
theorem continuousAt_riem_along {x u v w : ℝ → E} {t : ℝ} (hx : x t ∈ M.U)
    (hxc : ContinuousAt x t) (hu : ContinuousAt u t) (hv : ContinuousAt v t)
    (hw : ContinuousAt w t) :
    ContinuousAt (fun s => M.riem (x s) (u s) (v s) (w s)) t := by
  have hD : ContinuousAt (fun s => fderiv ℝ M.Γ (x s)) t :=
    (M.continuousAt_fderiv_Γ hx).comp hxc
  have hG : ContinuousAt (fun s => M.Γ (x s)) t :=
    (M.continuousAt_Γ hx).comp hxc
  simp only [riem]
  exact ((((hD.clm_apply hu).clm_apply hv).clm_apply hw).sub
    (((hD.clm_apply hv).clm_apply hu).clm_apply hw)).add
      ((hG.clm_apply hu).clm_apply ((hG.clm_apply hv).clm_apply hw)) |>.sub
      ((hG.clm_apply hv).clm_apply ((hG.clm_apply hu).clm_apply hw))

/-- `u ↦ R(u,v)w` as a continuous linear map (finite dimension). -/
noncomputable def riemL (x v w : E) : E →L[ℝ] E := LinearMap.toContinuousLinearMap (M.riemOp x v w)

@[simp] theorem riemL_apply (x v w u : E) : M.riemL x v w u = M.riem x u v w := rfl

/-! ### The first-order Jacobi system -/

/-- The true first-order linear system of the Jacobi equation:
`(J, P) ↦ (P − Γ(γ)(γ',J), −R(J,γ')γ' − Γ(γ)(γ',P))`. -/
noncomputable def jacobiSys (γ : ℝ → E) (t : ℝ) : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.snd ℝ E E - M.Γ (γ t) (deriv γ t) ∘L ContinuousLinearMap.fst ℝ E E).prod
    (-(M.riemL (γ t) (deriv γ t) (deriv γ t) ∘L ContinuousLinearMap.fst ℝ E E) -
      M.Γ (γ t) (deriv γ t) ∘L ContinuousLinearMap.snd ℝ E E)

theorem jacobiSys_apply (γ : ℝ → E) (t : ℝ) (q : E × E) :
    M.jacobiSys γ t q = (q.2 - M.Γ (γ t) (deriv γ t) q.1,
      -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) q.2) := rfl

variable {M}

theorem continuousAt_jacobiSys {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) : ContinuousAt (M.jacobiSys γ) t := by
  rw [continuousAt_clm_apply]
  intro q
  have hγc : ContinuousAt γ t := (h.hasDerivAt t ht).continuousAt
  have hTc : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
  have hG : ContinuousAt (fun s => M.Γ (γ s)) t :=
    (M.continuousAt_Γ (h.mem_U t ht)).comp hγc
  simp only [jacobiSys_apply]
  refine ContinuousAt.prodMk ?_ ?_
  · exact continuousAt_const.sub ((hG.clm_apply hTc).clm_apply continuousAt_const)
  · exact (M.continuousAt_riem_along (h.mem_U t ht) hγc continuousAt_const hTc hTc).neg.sub
      ((hG.clm_apply hTc).clm_apply continuousAt_const)

/-- Coefficients of the Jacobi system are continuous on the geodesic's interval. -/
theorem continuousOn_jacobiSys_apply {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) (q : E × E) :
    ContinuousOn (fun t => (q.2 - M.Γ (γ t) (deriv γ t) q.1,
      -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) q.2)) I := fun _ ht =>
  (((continuousAt_clm_apply.1 (continuousAt_jacobiSys h ht)) q).congr
    (Filter.Eventually.of_forall fun s => M.jacobiSys_apply γ s q)).continuousWithinAt

/-- A Jacobi field solves the first-order system with `P = covD J`. -/
theorem IsJacobiField.hasDerivAt_sys {γ J : ℝ → E} {K : Set ℝ} (hJ : M.IsJacobiField γ J K)
    {t : ℝ} (ht : t ∈ K) :
    HasDerivAt J (M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt (M.covD γ J) (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) -
        M.Γ (γ t) (deriv γ t) (M.covD γ J t)) t := by
  obtain ⟨d1, d2, heq⟩ := hJ t ht
  have e1 : deriv J t = M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t) := by simp [covD]
  have e2 : deriv (M.covD γ J) t =
      -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (M.covD γ J t) := by
    have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
        M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
    rw [eq_neg_of_add_eq_zero_left heq] at this
    linear_combination (norm := module) -this
  exact ⟨e1 ▸ d1.hasDerivAt, e2 ▸ d2.hasDerivAt⟩

/-- A solution `(J, P)` of the first-order system on an open set: `covD J = P` and `J` is a Jacobi
field. -/
theorem isJacobiField_of_sys {γ J P : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : ∀ t ∈ K, HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (P t)) t) :
    (∀ t ∈ K, M.covD γ J t = P t) ∧ M.IsJacobiField γ J K := by
  have hcov : ∀ t ∈ K, M.covD γ J t = P t := fun t ht => by
    simp only [covD, (h t ht).1.deriv]; abel
  refine ⟨hcov, fun t ht => ?_⟩
  have hev : M.covD γ J =ᶠ[𝓝 t] P := Filter.mem_of_superset (hK.mem_nhds ht) hcov
  refine ⟨(h t ht).1.differentiableAt, ((h t ht).2.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
      M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
  rw [this, hev.deriv_eq, (h t ht).2.deriv, hev.self_of_nhds]
  abel

/-- **Local uniqueness of chart Jacobi fields** from `(J, D_tJ)` at one point. -/
theorem IsJacobiField.eventuallyEq {γ J₁ J₂ : ℝ → E} {I K : Set ℝ} (hγ : M.IsGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) (h₁ : M.IsJacobiField γ J₁ K) (h₂ : M.IsJacobiField γ J₂ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ K) (hJ : J₁ t₀ = J₂ t₀) (hP : M.covD γ J₁ t₀ = M.covD γ J₂ t₀) :
    J₁ =ᶠ[𝓝 t₀] J₂ := by
  have hsys : ∀ {J : ℝ → E}, M.IsJacobiField γ J K → ∀ t ∈ K,
      HasDerivAt (fun s => (J s, M.covD γ J s)) (M.jacobiSys γ t (J t, M.covD γ J t)) t := by
    intro J hJ t ht
    have h := hJ.hasDerivAt_sys ht
    exact h.1.prodMk h.2
  have ev : ∀ᶠ t in 𝓝 t₀, t ∈ K := hK.mem_nhds ht₀
  have hq := linear_eventuallyEq (continuousAt_jacobiSys hγ (hKI ht₀))
    (ev.mono fun t ht => hsys h₁ t ht) (ev.mono fun t ht => hsys h₂ t ht)
    (by rw [hJ, hP])
  exact hq.mono fun t ht => congrArg Prod.fst ht

/-- Jacobi fields only depend on the field on an open set. -/
theorem IsJacobiField.congr {γ J J' : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : M.IsJacobiField γ J K) (heq : EqOn J J' K) : M.IsJacobiField γ J' K := by
  intro t ht
  have hev : J =ᶠ[𝓝 t] J' := Filter.mem_of_superset (hK.mem_nhds ht) heq
  have hcov : M.covD γ J =ᶠ[𝓝 t] M.covD γ J' := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    exact covD_congr hs
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1.congr_of_eventuallyEq hev.symm, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr hcov, ← hev.self_of_nhds]
  exact h3

theorem IsJacobiField.mono {γ J : ℝ → E} {K K' : Set ℝ} (h : M.IsJacobiField γ J K)
    (hK : K' ⊆ K) : M.IsJacobiField γ J K' := fun t ht => h t (hK ht)

theorem covD_sum {γ : ℝ → E} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E) {t : ℝ}
    (hJ : ∀ j ∈ s, DifferentiableAt ℝ (J j) t) :
    M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • M.covD γ (J j) t := by
  have h : HasDerivAt (fun τ => ∑ j ∈ s, c j • J j τ) (∑ j ∈ s, c j • deriv (J j) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj).hasDerivAt.const_smul (c j)
  simp only [covD, h.deriv, map_sum, map_smul, smul_add, Finset.sum_add_distrib]

/-- **Linear combinations of Jacobi fields are Jacobi fields** (on an open set). -/
theorem IsJacobiField.sum {γ : ℝ → E} {S : Set ℝ} (hS : IsOpen S) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) {J : ι → ℝ → E} (hJ : ∀ j ∈ s, M.IsJacobiField γ (J j) S) :
    M.IsJacobiField γ (fun τ => ∑ j ∈ s, c j • J j τ) S := by
  intro t ht
  have hev : M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) =ᶠ[𝓝 t]
      fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ :=
    Filter.mem_of_superset (hS.mem_nhds ht) fun τ hτ =>
      covD_sum s c J fun j hj => (hJ j hj τ hτ).1
  have hd : HasDerivAt (fun τ => ∑ j ∈ s, c j • M.covD γ (J j) τ)
      (∑ j ∈ s, c j • deriv (M.covD γ (J j)) t) t :=
    HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).2.1.hasDerivAt.const_smul (c j)
  refine ⟨(HasDerivAt.fun_sum fun j hj => (hJ j hj t ht).1.hasDerivAt.const_smul (c j)).differentiableAt,
    (hd.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have h1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
      ∑ j ∈ s, c j • M.covD γ (M.covD γ (J j)) t := by
    have e1 : M.covD γ (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t =
        deriv (M.covD γ fun τ => ∑ j ∈ s, c j • J j τ) t +
          M.Γ (γ t) (deriv γ t) (M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t) := rfl
    have e2 : ∀ j, M.covD γ (M.covD γ (J j)) t =
        deriv (M.covD γ (J j)) t + M.Γ (γ t) (deriv γ t) (M.covD γ (J j) t) := fun j => rfl
    rw [e1, hev.deriv_eq, hd.deriv, hev.self_of_nhds]
    simp only [e2, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  rw [h1]
  have h2 : M.riem (γ t) (∑ j ∈ s, c j • J j t) (deriv γ t) (deriv γ t) =
      ∑ j ∈ s, c j • M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) := M.riem_sum _ _ s c _
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← smul_add, (hJ j hj t ht).2.2, smul_zero]

variable (M)

/-! ### Chart-local existence on compact subintervals -/

/-- **Parallel transport existence** (chart level, compact subinterval; continuous coefficients). -/
theorem exists_parallel {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (v : E) :
    ∃ V : ℝ → E, V t₀ = v ∧
      ∀ t ∈ Icc c d, HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t := by
  have hcont : ContinuousOn (fun t => -M.Γ (γ t) (deriv γ t)) I := by
    intro t ht
    have h1 : ContinuousAt (fun s => M.Γ (γ s)) t :=
      (M.continuousAt_Γ (h.mem_U t ht)).comp (h.hasDerivAt t ht).continuousAt
    have h2 : ContinuousAt (deriv γ) t := (h.hasDerivAt_deriv t ht).continuousAt
    exact (h1.clm_apply h2).neg.continuousWithinAt
  obtain ⟨V, hV0, hV⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hcont hc hd ht₀ v
  exact ⟨V, hV0, fun t ht => by simpa using hV t ht⟩

/-- **Jacobi existence** (chart level) with prescribed `J(t₀)`, `D_tJ(t₀)` on a compact
subinterval, from the true first-order system. -/
theorem exists_jacobi {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (j p : E) :
    ∃ J : ℝ → E, J t₀ = j ∧ M.covD γ J t₀ = p ∧ M.IsJacobiField γ J (Icc c d) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 h.isOpen d hd
  have hc' : c - ε₁ / 2 ∈ I := h₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hd' : d + ε₂ / 2 ∈ I := h₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hAc : ContinuousOn (M.jacobiSys γ) I := fun t ht =>
    (continuousAt_jacobiSys h ht).continuousWithinAt
  obtain ⟨α, hα0, hα⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hAc hc' hd'
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (j, p)
  set J : ℝ → E := fun t => (α t).1
  set P : ℝ → E := fun t => (α t).2
  set L : Set ℝ := Ioo (c - ε₁ / 2) (d + ε₂ / 2)
  have hsys : ∀ t ∈ L, HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (P t)) t := by
    intro t ht
    have ht' : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := Ioo_subset_Icc_self ht
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht')
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht')
    rw [jacobiSys_apply] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hcov, hJac⟩ := isJacobiField_of_sys isOpen_Ioo hsys
  have ht₀L : t₀ ∈ L := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  refine ⟨J, by simp [J, hα0], by rw [hcov t₀ ht₀L]; simp [P, hα0], hJac.mono fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- A parallel field (in the sense of `exists_parallel`) has `covD = 0`. -/
theorem covD_eq_zero_of_parallel {γ V : ℝ → E} {t : ℝ}
    (hV : HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t) : M.covD γ V t = 0 := by
  simp [covD, hV.deriv]

end LorentzMetricC2

end SingularityLab.Geometry
