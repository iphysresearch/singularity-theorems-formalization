import SingularityLab.Geometry.C2FlowDefs
import SingularityLab.Geometry.C2AlongLocal
import SingularityLab.Analysis.C1Flow

/-!
# SG-21 E: the actual local `C¹` phase flow of a `C²` chart metric and its first variation

For an arbitrary `M : LorentzMetricC2 E` (any finite-dimensional `E`), the actual spray
`G = M.geodesicField` is `C¹` on `W = M.phaseDom` (SG-17, only `Γ ∈ C¹`).

* `sprayDeriv`: `DG(x,v)(j,w) = (w, −DΓ(x)[j](v,v) − Γ(x)(w,v) − Γ(x)(v,w))` (actual derivative).
* `isGeodesic_of_spray`: the position of an actual spray solution is an actual geodesic and its
  velocity is the actual derivative.
* `exists_localPhaseFlow`: the common local `C¹` phase flow (from `Analysis.exists_c1_flow`
  applied to the actual spray) with uniqueness, geodesic positions, the actual initial-value
  derivative `initDeriv` and its variational equation.
* `variation_of_flow`: for every such flow and every `C¹` curve of data into `V`, the actual
  parameter derivatives `W = varPos`, `Z = varVel` satisfy `W′ = Z`,
  `Z′ = −DΓ[W](v,v) − Γ(Z,v) − Γ(v,Z)`, `D_tW = Z + Γ(v,W)` and the Jacobi equation (via the
  SG-20 first-order system `isJacobiField_of_sys`, using only `Γ`/`DΓ` symmetry), with data
  `(j, w + Γ(x₀)(v₀,j))`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem hasDerivAt_prod_fst {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).1) σ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

theorem hasDerivAt_prod_snd {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).2) σ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

theorem isOpen_phaseDom : IsOpen M.phaseDom := M.isOpen_U.prod isOpen_univ

/-- **The actual derivative of the spray.** -/
theorem sprayDeriv {x : E} (hx : x ∈ M.U) (v : E) :
    HasFDerivAt M.geodesicField (fderiv ℝ M.geodesicField (x, v)) (x, v) ∧
    ∀ j w : E, fderiv ℝ M.geodesicField (x, v) (j, w) =
      (w, -(fderiv ℝ M.Γ x j v v) - M.Γ x w v - M.Γ x v w) := by
  have hΓ0 := (M.differentiableAt_Γ hx).hasFDerivAt.comp (x, v)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
  have hΓ : HasFDerivAt (fun q : E × E => M.Γ q.1)
      ((fderiv ℝ M.Γ x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) := hΓ0
  have h1 := hΓ.clm_apply (hasFDerivAt_snd (p := (x, v)))
  have h2 := h1.clm_apply (hasFDerivAt_snd (p := (x, v)))
  have hG : HasFDerivAt M.geodesicField _ (x, v) := (hasFDerivAt_snd (p := (x, v))).prodMk h2.neg
  refine ⟨hG.differentiableAt.hasFDerivAt, fun j w => ?_⟩
  rw [hG.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [ContinuousLinearMap.prod_apply, neg_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
    abel

/-- The position of an actual spray solution is an actual geodesic, with velocity its derivative. -/
theorem isGeodesic_of_spray {σ : ℝ → E × E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIn : I.Nonempty) (hmem : ∀ t ∈ I, σ t ∈ M.phaseDom)
    (hσ : ∀ t ∈ I, HasDerivAt σ (M.geodesicField (σ t)) t) :
    M.IsGeodesic (fun t => (σ t).1) I ∧ ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun τ => (σ τ).1) (σ t).2 t := fun t ht =>
    hasDerivAt_prod_fst (hσ t ht)
  have hderiv : ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := fun t ht => (hd t ht).deriv
  refine ⟨⟨hI, hIc, hIn, fun t ht => (hmem t ht).1, fun t ht => by rw [hderiv t ht]; exact hd t ht,
    fun t ht => ?_⟩, hderiv⟩
  have hev : deriv (fun τ => (σ τ).1) =ᶠ[𝓝 t] fun τ => (σ τ).2 :=
    Filter.mem_of_superset (hI.mem_nhds ht) hderiv
  rw [hderiv t ht]
  exact (hasDerivAt_prod_snd (hσ t ht)).congr_of_eventuallyEq hev

/-- **The common local `C¹` phase flow** of the actual spray, with uniqueness, geodesic
positions, the actual initial-value derivative and its variational equation, and the joint
derivative. -/
theorem exists_localPhaseFlow (t₀ : ℝ) {z₀ : E × E} (hz₀ : z₀ ∈ M.phaseDom) :
    ∃ (ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E),
      M.IsC1PhaseFlow t₀ ε V Φ ∧ z₀ ∈ V ∧
      (∀ z ∈ V, ∀ (σ : ℝ → E × E) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (M.geodesicField (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, M.IsGeodesic (fun t => (Φ (t, z)).1) (Ioo (t₀ - ε) (t₀ + ε)) ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv (fun τ => (Φ (τ, z)).1) t = (Φ (t, z)).2) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z) ∧
      ContinuousOn (fun p : ℝ × (E × E) => initDeriv Φ p.1 p.2) (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E)) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
        HasDerivAt (fun τ => initDeriv Φ τ z h)
          (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : E × E),
          fderiv ℝ Φ p (δ, h) = δ • M.geodesicField (Φ p) + initDeriv Φ p.1 p.2 h) := by
  obtain ⟨ε, hε, V, hV, hz₀V, hVW, Φ, h0, hode, hc1, huniq, hY, hYc, hY0, hYd, hJ⟩ :=
    Analysis.exists_c1_flow M.isOpen_phaseDom M.contDiffOn_geodesicField hz₀ t₀
  refine ⟨ε, V, Φ, ⟨hε, hV, hVW, h0, fun z hz t ht => (hode z hz t ht).1,
    fun z hz t ht => (hode z hz t ht).2, hc1⟩, hz₀V, huniq, fun z hz => ?_, hY, hYc, hY0, hYd, hJ⟩
  exact M.isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo ⟨t₀, by constructor <;> linarith⟩
    (fun t ht => (hode z hz t ht).1) (fun t ht => (hode z hz t ht).2)

/-- The Jacobi-system algebra for `P = Z + Γ(v,W)` (only `Γ` and `DΓ` symmetry; no `D²Γ`). -/
theorem jacobi_algebra {x : E} (hx : x ∈ M.U) (v W Z : E) :
    (-(fderiv ℝ M.Γ x W v v) - M.Γ x Z v - M.Γ x v Z) +
        ((fderiv ℝ M.Γ x v v + M.Γ x (-(M.Γ x v v))) W + M.Γ x v Z) =
      -M.riem x W v v - M.Γ x v (Z + M.Γ x v W) := by
  simp only [riem, map_neg, neg_apply, add_apply, map_add]
  rw [M.DΓ_symm hx v W v, M.Γ_symm hx W (M.Γ x v v), M.Γ_symm hx v Z, M.Γ_symm hx W v]
  abel

variable {M}

/-- **First variation of the actual phase flow along a curve of data**: actual parameter
derivatives, their linearized spray equation, `D_tW = Z + Γ(v,W)`, the Jacobi equation and the
initial data `(j, w + Γ(x₀)(v₀,j))`. -/
theorem variation_of_flow {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}
    (hΦ : M.IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ M.geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
    (∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) (Ioo (t₀ - ε) (t₀ + ε))) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Φ (q.2, zc q.1)) (Ioo (-δ) δ ×ˢ Ioo (t₀ - ε) (t₀ + ε)) ∧
    (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      (varPos Φ zc t, varVel Φ zc t) = initDeriv Φ t (zc 0) (deriv zc 0) ∧
      HasDerivAt (varPos Φ zc) (varVel Φ zc t) t ∧
      HasDerivAt (varVel Φ zc)
        (-(fderiv ℝ M.Γ (Φ (t, zc 0)).1 (varPos Φ zc t) (Φ (t, zc 0)).2 (Φ (t, zc 0)).2) -
          M.Γ (Φ (t, zc 0)).1 (varVel Φ zc t) (Φ (t, zc 0)).2 -
          M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varVel Φ zc t)) t ∧
      M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t =
        varVel Φ zc t + M.Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
    M.IsJacobiField (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) (Ioo (t₀ - ε) (t₀ + ε)) ∧
    varPos Φ zc t₀ = (deriv zc 0).1 ∧
    M.covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t₀ =
      (deriv zc 0).2 + M.Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by
  set I := Ioo (t₀ - ε) (t₀ + ε)
  have hε := hΦ.pos
  have ht₀ : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hz0 : zc 0 ∈ V := hzV 0 h0δ
  set z0 := zc 0
  set h := deriv zc 0
  have hgeo : ∀ s ∈ Ioo (-δ) δ, M.IsGeodesic (fun t => (Φ (t, zc s)).1) I ∧
      ∀ t ∈ I, deriv (fun τ => (Φ (τ, zc s)).1) t = (Φ (t, zc s)).2 := fun s hs =>
    M.isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo ⟨t₀, ht₀⟩
      (fun t ht => hΦ.mem _ (hzV s hs) t ht) (fun t ht => hΦ.ode _ (hzV s hs) t ht)
  have hzd : HasDerivAt zc h 0 :=
    ((hzc.differentiableOn one_ne_zero) 0 h0δ).differentiableAt
      (isOpen_Ioo.mem_nhds h0δ) |>.hasDerivAt
  have hcomp : ∀ t ∈ I, HasDerivAt (fun s => Φ (t, zc s)) (initDeriv Φ t z0 h) 0 :=
    fun t ht => (hY z0 hz0 t ht).comp_hasDerivAt (0 : ℝ) hzd
  have hWZ : ∀ t ∈ I, varPos Φ zc t = (initDeriv Φ t z0 h).1 ∧
      varVel Φ zc t = (initDeriv Φ t z0 h).2 := fun t ht =>
    ⟨(hasDerivAt_prod_fst (hcomp t ht)).deriv, (hasDerivAt_prod_snd (hcomp t ht)).deriv⟩
  have hU : ∀ t ∈ I, (Φ (t, z0)).1 ∈ M.U := fun t ht => (hΦ.mem z0 hz0 t ht).1
  -- the linearized spray along the central solution
  have hDG : ∀ t ∈ I, fderiv ℝ M.geodesicField (Φ (t, z0)) (initDeriv Φ t z0 h) =
      ((initDeriv Φ t z0 h).2,
        -(fderiv ℝ M.Γ (Φ (t, z0)).1 (initDeriv Φ t z0 h).1 (Φ (t, z0)).2 (Φ (t, z0)).2) -
          M.Γ (Φ (t, z0)).1 (initDeriv Φ t z0 h).2 (Φ (t, z0)).2 -
          M.Γ (Φ (t, z0)).1 (Φ (t, z0)).2 (initDeriv Φ t z0 h).2) := fun t ht =>
    (M.sprayDeriv (hU t ht) (Φ (t, z0)).2).2 _ _
  have hWd : ∀ t ∈ I, HasDerivAt (varPos Φ zc) (varVel Φ zc t) t := by
    intro t ht
    have hev : varPos Φ zc =ᶠ[𝓝 t] fun τ => (initDeriv Φ τ z0 h).1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => (hWZ τ hτ).1
    have := hasDerivAt_prod_fst (hYd z0 hz0 t ht h)
    rw [hDG t ht] at this
    rw [(hWZ t ht).2]
    exact this.congr_of_eventuallyEq hev
  have hZd : ∀ t ∈ I, HasDerivAt (varVel Φ zc)
      (-(fderiv ℝ M.Γ (Φ (t, z0)).1 (varPos Φ zc t) (Φ (t, z0)).2 (Φ (t, z0)).2) -
        M.Γ (Φ (t, z0)).1 (varVel Φ zc t) (Φ (t, z0)).2 -
        M.Γ (Φ (t, z0)).1 (Φ (t, z0)).2 (varVel Φ zc t)) t := by
    intro t ht
    have hev : varVel Φ zc =ᶠ[𝓝 t] fun τ => (initDeriv Φ τ z0 h).2 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun τ hτ => (hWZ τ hτ).2
    have := hasDerivAt_prod_snd (hYd z0 hz0 t ht h)
    rw [hDG t ht] at this
    rw [(hWZ t ht).1, (hWZ t ht).2]
    exact this.congr_of_eventuallyEq hev
  set c : ℝ → E := fun τ => (Φ (τ, z0)).1
  set v : ℝ → E := fun τ => (Φ (τ, z0)).2
  have hcd : ∀ t ∈ I, deriv c t = v t := (hgeo 0 h0δ).2
  have hcov : ∀ t ∈ I, M.covD c (varPos Φ zc) t =
      varVel Φ zc t + M.Γ (c t) (v t) (varPos Φ zc t) := fun t ht => by
    simp only [covD, (hWd t ht).deriv, hcd t ht]
  -- the Jacobi equation from the first-order system with `P = Z + Γ(v,W)`
  set P : ℝ → E := fun τ => varVel Φ zc τ + M.Γ (c τ) (v τ) (varPos Φ zc τ)
  have hsys : ∀ t ∈ I, HasDerivAt (varPos Φ zc) (P t - M.Γ (c t) (deriv c t) (varPos Φ zc t)) t ∧
      HasDerivAt P (-M.riem (c t) (varPos Φ zc t) (deriv c t) (deriv c t) -
        M.Γ (c t) (deriv c t) (P t)) t := by
    intro t ht
    rw [hcd t ht]
    refine ⟨(hWd t ht).congr_deriv (by simp [P]), ?_⟩
    have hcD : HasDerivAt c (v t) t := hasDerivAt_prod_fst (hΦ.ode z0 hz0 t ht)
    have hvD : HasDerivAt v (-M.Γ (c t) (v t) (v t)) t := hasDerivAt_prod_snd (hΦ.ode z0 hz0 t ht)
    have hA0 := (M.differentiableAt_Γ (hU t ht)).hasFDerivAt.comp_hasDerivAt t hcD
    have hA : HasDerivAt (fun τ => M.Γ (c τ)) (fderiv ℝ M.Γ (c t) (v t)) t := hA0
    have hB := (hA.clm_apply hvD).clm_apply (hWd t ht)
    have hP := (hZd t ht).add hB
    refine hP.congr_deriv ?_
    have := M.jacobi_algebra (hU t ht) (v t) (varPos Φ zc t) (varVel Φ zc t)
    simp only [P]
    rw [← this]
  obtain ⟨hcovP, hjac⟩ := M.isJacobiField_of_sys isOpen_Ioo hsys
  have hinit := hY0 z0 hz0
  have hY0h : initDeriv Φ t₀ z0 h = h := by rw [hinit]; rfl
  have hΦ0 : Φ (t₀, z0) = z0 := hΦ.init z0 hz0
  refine ⟨fun s hs => (hgeo s hs).1, ?_, fun t ht => ⟨?_, hWd t ht, hZd t ht, hcov t ht⟩, hjac,
    ?_, ?_⟩
  · have hg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (q.2, zc q.1)) (Ioo (-δ) δ ×ˢ I) :=
      contDiffOn_snd.prodMk (hzc.comp contDiffOn_fst fun q hq => hq.1)
    exact hΦ.c1.comp hg fun q hq => ⟨hq.2, hzV q.1 hq.1⟩
  · rw [(hWZ t ht).1, (hWZ t ht).2]
  · rw [(hWZ t₀ ht₀).1, hY0h]
  · rw [hcov t₀ ht₀, (hWZ t₀ ht₀).1, (hWZ t₀ ht₀).2, hY0h]
    simp only [c, v, hΦ0]

end LorentzMetricC2

end SingularityLab.Geometry
