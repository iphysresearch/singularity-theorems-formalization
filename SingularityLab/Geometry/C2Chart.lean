import SingularityLab.Geometry.C2ChartDefs
import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.C2Geodesic

/-!
# SG-18: constructive covariance of a general `C²` Lorentz metric under `C³` coordinates

For an arbitrary `M : LorentzMetricC2 E` and an arbitrary `M.ChartMapC3` (exactly `C³` map,
pointwise invertible derivative, no global inverse) this file proves, for the **actual** objects
constructed by the SG-17 `C²` layer from the pulled-back field `g'` of `C2ChartDefs`:

* `Γ_pullback` — the Koszul connection of `g'` is the transparent candidate
  `Dφ⁻¹ (D²φ(u,v) + Γ(φ y)(Dφ u, Dφ v))`; it is certified by torsion-freeness, metric compatibility
  and uniqueness (`Γ_unique`), not re-postulated.  `Γ_pullback_apply` is the equivalent form
  `Dφ (Γ'(u,v)) = D²φ(u,v) + Γ(Dφ u, Dφ v)`.
* `covD_pullback` — `D_t (Dφ W) = Dφ (D'_t W)` along `φ ∘ c`.
* `isGeodesic_comp` — forward: every `g'`-geodesic maps to an `M`-geodesic (no smoothness added).
* `isGeodesic_iff` — on the explicit kinematic common domain (`I` open/preconnected/nonempty,
  `c(I) ⊆ V`, `c ∈ C²` on `I`) the two geodesic predicates are equivalent.  The `C²` hypothesis is
  an independent regularity of the curve, not a geodesic-equation assumption; no reverse statement
  is made for arbitrary discontinuous `c` (a local diffeomorphism need not be injective, so `c` may
  jump between preimage branches).
* `riem_pullback`, `ricci_pullback` — `Dφ (R'(u,v)w) = R(Dφ u, Dφ v)(Dφ w)` and
  `Ric'(v,w) = Ric(Dφ v, Dφ w)`, derived from the same actual `Γ'`, `DΓ'` and `LinearMap.trace`
  (the trace by conjugation); the third-order symmetry cancellation uses only `φ ∈ C³`.

Regularity budget: `g ∈ C²`, `φ ∈ C³` (hence `Dφ ∈ C²`, `D²φ ∈ C¹`, `D³φ` exists and is symmetric
in its first two slots).  No `C⁴` map, no `C³` metric, and no transformation law is an input.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative along the line `s ↦ x + s • e` (local copy; the frozen smooth layer's
`hasDerivAt_line` is not imported by the `C²` core). -/
theorem hasDerivAt_lineC3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (e : E) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

theorem fderiv_apply_const {L : E → E →L[ℝ] E} {y : E} (hL : DifferentiableAt ℝ L y) (v z : E) :
    fderiv ℝ (fun x => L x v) y z = fderiv ℝ L y z v := by
  rw [(hL.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
  simp

namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}

theorem fderiv_chris (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.chris y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  simp [chris, (C.invertible y hy).self_apply_inverse]

/-- **Derivative of the pulled-back metric.** -/
theorem fderiv_pullback_g (hy : y ∈ C.V) (z v w : E) :
    fderiv ℝ C.pullback.g y z v w =
      fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ (fderiv ℝ C.φ) y z w) := by
  have hφd : DifferentiableAt ℝ C.φ y := (C.contDiffAt_φ hy).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ C.pullback.g y :=
    (C.pullback.contDiffAt_g hy).differentiableAt (by norm_num)
  rw [← fderiv_apply₂ hgd v w]
  have dg : HasDerivAt (fun s : ℝ => M.g (C.φ (y + s • z)))
      (fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
    have h1 := hasDerivAt_lineC3 hφd z
    have h2 := (M.differentiableAt_g (C.maps y hy)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)
    exact h2
  have dLv := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const v)) z
  have dLw := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const w)) z
  rw [fderiv_apply_const hLd] at dLv dLw
  have h := (dg.clm_apply dLv).clm_apply dLw
  have h0 := hasDerivAt_lineC3 (hgd.clm_apply (differentiableAt_const v) |>.clm_apply
    (differentiableAt_const w)) z
  have h' : HasDerivAt (fun s : ℝ => C.pullback.g (y + s • z) v w) _ 0 := h
  rw [h0.unique h']
  simp only [_root_.add_apply, zero_smul, add_zero]

/-- **Transformation law of the Levi-Civita connection** (real Koszul connection of `g'`). -/
theorem Γ_pullback (hy : y ∈ C.V) : C.pullback.Γ y = C.chris y := by
  have hx := C.maps y hy
  refine (C.pullback.Γ_unique hy (C.chris y) (fun u v => ?_) (fun z v w => ?_)).symm
  · apply C.Dφ_injective hy
    rw [C.fderiv_chris hy, C.fderiv_chris hy, C.D2φ_symm hy, M.Γ_symm hx]
  · show fderiv ℝ C.pullback.g y z v w = C.pullback.g y (C.chris y z v) w +
      C.pullback.g y v (C.chris y z w)
    rw [C.fderiv_pullback_g hy, C.pullback_g, C.pullback_g, C.fderiv_chris hy,
      C.fderiv_chris hy, M.compat hx]
    simp only [map_add, _root_.add_apply]
    ring

theorem Γ_pullback_apply (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.pullback.Γ y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  rw [C.Γ_pullback hy, C.fderiv_chris hy]

/-- **Covariant derivatives along curves correspond**: `D_t(Dφ W) = Dφ(D'_t W)` along `φ ∘ c`. -/
theorem covD_pullback {c Vf : ℝ → E} {t : ℝ} (hc : c t ∈ C.V) (hcd : DifferentiableAt ℝ c t)
    (hVd : DifferentiableAt ℝ Vf t) :
    M.covD (fun s => C.φ (c s)) (fun s => fderiv ℝ C.φ (c s) (Vf s)) t =
      fderiv ℝ C.φ (c t) (C.pullback.covD c Vf t) := by
  have hφd : DifferentiableAt ℝ C.φ (c t) := (C.contDiffAt_φ hc).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv hc).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    hφd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s))
      (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have h2 := hL.clm_apply hVd.hasDerivAt
  simp only [covD, h1.deriv, h2.deriv, map_add, C.Γ_pullback_apply hc]
  abel

/-- **Forward geodesic transfer**: a `g'`-geodesic maps to an `M`-geodesic (no smoothness added). -/
theorem isGeodesic_comp {c : ℝ → E} {I : Set ℝ} (h : C.pullback.IsGeodesic c I) :
    M.IsGeodesic (fun s => C.φ (c s)) I := by
  have hcV : ∀ t ∈ I, c t ∈ C.V := h.mem_U
  have hφd : ∀ t ∈ I, DifferentiableAt ℝ C.φ (c t) := fun t ht =>
    (C.contDiffAt_φ (hcV t ht)).differentiableAt (by norm_num)
  have hd : ∀ t ∈ I, HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    fun t ht => (hφd t ht).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have hev : ∀ t ∈ I, deriv (fun s => C.φ (c s)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ C.φ (c s) (deriv c s) := fun t ht =>
    Filter.mem_of_superset (h.isOpen.mem_nhds ht) fun s hs => (hd s hs).deriv
  refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht => C.maps _ (hcV t ht),
    fun t ht => by rw [(hd t ht).deriv]; exact hd t ht, fun t ht => ?_⟩
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv (hcV t ht)).differentiableAt (by norm_num)
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s))
      (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have h2 := (hL.clm_apply (h.hasDerivAt_deriv t ht)).congr_of_eventuallyEq (hev t ht)
  rw [(hev t ht).self_of_nhds]
  refine h2.congr_deriv ?_
  rw [map_neg, C.Γ_pullback_apply (hcV t ht)]
  abel

/-- **Reverse on the `C²` common domain**: `φ ∘ c` an `M`-geodesic forces `c` to be a
`g'`-geodesic.  `c ∈ C²(I)` is a curve regularity, not a geodesic-equation assumption. -/
theorem isGeodesic_of_comp {c : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hne : I.Nonempty) (hcV : ∀ t ∈ I, c t ∈ C.V) (hc2 : ContDiffOn ℝ 2 c I)
    (h : M.IsGeodesic (fun s => C.φ (c s)) I) : C.pullback.IsGeodesic c I := by
  have hcd : ∀ t ∈ I, DifferentiableAt ℝ c t := fun t ht =>
    (hc2.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)
  have hcd1 : ∀ t ∈ I, DifferentiableAt ℝ (deriv c) t := fun t ht =>
    ((hc2.deriv_of_isOpen hI (m := 1) (by norm_num)).contDiffAt
      (hI.mem_nhds ht)).differentiableAt (by norm_num)
  refine ⟨hI, hIc, hne, hcV, fun t ht => (hcd t ht).hasDerivAt, fun t ht => ?_⟩
  have hmem : t ∈ I := ht
  have hφd : ∀ s ∈ I, DifferentiableAt ℝ C.φ (c s) := fun s hs =>
    (C.contDiffAt_φ (hcV s hs)).differentiableAt (by norm_num)
  have hev : deriv (fun s => C.φ (c s)) =ᶠ[𝓝 t] fun s => fderiv ℝ C.φ (c s) (deriv c s) := by
    filter_upwards [hI.mem_nhds hmem] with s hs
    exact ((hφd s hs).hasFDerivAt.comp_hasDerivAt s (hcd s hs).hasDerivAt).deriv
  have hzero : M.covD (fun s => C.φ (c s)) (fun s => fderiv ℝ C.φ (c s) (deriv c s)) t = 0 := by
    rw [← covD_congr (M := M) hev]
    exact h.covD_velocity hmem
  have hDφ0 : fderiv ℝ C.φ (c t) (C.pullback.covD c (deriv c) t) = 0 := by
    rw [← C.covD_pullback (hcV t ht) (hcd t ht) (hcd1 t ht)]
    exact hzero
  have hcov : C.pullback.covD c (deriv c) t = 0 :=
    C.Dφ_injective (hcV t ht) (by rw [hDφ0, map_zero])
  have hval : deriv (deriv c) t = -C.pullback.Γ (c t) (deriv c t) (deriv c t) := by
    have h1 : deriv (deriv c) t + C.pullback.Γ (c t) (deriv c t) (deriv c t) = 0 := by
      simpa only [covD] using hcov
    exact eq_neg_of_add_eq_zero_left h1
  rw [← hval]
  exact (hcd1 t ht).hasDerivAt

/-- **Geodesics correspond on the explicit common domain.** -/
theorem isGeodesic_iff {c : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hne : I.Nonempty) (hcV : ∀ t ∈ I, c t ∈ C.V) (hc2 : ContDiffOn ℝ 2 c I) :
    C.pullback.IsGeodesic c I ↔ M.IsGeodesic (fun s => C.φ (c s)) I :=
  ⟨C.isGeodesic_comp, C.isGeodesic_of_comp hI hIc hne hcV hc2⟩

/-- **Tensoriality of the curvature**: `Dφ (R'(u,v)w) = R(Dφ u, Dφ v)(Dφ w)`. -/
theorem riem_pullback (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ C.φ y (C.pullback.riem y u v w) =
      M.riem (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  have hx := C.maps y hy
  have hφd : DifferentiableAt ℝ C.φ y := (C.contDiffAt_φ hy).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by norm_num)
  have hD2d : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ C.φ)) y := C.differentiableAt_fderiv_fderiv hy
  have hΓ' : DifferentiableAt ℝ C.pullback.Γ y := C.pullback.differentiableAt_Γ hy
  have hΓ : DifferentiableAt ℝ M.Γ (C.φ y) := M.differentiableAt_Γ hx
  have key : ∀ z a b : E, fderiv ℝ (fderiv ℝ C.φ) y z (C.pullback.Γ y a b) +
      fderiv ℝ C.φ y (fderiv ℝ C.pullback.Γ y z a b) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y z a b +
        fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ C.φ y a) (fderiv ℝ (fderiv ℝ C.φ) y z b) := by
    intro z a b
    have dL := hasDerivAt_lineC3 hLd z
    have dΓ' := hasDerivAt_lineC3 ((hΓ'.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hΓ'] at dΓ'
    have dD2 := hasDerivAt_lineC3 ((hD2d.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hD2d] at dD2
    have dφ := hasDerivAt_lineC3 hφd z
    have dΓφ : HasDerivAt (fun s : ℝ => M.Γ (C.φ (y + s • z)))
        (fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
      have h := hΓ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) dφ (by simp)
      exact h
    have dLa := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const a)) z
    have dLb := hasDerivAt_lineC3 (hLd.clm_apply (differentiableAt_const b)) z
    rw [fderiv_apply_const hLd] at dLa dLb
    have lhs := dL.clm_apply dΓ'
    have rhs := dD2.fun_add ((dΓφ.clm_apply dLa).clm_apply dLb)
    have heq : (fun s : ℝ => fderiv ℝ C.φ (y + s • z) (C.pullback.Γ (y + s • z) a b)) =ᶠ[𝓝 0]
        fun s => fderiv ℝ (fderiv ℝ C.φ) (y + s • z) a b +
          M.Γ (C.φ (y + s • z)) (fderiv ℝ C.φ (y + s • z) a) (fderiv ℝ C.φ (y + s • z) b) := by
      have hc : ContinuousAt (fun s : ℝ => y + s • z) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      filter_upwards [hc.preimage_mem_nhds (by simpa using C.isOpen_V.mem_nhds hy)] with s hs
      exact C.Γ_pullback_apply hs a b
    have := (lhs.congr_of_eventuallyEq heq.symm).unique rhs
    simp only [_root_.add_apply, zero_smul, add_zero] at this
    rw [this]
    abel
  have hD3 : fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y v u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y u v w := C.D3φ_symm hy v u w
  have kuvw := key u v w
  have kvuw := key v u w
  have g1 := C.Γ_pullback_apply hy u (C.pullback.Γ y v w)
  have g2 := C.Γ_pullback_apply hy v (C.pullback.Γ y u w)
  have g3 := C.Γ_pullback_apply hy v w
  have g4 := C.Γ_pullback_apply hy u w
  rw [hD3, C.D2φ_symm hy v u] at kvuw
  simp only [riem, map_sub, map_add]
  rw [g1, g2]
  rw [g3, map_add] at g1
  rw [g4] at g2
  simp only [g3, g4, map_add]
  linear_combination (norm := module) kuvw - kvuw

/-- **Ricci curvature transforms tensorially**: `Ric'(v,w) = Ric(Dφ v, Dφ w)` (by conjugation of
the actual Riemann operator and invariance of `LinearMap.trace`). -/
theorem ricci_pullback (hy : y ∈ C.V) (v w : E) :
    C.pullback.ricci y v w = M.ricci (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  obtain ⟨Le, hLe⟩ := C.invertible y hy
  have hconj : C.pullback.riemOp y v w =
      Le.symm.toLinearEquiv.conj (M.riemOp (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w)) := by
    ext u
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, riemOp_apply]
    apply (C.Dφ_injective hy)
    rw [C.riem_pullback hy, ← hLe]
    simp
  rw [ricci, ricci, hconj, LinearMap.trace_conj']

end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry
