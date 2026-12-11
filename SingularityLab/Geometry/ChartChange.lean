import SingularityLab.Geometry.IndexForm

/-!
# SG-02 A: chart changes (coordinate covariance)

A `ChartMap M` is a smooth map `φ` from an open `V ⊆ E` into the coordinate domain of `M` with
invertible derivative at every point (by the inverse function theorem a local diffeomorphism; a
chart transition restricted to an overlap is of this form, and the identities below only use the
invertibility of `Dφ`).  The pulled-back metric
`g'(y)(u,v) = g(φ y)(Dφ u, Dφ v)` is again a `LorentzMetric` (`pullback`), and:

* `Γ_pullback`: its constructed Levi-Civita map is
  `Γ'(y)(u,v) = Dφ⁻¹ (D²φ(u,v) + Γ(φ y)(Dφ u, Dφ v))` (by uniqueness);
* `covD_pullback`: covariant derivatives along curves correspond,
  `D_t (Dφ V) = Dφ (D'_t V)` along `φ ∘ c`;
* `isGeodesic_comp`: `c` is a `g'`-geodesic iff `φ ∘ c` is a `g`-geodesic;
* `riem_pullback`: `Dφ R'(u,v)w = R(Dφ u, Dφ v)(Dφ w)` (tensoriality of the frozen curvature);
  `ricci_pullback`: `Ric'(v,w) = Ric(Dφ v, Dφ w)`.

Hence, for curves in `V`, the along-curve quantities of SG-02 (tidal matrix `tidal_pullback`,
Jacobi matrices `jacobiMat_pullback`, so `θ` and `W`) computed with the pulled-back metric agree with
those computed with `g` along `φ ∘ c`.  An atlas object, the inverse transition and the global gluing
of charts / of solutions along curves leaving a chart are **not** built here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- A chart transition into the coordinate domain of `M`. -/
structure ChartMap where
  V : Set E
  isOpen_V : IsOpen V
  φ : E → E
  smooth : ∀ y ∈ V, ContDiffAt ℝ (⊤ : ℕ∞) φ y
  maps : ∀ y ∈ V, φ y ∈ M.U
  invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible

variable {M}

namespace ChartMap

variable (C : M.ChartMap)

/-- Pulled-back bilinear form `B(Lu, Lv)`. -/
noncomputable def pullForm (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip L) ∘L B ∘L L

@[simp] theorem pullForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) (u v : E) :
    pullForm B L u v = B (L u) (L v) := rfl

theorem isLorentzian_pullForm {B : E →L[ℝ] E →L[ℝ] ℝ} {L : E →L[ℝ] E} (hB : IsLorentzian B)
    (hL : L.IsInvertible) : IsLorentzian (pullForm B L) := by
  obtain ⟨e₀, he₀, hpos⟩ := hB.2
  refine ⟨fun u v => by simp [hB.symm], L.inverse e₀, ?_, fun w hw hw0 => ?_⟩
  · simp [hL.self_apply_inverse, he₀]
  · simp only [pullForm_apply, hL.self_apply_inverse] at hw ⊢
    exact hpos _ hw fun h => hw0 (hL.injective (by rw [h, map_zero]))

theorem contDiffAt_fderiv {y : E} (hy : y ∈ C.V) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ C.φ) y :=
  (C.smooth y hy).fderiv_right (by simp)

/-- The pulled-back metric on the chart domain `V`. -/
noncomputable def pullback : LorentzMetric E where
  U := C.V
  isOpen_U := C.isOpen_V
  g := fun y => pullForm (M.g (C.φ y)) (fderiv ℝ C.φ y)
  smooth := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    have hL := C.contDiffAt_fderiv hy
    have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => M.g (C.φ z)) y :=
      (M.contDiffAt_g (C.maps y hy)).comp y (C.smooth y hy)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (compL ℝ E E ℝ).flip (fderiv ℝ C.φ z)) y := by
      have hc : ContDiff ℝ (⊤ : ℕ∞) ((compL ℝ E E ℝ).flip) := ContinuousLinearMap.contDiff _
      exact hc.contDiffAt.comp y hL
    exact (h1.clm_comp hg).clm_comp hL
  lorentz := fun y hy => isLorentzian_pullForm (M.lorentz _ (C.maps y hy)) (C.invertible y hy)

@[simp] theorem pullback_g (y u v : E) :
    C.pullback.g y u v = M.g (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := rfl

/-- The candidate Christoffel map `Dφ⁻¹ (D²φ(u,v) + Γ(Dφ u, Dφ v))`. -/
noncomputable def chris (y : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E E E (fderiv ℝ C.φ y).inverse ∘L
    (fderiv ℝ (fderiv ℝ C.φ) y + (M.Γ (C.φ y)).bilinearComp (fderiv ℝ C.φ y) (fderiv ℝ C.φ y))

theorem fderiv_chris {y : E} (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.chris y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  simp [chris, (C.invertible y hy).self_apply_inverse]

/-- Derivative of the pulled-back metric. -/
theorem fderiv_pullback_g {y : E} (hy : y ∈ C.V) (z v w : E) :
    fderiv ℝ C.pullback.g y z v w =
      fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z v) (fderiv ℝ C.φ y w) +
        M.g (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ (fderiv ℝ C.φ) y z w) := by
  have hφd : DifferentiableAt ℝ C.φ y := (C.smooth y hy).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ C.pullback.g y :=
    (C.pullback.contDiffAt_g hy).differentiableAt (by simp)
  rw [← fderiv_apply₂ hgd v w]
  have dg : HasDerivAt (fun s : ℝ => M.g (C.φ (y + s • z)))
      (fderiv ℝ M.g (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
    have h1 := hasDerivAt_line hφd z
    have h2 := (M.differentiableAt_g (C.maps y hy)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)
    exact h2
  have dLv := hasDerivAt_line (hLd.clm_apply (differentiableAt_const v)) z
  have dLw := hasDerivAt_line (hLd.clm_apply (differentiableAt_const w)) z
  rw [fderiv_fderiv_apply' hLd] at dLv dLw
  have h := (dg.clm_apply dLv).clm_apply dLw
  have h0 := hasDerivAt_line (hgd.clm_apply (differentiableAt_const v) |>.clm_apply
    (differentiableAt_const w)) z
  have h' : HasDerivAt (fun s : ℝ => C.pullback.g (y + s • z) v w) _ 0 := h
  rw [h0.unique h']
  simp only [_root_.add_apply, zero_smul, add_zero]
where
  fderiv_fderiv_apply' {L : E → E →L[ℝ] E} {y : E} (hL : DifferentiableAt ℝ L y) (v z : E) :
      fderiv ℝ (fun x => L x v) y z = fderiv ℝ L y z v := by
    rw [(hL.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
    simp

variable {C}

theorem Dφ_injective {y : E} (hy : y ∈ C.V) : Function.Injective (fderiv ℝ C.φ y) :=
  (C.invertible y hy).injective

theorem D2φ_symm {y : E} (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ (fderiv ℝ C.φ) y u v = fderiv ℝ (fderiv ℝ C.φ) y v u :=
  (C.smooth y hy).isSymmSndFDerivAt minSmoothness_two_le_top u v

/-- **Transformation law of the Levi-Civita connection** under a chart change. -/
theorem Γ_pullback {y : E} (hy : y ∈ C.V) : C.pullback.Γ y = C.chris y := by
  have hx := C.maps y hy
  refine (C.pullback.Γ_unique hy (C.chris y) (fun u v => ?_) (fun z v w => ?_)).symm
  · apply Dφ_injective hy
    rw [fderiv_chris C hy, fderiv_chris C hy, D2φ_symm hy, M.Γ_symm hx]
  · show fderiv ℝ C.pullback.g y z v w = C.pullback.g y (C.chris y z v) w +
      C.pullback.g y v (C.chris y z w)
    rw [fderiv_pullback_g C hy, pullback_g, pullback_g, fderiv_chris C hy, fderiv_chris C hy,
      M.compat hx]
    simp only [map_add, _root_.add_apply]
    ring

theorem Γ_pullback_apply {y : E} (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ C.φ y (C.pullback.Γ y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  rw [Γ_pullback hy, fderiv_chris C hy]

/-- **Covariant derivatives along curves correspond**: `D_t(Dφ V) = Dφ(D'_t V)` along `φ ∘ c`. -/
theorem covD_pullback {c Vf : ℝ → E} {t : ℝ} (hc : c t ∈ C.V) (hcd : DifferentiableAt ℝ c t)
    (hVd : DifferentiableAt ℝ Vf t) :
    M.covD (fun s => C.φ (c s)) (fun s => fderiv ℝ C.φ (c s) (Vf s)) t =
      fderiv ℝ C.φ (c t) (C.pullback.covD c Vf t) := by
  have hφd : DifferentiableAt ℝ C.φ (c t) := (C.smooth _ hc).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv hc).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    hφd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s)) (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have h2 := hL.clm_apply hVd.hasDerivAt
  simp only [covD, h1.deriv, h2.deriv, map_add, Γ_pullback_apply hc]
  abel

/-- **Geodesics correspond under chart changes.** -/
theorem isGeodesic_comp {c : ℝ → E} {I : Set ℝ} (h : C.pullback.IsGeodesic c I) :
    M.IsGeodesic (fun s => C.φ (c s)) I := by
  have hcV : ∀ t ∈ I, c t ∈ C.V := h.mem_U
  have hφd : ∀ t ∈ I, DifferentiableAt ℝ C.φ (c t) := fun t ht =>
    (C.smooth _ (hcV t ht)).differentiableAt (by simp)
  have hd : ∀ t ∈ I, HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    fun t ht => (hφd t ht).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have hev : ∀ t ∈ I, deriv (fun s => C.φ (c s)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ C.φ (c s) (deriv c s) := fun t ht =>
    Filter.mem_of_superset (h.isOpen.mem_nhds ht) fun s hs => (hd s hs).deriv
  refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht => C.maps _ (hcV t ht),
    fun t ht => by rw [(hd t ht).deriv]; exact hd t ht, fun t ht => ?_⟩
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv (hcV t ht)).differentiableAt (by simp)
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s)) (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  have h2 := (hL.clm_apply (h.hasDerivAt_deriv t ht)).congr_of_eventuallyEq (hev t ht)
  rw [(hev t ht).self_of_nhds]
  refine h2.congr_deriv ?_
  rw [map_neg, Γ_pullback_apply (hcV t ht)]
  abel

/-- **Tensoriality of the frozen curvature under chart changes**:
`Dφ (R'(u,v)w) = R(Dφ u, Dφ v)(Dφ w)`. -/
theorem riem_pullback {y : E} (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ C.φ y (C.pullback.riem y u v w) =
      M.riem (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  have hx := C.maps y hy
  have hφd : DifferentiableAt ℝ C.φ y := (C.smooth y hy).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
    (C.contDiffAt_fderiv hy).differentiableAt (by simp)
  have hD2d : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ C.φ)) y :=
    ((C.contDiffAt_fderiv hy).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)
  have hΓ' : DifferentiableAt ℝ C.pullback.Γ y := C.pullback.differentiableAt_Γ hy
  have hΓ : DifferentiableAt ℝ M.Γ (C.φ y) := M.differentiableAt_Γ hx
  -- differentiated transformation law along the line `y + s z`
  have key : ∀ z a b : E, fderiv ℝ (fderiv ℝ C.φ) y z (C.pullback.Γ y a b) +
      fderiv ℝ C.φ y (fderiv ℝ C.pullback.Γ y z a b) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y z a b +
        fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z) (fderiv ℝ C.φ y a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ (fderiv ℝ C.φ) y z a) (fderiv ℝ C.φ y b) +
        M.Γ (C.φ y) (fderiv ℝ C.φ y a) (fderiv ℝ (fderiv ℝ C.φ) y z b) := by
    intro z a b
    have dL := hasDerivAt_line hLd z
    have dΓ' := hasDerivAt_line ((hΓ'.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hΓ'] at dΓ'
    have dD2 := hasDerivAt_line ((hD2d.clm_apply (differentiableAt_const a)).clm_apply
      (differentiableAt_const b)) z
    rw [fderiv_apply₂ hD2d] at dD2
    have dφ := hasDerivAt_line hφd z
    have dΓφ : HasDerivAt (fun s : ℝ => M.Γ (C.φ (y + s • z)))
        (fderiv ℝ M.Γ (C.φ y) (fderiv ℝ C.φ y z)) 0 := by
      have h := hΓ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) dφ (by simp)
      exact h
    have dLa := hasDerivAt_line (hLd.clm_apply (differentiableAt_const a)) z
    have dLb := hasDerivAt_line (hLd.clm_apply (differentiableAt_const b)) z
    rw [ChartMap.fderiv_pullback_g.fderiv_fderiv_apply' hLd] at dLa dLb
    have lhs := dL.clm_apply dΓ'
    have rhs := dD2.fun_add ((dΓφ.clm_apply dLa).clm_apply dLb)
    have heq : (fun s : ℝ => fderiv ℝ C.φ (y + s • z) (C.pullback.Γ (y + s • z) a b)) =ᶠ[𝓝 0]
        fun s => fderiv ℝ (fderiv ℝ C.φ) (y + s • z) a b +
          M.Γ (C.φ (y + s • z)) (fderiv ℝ C.φ (y + s • z) a) (fderiv ℝ C.φ (y + s • z) b) := by
      have hc : ContinuousAt (fun s : ℝ => y + s • z) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      filter_upwards [hc.preimage_mem_nhds (by simpa using C.isOpen_V.mem_nhds hy)] with s hs
      exact Γ_pullback_apply hs a b
    have := (lhs.congr_of_eventuallyEq heq.symm).unique rhs
    simp only [_root_.add_apply, zero_smul, add_zero] at this
    rw [this]
    abel
  have hD3 : fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y v u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y u v w := by
    have := (C.contDiffAt_fderiv hy).isSymmSndFDerivAt minSmoothness_two_le_top v u
    rw [this]
  have kuvw := key u v w
  have kvuw := key v u w
  have g1 := Γ_pullback_apply hy u (C.pullback.Γ y v w)
  have g2 := Γ_pullback_apply hy v (C.pullback.Γ y u w)
  have g3 := Γ_pullback_apply hy v w
  have g4 := Γ_pullback_apply hy u w
  rw [hD3, D2φ_symm hy v u] at kvuw
  simp only [riem, map_sub, map_add]
  rw [g1, g2]
  rw [g3, map_add] at g1
  rw [g4] at g2
  simp only [g3, g4, map_add]
  linear_combination (norm := module) kuvw - kvuw

/-- **Ricci curvature is chart independent**: `Ric'(v,w) = Ric(Dφ v, Dφ w)`. -/
theorem ricci_pullback {y : E} (hy : y ∈ C.V) (v w : E) :
    C.pullback.ricci y v w = M.ricci (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  obtain ⟨Le, hLe⟩ := C.invertible y hy
  have hconj : C.pullback.riemOp y v w =
      Le.symm.toLinearEquiv.conj (M.riemOp (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w)) := by
    ext u
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, riemOp_apply]
    apply (Dφ_injective hy)
    rw [riem_pullback hy, ← hLe]
    simp
  rw [ricci, ricci, hconj, LinearMap.trace_conj']

/-- **The tidal matrix is chart independent**: computed with the pulled-back metric along `c` and
a frame `e'`, it equals the one computed with `g` along `φ ∘ c` and the pushed frame `Dφ e'`. -/
theorem tidal_pullback {d : ℕ} {c : ℝ → E} {e' : Fin d → ℝ → E} {t : ℝ} (hc : c t ∈ C.V)
    (hcd : DifferentiableAt ℝ c t) :
    C.pullback.tidal c e' t =
      M.tidal (fun s => C.φ (c s)) (fun i s => fderiv ℝ C.φ (c s) (e' i s)) t := by
  have hφd : DifferentiableAt ℝ C.φ (c t) := (C.smooth _ hc).differentiableAt (by simp)
  have h1 : deriv (fun s => C.φ (c s)) t = fderiv ℝ C.φ (c t) (deriv c t) :=
    (hφd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt).deriv
  ext i j
  simp only [tidal, pullback_g, riem_pullback hc, h1]

/-- Jacobi matrices are chart independent (`A` and `P = (g(e_i, D_t J_j))`). -/
theorem jacobiMat_pullback {d : ℕ} {c : ℝ → E} {e' J' : Fin d → ℝ → E} {t : ℝ} (hc : c t ∈ C.V)
    (hcd : DifferentiableAt ℝ c t) (hJd : ∀ j, DifferentiableAt ℝ (J' j) t) :
    C.pullback.jacobiMat c e' J' t =
        M.jacobiMat (fun s => C.φ (c s)) (fun i s => fderiv ℝ C.φ (c s) (e' i s))
          (fun j s => fderiv ℝ C.φ (c s) (J' j s)) t ∧
      C.pullback.jacobiMat' c e' J' t =
        M.jacobiMat' (fun s => C.φ (c s)) (fun i s => fderiv ℝ C.φ (c s) (e' i s))
          (fun j s => fderiv ℝ C.φ (c s) (J' j s)) t := by
  refine ⟨by ext i j; simp [jacobiMat], ?_⟩
  ext i j
  simp only [jacobiMat', pullback_g]
  rw [covD_pullback hc hcd (hJd j)]

end ChartMap

end LorentzMetric

end SingularityLab.Geometry
