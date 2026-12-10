import SingularityLab.Geometry.SG32Spec
import SingularityLab.Geometry.SG31Budget
import SingularityLab.Geometry.C2CompactJacobi
import SingularityLab.Geometry.C2NullScreen

/-!
# SG-32 main line: proofs of the `B₀ = χ` identification bridge (general `S`)

Closes the five general C1 targets of `SG32Spec` for every actual `C²` space-time
`S : LorentzSpacetimeC2 E X`:

* `weingartenBridge` (G1): differentiating the neighbourhood identities `g(ℓ,ℓ) = 0`,
  `g(ℓ, ∂_vσ) = 0` along the surface lines `s ↦ u₀ + s w` (actual `C²` chart metric, `compat`)
  gives `g(ℓ,∇_wℓ) = 0` and the Weingarten relation `χ(v,w) = −II_ℓ(w,v)`; `II_ℓ` is symmetric
  (Hessian symmetry of the `C²` chart reading, `Γ_symm`), hence so is `χ`.
* `adaptedNullFrame` (G2): frozen `maxGeo_spec`; an orthonormal tangent basis from
  `FormAlg.exists_orthonormal_of_posDef`; the partner `l(0) = l′ − Σ g(l′,f_a) f_a − ½Σ g(l′,f_a)² ℓ`
  from any null frame `(ℓ, l′)` (`FormAlg.exists_null_frame`); frozen `transport_nullFrame` on the
  whole maximal domain; frozen `exists_jacobiAlong`.
* `nullNormalVariation` (G3): frozen SG-22 `compact_segment` (`FamilyProps`, `VariationProps`) on
  the data curve `s ↦ (c σ(u₀ + s w), ℓ(u₀ + s w))`, frozen `maxGeo_spec`, Jacobi uniqueness.
* `b0EqChi` (G4): `A(0) = 1`, `P(0) = χ`, `θ = tr χ`, perpendicularity (`IsJacobiAlong.perp`),
  null-frame expansion of `∇_{u_a}ℓ` (`FormAlg.null_expand`).
* `trappedNormalDichotomy` (G5): the frozen SG-31 `surfaceDataFocalNull` with `B₀ = χ`, `α = 0`,
  `κ = −θ/d`, `t₂ = d/(−θ)` when `t₂ ∈ D`; otherwise `D ⊆ (−∞, t₂)` (connectedness); the actual
  surface Jacobi fields differ from the screen data fields by the tangential Jacobi field
  `(μ t) γ′` (frozen `tangent_jacobi`, Jacobi uniqueness).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

variable (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ}

/-! ### Basic facts about the chart reading -/

theorem surfRead_self : surfRead (E := E) σ u₀ u₀ = chartAt E (σ u₀) (σ u₀) := rfl

theorem gBase_eq : gBase S σ u₀ = (S.met (σ u₀)).g (surfRead (E := E) σ u₀ u₀) := rfl

theorem base_mem_U : surfRead (E := E) σ u₀ u₀ ∈ (S.met (σ u₀)).U := S.met_mem_U (σ u₀)

theorem eventually_line {P : (Fin d → ℝ) → Prop} (h : ∀ᶠ u in 𝓝 u₀, P u) (v : Fin d → ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), P (u₀ + s • v) := by
  have hc : Tendsto (fun s : ℝ => u₀ + s • v) (𝓝 0) (𝓝 u₀) :=
    ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => u₀ + s • v)).tendsto' 0 u₀ (by simp)
  exact hc.eventually h

theorem diff_surfRead (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    DifferentiableAt ℝ (surfRead (E := E) σ u₀) u₀ :=
  h.2.1.differentiableAt (by norm_num)

theorem diff_ell (h : IsNullNormalSurfaceAt S σ ℓ u₀) : DifferentiableAt ℝ ℓ u₀ :=
  h.2.2.1.differentiableAt (by norm_num)

theorem diff_fderiv_surfRead (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v : Fin d → ℝ) :
    DifferentiableAt ℝ (fun u => fderiv ℝ (surfRead (E := E) σ u₀) u v) u₀ :=
  ((h.2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const v)

theorem fderiv_fderiv_apply (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    fderiv ℝ (fun u => fderiv ℝ (surfRead (E := E) σ u₀) u v) u₀ w =
      fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) u₀ w v := by
  have hd := (h.2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v u₀)).fderiv]
  simp

/-- Derivative of `s ↦ g(c σ(u₀ + s v))(X, Y)` along a surface line (metric compatibility). -/
theorem hasDerivAt_g_line (h : IsNullNormalSurfaceAt S σ ℓ u₀) {Xf Yf : (Fin d → ℝ) → E}
    (hX : DifferentiableAt ℝ Xf u₀) (hY : DifferentiableAt ℝ Yf u₀) (v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • v))
        (Xf (u₀ + s • v)) (Yf (u₀ + s • v)))
      (gBase S σ u₀ ((S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ v) (Xf u₀))
          (Yf u₀) +
        gBase S σ u₀ (Xf u₀)
          ((S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ v) (Yf u₀)) +
        gBase S σ u₀ (fderiv ℝ Xf u₀ v) (Yf u₀) + gBase S σ u₀ (Xf u₀) (fderiv ℝ Yf u₀ v)) 0 := by
  have hU : surfRead (E := E) σ u₀ u₀ ∈ (S.met (σ u₀)).U := S.met_mem_U (σ u₀)
  have hφd := diff_surfRead S h
  have hgφ : DifferentiableAt ℝ (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z)) u₀ :=
    ((S.met (σ u₀)).differentiableAt_g hU).comp u₀ hφd
  have hh := ((hasDerivAt_line hgφ v).clm_apply (hasDerivAt_line hX v)).clm_apply
    (hasDerivAt_line hY v)
  refine hh.congr_deriv ?_
  have hc : fderiv ℝ (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z)) u₀ v =
      fderiv ℝ (S.met (σ u₀)).g (surfRead σ u₀ u₀) (fderiv ℝ (surfRead σ u₀) u₀ v) := by
    have hcomp : HasFDerivAt (fun z => (S.met (σ u₀)).g (surfRead σ u₀ z))
        ((fderiv ℝ (S.met (σ u₀)).g (surfRead σ u₀ u₀)).comp (fderiv ℝ (surfRead σ u₀) u₀)) u₀ :=
      ((S.met (σ u₀)).differentiableAt_g hU).hasFDerivAt.comp u₀ hφd.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  simp only [zero_smul, add_zero, _root_.add_apply, hc, (S.met (σ u₀)).compat hU]
  simp only [gBase, surfTan, surfRead_self]

/-! ### G1 -/

/-- `g(ℓ, ∇_wℓ) = 0`. -/
theorem gBase_ell_weingarten (h : IsNullNormalSurfaceAt S σ ℓ u₀) (w : Fin d → ℝ) :
    gBase S σ u₀ (ℓ u₀) (nullWeingarten S σ ℓ u₀ w) = 0 := by
  have hl := diff_ell S h
  have hd := hasDerivAt_g_line S h hl hl w
  have hzero : (fun s : ℝ => (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w))
      (ℓ (u₀ + s • w)) (ℓ (u₀ + s • w))) =ᶠ[𝓝 0] fun _ => 0 :=
    (eventually_line h.2.2.2.2.1 w).mono fun s hs => hs.1
  have h0 := (hd.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hs := (S.met (σ u₀)).symm (S.met_mem_U (σ u₀))
  simp only [gBase] at h0 ⊢
  simp only [nullWeingarten, map_add]
  rw [hs (ℓ u₀) (fderiv ℝ ℓ u₀ w), hs (ℓ u₀) ((S.met (σ u₀)).Γ _ _ _)] at h0 ⊢
  linarith

/-- Weingarten relation `g(∇_wℓ, ∂_vσ) = −II_ℓ(w,v)`. -/
theorem weingarten_secondFF (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    gBase S σ u₀ (nullWeingarten S σ ℓ u₀ w) (surfTan σ u₀ v) = -nullSecondFF S σ ℓ u₀ w v := by
  have hl := diff_ell S h
  have hφ' := diff_fderiv_surfRead S h v
  have hd := hasDerivAt_g_line S h hl hφ' w
  have hzero : (fun s : ℝ => (S.met (σ u₀)).g (surfRead σ u₀ (u₀ + s • w))
      (ℓ (u₀ + s • w)) (fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) v)) =ᶠ[𝓝 0]
      fun _ => 0 :=
    (eventually_line h.2.2.2.2.1 w).mono fun s hs => hs.2 v
  have h0 := (hd.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [fderiv_fderiv_apply S h v w] at h0
  simp only [nullWeingarten, nullSecondFF, map_add, _root_.add_apply, gBase_eq, surfTan,
    surfRead_self] at h0 ⊢
  linarith

theorem nullSecondFF_symm (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    nullSecondFF S σ ℓ u₀ v w = nullSecondFF S σ ℓ u₀ w v := by
  have hs : fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) u₀ v w =
      fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) u₀ w v :=
    h.2.1.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v w
  simp only [nullSecondFF, hs]
  rw [(S.met (σ u₀)).Γ_symm (S.met_mem_U (σ u₀)) (surfTan σ u₀ v)]

theorem chiForm_eq (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    chiForm S σ ℓ u₀ v w = -nullSecondFF S σ ℓ u₀ w v := by
  rw [chiForm, gBase, (S.met (σ u₀)).symm (S.met_mem_U (σ u₀)), ← gBase,
    weingarten_secondFF S h]

theorem chiForm_symm (h : IsNullNormalSurfaceAt S σ ℓ u₀) (v w : Fin d → ℝ) :
    chiForm S σ ℓ u₀ v w = chiForm S σ ℓ u₀ w v := by
  rw [chiForm_eq S h, chiForm_eq S h, nullSecondFF_symm S h]

/-- **G1.** -/
theorem weingartenBridge : WeingartenBridge S := fun _ _ _ _ h =>
  ⟨chiForm_eq S h, nullSecondFF_symm S h, chiForm_symm S h, gBase_ell_weingarten S h⟩

/-! ### The maximal null normal geodesic -/

theorem normalGeo_spec :
    (0 : ℝ) ∈ normalDom S σ ℓ u₀ ∧ normalGeo S σ ℓ u₀ 0 = σ u₀ ∧
      vel (E := E) (normalGeo S σ ℓ u₀) 0 = ℓ u₀ ∧
      S.IsMaximalSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  let hm := S.maxGeo_spec (σ u₀) (ℓ u₀) 0
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

theorem normalGeo_geod : S.IsSpacetimeGeodesic (normalGeo S σ ℓ u₀) (normalDom S σ ℓ u₀) :=
  (normalGeo_spec S).2.2.2.1

theorem met_normalGeo_zero :
    (S.met (normalGeo S σ ℓ u₀ 0)).g (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0)) =
      gBase S σ u₀ := by
  rw [(normalGeo_spec S).2.1]; rfl

theorem gA_zero (V W : ℝ → E) :
    S.gA (normalGeo S σ ℓ u₀) V W 0 = gBase S σ u₀ (V 0) (W 0) := by
  simp only [LorentzSpacetimeC2.gA]; rw [met_normalGeo_zero]

theorem gBase_ell_ell (h : IsNullNormalSurfaceAt S σ ℓ u₀) : gBase S σ u₀ (ℓ u₀) (ℓ u₀) = 0 :=
  h.2.2.2.2.1.self_of_nhds.1

theorem gBase_ell_tan (h : IsNullNormalSurfaceAt S σ ℓ u₀) (w : Fin d → ℝ) :
    gBase S σ u₀ (ℓ u₀) (surfTan σ u₀ w) = 0 :=
  h.2.2.2.2.1.self_of_nhds.2 w

theorem gBase_symm (x y : E) : gBase S σ u₀ x y = gBase S σ u₀ y x :=
  (S.met (σ u₀)).symm (S.met_mem_U (σ u₀)) x y

theorem normalGeo_null (h : IsNullNormalSurfaceAt S σ ℓ u₀) {t : ℝ}
    (ht : t ∈ normalDom S σ ℓ u₀) :
    S.gA (normalGeo S σ ℓ u₀) (vel (normalGeo S σ ℓ u₀)) (vel (normalGeo S σ ℓ u₀)) t = 0 := by
  rw [(normalGeo_geod S).gA_vel_const S ht (normalGeo_spec S).1, gA_zero,
    (normalGeo_spec S).2.2.1]
  exact gBase_ell_ell S h

/-! ### G2 -/

theorem surfTan_injective (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    Function.Injective (fderiv ℝ (surfRead (E := E) σ u₀) u₀) := by
  intro v w hvw
  by_contra hne
  have hpos := h.2.2.2.1 (v - w) (sub_ne_zero.2 hne)
  have h0 : surfTan (E := E) σ u₀ (v - w) = 0 := by simp [surfTan, map_sub, hvw]
  rw [h0] at hpos
  simp at hpos

theorem exists_orthonormalTangent (h : IsNullNormalSurfaceAt S σ ℓ u₀) :
    ∃ u, IsOrthonormalTangent S σ u₀ u := by
  classical
  let D := fderiv ℝ (surfRead (E := E) σ u₀) u₀
  let W : Submodule ℝ E := LinearMap.range (D : (Fin d → ℝ) →ₗ[ℝ] E)
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < gBase S σ u₀ w w := by
    rintro w ⟨v, rfl⟩ hw
    exact h.2.2.2.1 v (fun hv => hw (by simp [hv]))
  have hWdim : Module.finrank ℝ W = d := by
    rw [LinearMap.finrank_range_of_inj (surfTan_injective S h), Module.finrank_fin_fun]
  obtain ⟨fe, hfeW, hfe⟩ := FormAlg.exists_orthonormal_of_posDef
    ((S.met (σ u₀)).isSymmForm_g (S.met_mem_U (σ u₀))) W hWpos hWdim
  choose u hu using fun j => (hfeW j : fe j ∈ LinearMap.range (D : (Fin d → ℝ) →ₗ[ℝ] E))
  refine ⟨u, fun a b => ?_⟩
  have ha : surfTan σ u₀ (u a) = fe a := by simpa [surfTan, D] using hu a
  have hb : surfTan σ u₀ (u b) = fe b := by simpa [surfTan, D] using hu b
  rw [ha, hb]
  exact hfe a b

/-- An orthonormal tangent basis is a basis of the parameter space. -/
theorem span_orthonormal {u : Fin d → Fin d → ℝ} (hu : IsOrthonormalTangent S σ u₀ u)
    (w : Fin d → ℝ) : ∃ cw : Fin d → ℝ, ∑ a, cw a • u a = w := by
  classical
  have hli : LinearIndependent ℝ u := by
    refine LinearIndependent.of_comp
      (fderiv ℝ (surfRead (E := E) σ u₀) u₀ : (Fin d → ℝ) →ₗ[ℝ] E) ?_
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := congrArg (fun x => gBase S σ u₀ x (surfTan σ u₀ (u i))) hg
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_zero, _root_.zero_apply] at h1
    have h2 : ∀ j, gBase S σ u₀ (fderiv ℝ (surfRead σ u₀) u₀ (u j)) (surfTan σ u₀ (u i)) =
        if j = i then 1 else 0 := fun j => hu j i
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h1
    exact h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨0, funext fun i => Fin.elim0 i⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hspan := hli.span_eq_top_of_card_eq_finrank (by simp)
    have hw : w ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; exact Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw

theorem surfTan_sum (cw : Fin d → ℝ) (u : Fin d → Fin d → ℝ) :
    surfTan (E := E) σ u₀ (∑ a, cw a • u a) = ∑ a, cw a • surfTan σ u₀ (u a) := by
  simp [surfTan, map_sum, map_smul]

/-- The adapted parallel null frame on the whole maximal domain. -/
theorem exists_adaptedFrame (hdim : Module.finrank ℝ E = d + 1 + 1)
    (h : IsNullNormalSurfaceAt S σ ℓ u₀) {u : Fin d → Fin d → ℝ}
    (hu : IsOrthonormalTangent S σ u₀ u) :
    ∃ (n : ℝ → E) (e : Fin d → ℝ → E),
      S.IsNullFrameAlong (normalGeo S σ ℓ u₀) n e (normalDom S σ ℓ u₀) ∧
      (∀ a, e a 0 = surfTan σ u₀ (u a)) ∧ ∀ w, gBase S σ u₀ (n 0) (surfTan σ u₀ w) = 0 := by
  classical
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  set b := gBase S σ u₀ with hb
  set k := ℓ u₀ with hk
  set fe : Fin d → E := fun a => surfTan σ u₀ (u a) with hfe
  have hsym : ∀ x y, b x y = b y x := gBase_symm S
  have hkk : b k k = 0 := gBase_ell_ell S h
  have hkf : ∀ a, b k (fe a) = 0 := fun a => gBase_ell_tan S h (u a)
  have hff : ∀ a c, b (fe a) (fe c) = if a = c then 1 else 0 := hu
  have hk0 : k ≠ 0 := h.2.2.2.2.2
  obtain ⟨l', -, hl'l', hkl', -, -, -⟩ := FormAlg.exists_null_frame
    ((S.met (σ u₀)).lorentz _ (S.met_mem_U (σ u₀))) hkk hk0 hdim
  set aa : Fin d → ℝ := fun a => b l' (fe a) with haa
  set cc : ℝ := -(∑ a, aa a ^ 2) / 2 with hcc
  set lv : E := l' - ∑ a, aa a • fe a + cc • k with hlv
  have hlin : ∀ y, b lv y = b l' y - ∑ a, aa a * b (fe a) y + cc * b k y := fun y => by
    simp only [hlv, map_add, map_sub, map_sum, map_smul, _root_.add_apply,
      _root_.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hlf : ∀ c, b lv (fe c) = 0 := fun c => by
    rw [hlin]
    simp only [hff, hkf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, haa]
    ring
  have hl'l'b : b l' l' = 0 := hl'l'
  have hkl'b : b k l' = -1 := hkl'
  have hkl : b k lv = -1 := by
    rw [hsym, hlin, hsym l' k, hkl'b, hkk]
    simp only [hsym (fe _) k, hkf, mul_zero, Finset.sum_const_zero]
    ring
  have hfl' : ∀ a, b (fe a) l' = aa a := fun a => hsym _ _
  have hl'lv : b l' lv = -(∑ a, aa a * aa a) - cc := by
    rw [hsym, hlin, hl'l'b, hkl'b]
    simp only [hfl']
    ring
  have hll : b lv lv = 0 := by
    rw [hlin lv, hl'lv, hkl]
    simp only [hsym (fe _) lv, hlf, mul_zero, Finset.sum_const_zero]
    have : ∑ a, aa a * aa a = ∑ a, aa a ^ 2 := Finset.sum_congr rfl fun a _ => by ring
    rw [this, hcc]
    ring
  have hγ := normalGeo_geod S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hconv := met_normalGeo_zero S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  obtain ⟨n, e, hF, hn0, he0, -⟩ := S.transport_nullFrame hγ h0 (normalGeo_null S h h0) lv fe
    (by rw [hconv]; exact hll) (by rw [hconv, hv0]; exact hkl)
    (fun i => by rw [hconv, hv0]; exact hkf i) (fun i => by rw [hconv]; exact hlf i)
    (fun i j => by rw [hconv]; exact hff i j)
  refine ⟨n, e, hF, fun a => he0 a, fun w => ?_⟩
  obtain ⟨cw, rfl⟩ := span_orthonormal S hu w
  rw [hn0, surfTan_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun a _ => by rw [show surfTan σ u₀ (u a) = fe a from rfl, hlf, mul_zero]

/-- **G2.** -/
theorem adaptedNullFrame : AdaptedNullFrame S := by
  intro d hdim σ ℓ u₀ h
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  refine ⟨h0, hγ0, hv0, hmax, fun t ht => normalGeo_null S h ht, exists_orthonormalTangent S h,
    fun u hu => ⟨exists_adaptedFrame S hdim h hu, ?_⟩⟩
  choose J hJ using fun a => S.exists_jacobiAlong hmax.1 h0 (surfTan σ u₀ (u a))
    (nullWeingarten S σ ℓ u₀ (u a))
  exact ⟨J, fun a => (hJ a).1, fun a => (hJ a).2.1, fun a => (hJ a).2.2⟩

/-! ### G4 -/

/-- **G4.** -/
theorem b0EqChi : B0EqChi S := by
  intro d hdim σ ℓ u₀ u h hu n e hF he0 J hJ
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  have hA : S.jacobiMatA (normalGeo S σ ℓ u₀) e J 0 = 1 := by
    ext a c
    simp only [LorentzSpacetimeC2.jacobiMatA, gA_zero, he0, hJ.2.1, Matrix.one_apply]
    exact hu a c
  have hP : S.jacobiMatA' (normalGeo S σ ℓ u₀) e J 0 = chiMat S σ ℓ u₀ u := by
    ext a c
    simp only [LorentzSpacetimeC2.jacobiMatA', gA_zero, he0, hJ.2.2]
    rfl
  have hsym : (chiMat S σ ℓ u₀ u)ᵀ = chiMat S σ ℓ u₀ u := by
    ext a c
    simp only [Matrix.transpose_apply, chiMat]
    exact chiForm_symm S h _ _
  refine ⟨hA, hP, hsym, ?_, fun a t ht => ?_, fun a => ?_⟩
  · have hinv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
    rw [hA, hP]
    simp only [theta, expTensor, hinv, Matrix.mul_one, nullExpansion]
  · refine IsJacobiAlong.perp S hγ (hJ.1 a) h0 ?_ ?_ ht
    · rw [gA_zero, hv0, hJ.2.1 a]; exact gBase_ell_tan S h _
    · rw [gA_zero, hv0, hJ.2.2 a]; exact gBase_ell_weingarten S h _
  · have hconv := met_normalGeo_zero S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
    have hk : gBase S σ u₀ (ℓ u₀) (ℓ u₀) = 0 := gBase_ell_ell S h
    have hl : gBase S σ u₀ (n 0) (n 0) = 0 := by
      have := hF.null_l 0 h0; simp only [LorentzSpacetimeC2.gA] at this; rwa [hconv] at this
    have hkl : gBase S σ u₀ (ℓ u₀) (n 0) = -1 := by
      have := hF.cross 0 h0; simp only [LorentzSpacetimeC2.gA] at this; rwa [hconv, hv0] at this
    have hke : ∀ i, gBase S σ u₀ (ℓ u₀) (e i 0) = 0 := fun i => by
      have := hF.perp_k 0 h0 i; simp only [LorentzSpacetimeC2.gA] at this; rwa [hconv, hv0] at this
    have hle : ∀ i, gBase S σ u₀ (n 0) (e i 0) = 0 := fun i => by
      have := hF.perp_l 0 h0 i; simp only [LorentzSpacetimeC2.gA] at this; rwa [hconv] at this
    have hee : ∀ i j, gBase S σ u₀ (e i 0) (e j 0) = if i = j then 1 else 0 := fun i j => by
      have := hF.orthonormal 0 h0 i j; simp only [LorentzSpacetimeC2.gA] at this
      rwa [hconv] at this
    have hexp := FormAlg.null_expand ((S.met (σ u₀)).isSymmForm_g (S.met_mem_U (σ u₀)))
      hk hl hkl hke hle hee hdim (gBase_ell_weingarten S h (u a))
    rw [hJ.2.2 a]
    conv_lhs => rw [hexp]
    rw [add_comm, hv0]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [he0 c]
    rfl

/-! ### G3 -/

/-- **G3.** -/
theorem nullNormalVariation : NullNormalVariation S := by
  intro d σ ℓ u₀ h T hT hsub w
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨L, R, V, C, hFam, hVar, -, -⟩ := S.compact_segment (normalGeo S σ ℓ u₀)
    (normalDom S σ ℓ u₀) 0 T 0 hγ hT hsub (left_mem_Icc.2 hT)
  obtain ⟨hL, hR, hLR, hVo, -, hz0V, hzV, -⟩ := hFam
  have h0R : (0 : ℝ) < R := lt_of_le_of_lt hT hR
  have h0LR : (0 : ℝ) ∈ Ioo L R := ⟨hL, h0R⟩
  let zc : ℝ → E × E := fun s => (surfRead σ u₀ (u₀ + s • w), ℓ (u₀ + s • w))
  have hz0 : SG22Spec.z0 (normalGeo S σ ℓ u₀) 0 = zc 0 := by
    show (chartAt E (normalGeo S σ ℓ u₀ 0) (normalGeo S σ ℓ u₀ 0),
      vel (E := E) (normalGeo S σ ℓ u₀) 0) = _
    rw [hv0, hγ0]
    simp [zc, surfRead]
  have hφd := diff_surfRead S h
  have hℓd := diff_ell S h
  have hderiv : HasDerivAt zc (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) 0 :=
    (hasDerivAt_line hφd w).prodMk (hasDerivAt_line hℓd w)
  have hφ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) u :=
    (h.2.1.of_le (by norm_num)).eventually (by simp)
  have hℓ1 : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 1 ℓ u := h.2.2.1.eventually (by simp)
  have hzVev : ∀ᶠ s in 𝓝 (0 : ℝ), zc s ∈ V :=
    hderiv.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hz0 ▸ hz0V))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_line hφ1 w).and ((eventually_line hℓ1 w).and
      ((eventually_line h.1 w).and hzVev)))
  have hIoo : ∀ s ∈ Ioo (-δ) δ, ContDiffAt ℝ 1 (surfRead (E := E) σ u₀) (u₀ + s • w) ∧
      ContDiffAt ℝ 1 ℓ (u₀ + s • w) ∧ σ (u₀ + s • w) ∈ (chartAt E (σ u₀)).source ∧ zc s ∈ V :=
    fun s hs => hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩)
  have hline : ∀ s : ℝ, ContDiffAt ℝ 1 (fun r : ℝ => u₀ + r • w) s := fun s =>
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hcd : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) := fun s hs => by
    have h1 : ContDiffAt ℝ 1 (surfRead (E := E) σ u₀ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := surfRead (E := E) σ u₀) s (hIoo s hs).1 (hline s)
    have h2 : ContDiffAt ℝ 1 (ℓ ∘ fun r : ℝ => u₀ + r • w) s :=
      ContDiffAt.comp (g := ℓ) s (hIoo s hs).2.1 (hline s)
    exact (h1.prodMk h2).contDiffWithinAt
  obtain ⟨hgeo, hcentral, -, hJac, hvar0, hcov0, -⟩ :=
    hVar zc δ hδ (fun s hs => (hIoo s hs).2.2.2) hcd hz0.symm
  have hdz : deriv zc 0 = (fderiv ℝ (surfRead σ u₀) u₀ w, fderiv ℝ ℓ u₀ w) := hderiv.deriv
  have hvar0' : varField (E := E) (fun s => C (zc s)) 0 = surfTan σ u₀ w := by
    rw [hvar0, hdz]; rfl
  have hcov0' : S.covDA (normalGeo S σ ℓ u₀) (varField fun s => C (zc s)) 0 =
      nullWeingarten S σ ℓ u₀ w := by
    rw [hcov0, hdz, hz0]
    simp only [zc, zero_smul, add_zero, hγ0]
    rw [(S.met (σ u₀)).Γ_symm (base_mem_U S)]
    rfl
  refine ⟨L, R, δ, fun s => C (zc s), hL, hR, hLR, hδ, fun s hs => ?_, hcentral, hJac, hvar0',
    hcov0', fun J hJ hJ0 hDJ0 => ?_⟩
  · obtain ⟨-, hC0, hph, -⟩ := hzV (zc s) (hIoo s hs).2.2.2
    have hsrc := (hIoo s hs).2.2.1
    have hF0 : C (zc s) 0 = σ (u₀ + s • w) := by
      rw [hC0, hγ0]
      exact (chartAt E (σ u₀)).left_inv hsrc
    refine ⟨hgeo s hs, hF0, ?_, ?_⟩
    · have := congrArg Prod.snd hph
      simp only [phaseRead, hγ0] at this
      exact this
    · exact (S.maxGeo_spec (σ (u₀ + s • w)) (vel (C (zc s)) 0) 0).2.2.2.2 (C (zc s)) (Ioo L R)
        (hgeo s hs) h0LR hF0 rfl
  · exact IsJacobiAlong.eqOn S hγ isOpen_Ioo isPreconnected_Ioo hLR
      (fun t ht => hJ t (hLR ht)) hJac h0LR (by rw [hJ0, hvar0']) (by rw [hDJ0, hcov0'])

/-! ### G5 -/

theorem jacobi_add_tangent {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) (μ : ℝ) :
    S.IsJacobiAlong γ (fun τ => J τ + (μ * (τ - 0)) • vel γ τ) I ∧
      ∀ t ∈ I, S.covDA γ (fun τ => J τ + (μ * (τ - 0)) • vel γ τ) t =
        S.covDA γ J t + μ • vel γ t := by
  obtain ⟨hT, hDT⟩ := S.tangent_jacobi hγ μ 0
  obtain ⟨h1, h2⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, 1]
    (J := ![J, fun t => (μ * (t - 0)) • vel γ t]) (by
      intro j _
      fin_cases j
      exacts [hJ, hT])
  have hfun : (fun τ => ∑ j : Fin 2, (![1, 1] : Fin 2 → ℝ) j •
      (![J, fun t => (μ * (t - 0)) • vel γ t] : Fin 2 → ℝ → E) j τ) =
      fun τ => J τ + (μ * (τ - 0)) • vel γ τ := by
    funext τ
    simp [Fin.sum_univ_two]
  rw [hfun] at h1 h2
  refine ⟨h1, fun t ht => ?_⟩
  rw [h2 t ht, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
  rw [hDT t ht]

/-- **G5.** -/
theorem trappedNormalDichotomy : TrappedNormalDichotomy S := by
  intro d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  obtain ⟨h0, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ := hmax.1
  obtain ⟨n, e, hF, he0, -⟩ := exists_adaptedFrame S hdim h hu
  obtain ⟨-, -, hsym, -, -, hdec⟩ := b0EqChi S d hdim σ ℓ u₀ u h hu n e hF he0 J hJ
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hθ' : 0 < -nullExpansion S σ ℓ u₀ u := neg_pos.2 hθ
  have ht₂pos : 0 < (d : ℝ) / -nullExpansion S σ ℓ u₀ u := div_pos hdpos hθ'
  have hθ0 : nullExpansion S σ ℓ u₀ u ≠ 0 := hθ.ne
  refine ⟨n, e, hF, he0, ?_⟩
  by_cases ht₂ : (d : ℝ) / -nullExpansion S σ ℓ u₀ u ∈ normalDom S σ ℓ u₀
  · left
    have hIcc := hγ.2.1.Icc_subset h0 ht₂
    have htr : (chiMat S σ ℓ u₀ u).trace =
        -(d * (-nullExpansion S σ ℓ u₀ u / d)) := by
      rw [show (chiMat S σ ℓ u₀ u).trace = nullExpansion S σ ℓ u₀ u from rfl]
      field_simp
    have hlen : 1 ≤ (-nullExpansion S σ ℓ u₀ u / d - ∫ _ in (0 : ℝ)..(d : ℝ) /
        -nullExpansion S σ ℓ u₀ u, (0 : ℝ)) * ((d : ℝ) / -nullExpansion S σ ℓ u₀ u - 0) := by
      have : -nullExpansion S σ ℓ u₀ u / d * ((d : ℝ) / -nullExpansion S σ ℓ u₀ u) = 1 := by
        field_simp
      simp [this]
    obtain ⟨t₁, ht₁, hfoc⟩ := S.surfaceDataFocalNull d hdim hd (normalGeo S σ ℓ u₀)
      (normalDom S σ ℓ u₀) n e (chiMat S σ ℓ u₀ u) 0 ((d : ℝ) / -nullExpansion S σ ℓ u₀ u)
      (-nullExpansion S σ ℓ u₀ u / d) (fun _ => 0) hF h0 hIcc hsym htr continuousOn_const
      (fun _ _ => le_refl 0)
      (fun t ht => by simpa using hRic t (hIcc ht) ht.1)
      (by simpa using div_pos hθ' hdpos) hlen
    have hfoc' := hfoc
    obtain ⟨-, ht₁D, -, c, Js, hc, hJs, hJs0, hDJs0, -, β, hβ⟩ := hfoc'
    set μ : ℝ := ∑ a, c a * (-gBase S σ u₀ (n 0) (nullWeingarten S σ ℓ u₀ (u a))) with hμ
    obtain ⟨hJc, hDJc⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun a _ => hJ.1 a
    obtain ⟨hJs', hDJs'⟩ := jacobi_add_tangent S hγ hJs μ
    have heq := IsJacobiAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hJc hJs' h0 ?_ ?_
    · refine ⟨t₁, ht₁D, ht₁.1, ht₁.2, (Icc_subset_Icc_right ht₁.2).trans hIcc, hfoc, c, hc,
        β + μ * (t₁ - 0), ?_⟩
      have := heq ht₁D
      simp only at this
      rw [this, hβ, add_smul]
    · simp only [sub_self, mul_zero, zero_smul, add_zero, hJs0, hJ.2.1, he0]
    · rw [hDJc 0 h0, hDJs' 0 h0, hDJs0]
      simp only [hdec, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
        exact congrArg (· • e i 0) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
      · rw [hμ, Finset.sum_smul]
  · right
    intro t ht
    by_contra hle
    push Not at hle
    exact ht₂ (hγ.2.1.Icc_subset h0 ht ⟨ht₂pos.le, hle⟩)

/-- **SG-32 main root.** -/
theorem sg32MainRoot : SG32MainRoot S :=
  ⟨weingartenBridge S, adaptedNullFrame S, nullNormalVariation S, b0EqChi S,
    trappedNormalDichotomy S⟩

end SG32Spec

end SingularityLab.Geometry
