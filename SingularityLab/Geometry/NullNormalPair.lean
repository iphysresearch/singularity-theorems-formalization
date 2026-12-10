import SingularityLab.Geometry.EnergyVariation

/-!
# SG-02 closeout 7d: rescaling of the null normal; the two future null normals

* **Rescaling** (`NullNormalPatch.rescale`, `k' = f k`, `f > 0` smooth): the null normal geodesic
  is affinely reparametrised, `γ'(t) = γ(f(y₀) t)` (`normalGeod_rescale`), the normal Jacobi
  fields correspond up to a tangential term (`normalJac_rescale`), hence
  `IsNullFocal P' y₀ b ↔ IsNullFocal P y₀ (f(y₀) b)` (`isNullFocal_rescale`); `II_{k'} = f II_k`
  (`rescale_secondFF`), so the null expansion `θ(0) = −Σ II_k(u_j,u_j)` only scales by `f(y₀) > 0`.
  No global normalisation of the null normal is used anywhere.
* **The two null normals** (`partner`): from a null normal patch `k`, a smooth second null normal
  `l` near any point with `g(k,l) = −1`; at each point every null normal vector is a multiple of `k`
  or of `l` (`null_normal_dichotomy`); `l` is future iff `k` is (`partner_future`).  All results of
  `NullFocal`/`EnergyVariation` hold for any null normal patch, hence for both branches.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-! ### Affine reparametrisation `t ↦ γ(c t)` -/

theorem vel_comp_mul (γ : ℝ → X) (c t : ℝ) :
    vel (E := E) (fun s => γ (c * s)) t = c • vel (E := E) γ (c * t) :=
  deriv_comp_mul_left (f := fun s => chartAt E (γ (c * t)) (γ s)) (c := c) (x := t)

namespace LorentzMetric

theorem riem_smul_smul (M : LorentzMetric E) (x u v w : E) (c : ℝ) :
    M.riem x u (c • v) (c • w) = (c * c) • M.riem x u v w := by
  simp only [riem, map_smul, _root_.smul_apply, mul_smul, smul_sub, smul_add]

end LorentzMetric

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

theorem covDA_comp_mul (γ : ℝ → X) (W : ℝ → E) (c t : ℝ) :
    S.covDA (fun s => γ (c * s)) (fun s => W (c * s)) t = c • S.covDA γ W (c * t) := by
  have h1 : rep (chartAt E (γ (c * t))) (fun s => γ (c * s)) (fun s => W (c * s)) =
      fun s => rep (chartAt E (γ (c * t))) γ W (c * s) := rfl
  simp only [covDA, LorentzMetric.covD]
  rw [h1, deriv_comp_mul_left (f := rep (chartAt E (γ (c * t))) γ W),
    deriv_comp_mul_left (f := fun s => chartAt E (γ (c * t)) (γ s))]
  simp only [map_smul, _root_.smul_apply, smul_add]

theorem IsSpacetimeGeodesic.comp_mul {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {c : ℝ} (hc : c ≠ 0) : S.IsSpacetimeGeodesic (fun s => γ (c * s)) ((c * ·) ⁻¹' I) := by
  have himg : (c * ·) ⁻¹' I = (fun s => c⁻¹ * s) '' I := by
    ext s
    constructor
    · intro h; exact ⟨c * s, h, by field_simp⟩
    · rintro ⟨r, hr, rfl⟩; simpa [mul_inv_cancel_left₀ hc] using hr
  refine ⟨hγ.1.preimage (continuous_const.mul continuous_id), ?_, ?_, fun t ht => ?_⟩
  · rw [himg]; exact hγ.2.1.image _ (continuous_const.mul continuous_id).continuousOn
  · obtain ⟨t, ht⟩ := hγ.2.2.1
    exact ⟨c⁻¹ * t, by simpa [mul_inv_cancel_left₀ hc] using ht⟩
  · obtain ⟨e, he, K, htK, hKI, hKe, hg⟩ := hγ.2.2.2 (c * t) ht
    refine ⟨e, he, (c * ·) ⁻¹' K, htK, preimage_mono hKI, fun s hs => hKe _ hs, ?_⟩
    have := (hg.comp_affine hc 0).1
    simp only [add_zero] at this
    exact this

/-- **Jacobi fields under affine reparametrisation**: `t ↦ J(c t)` is Jacobi along `t ↦ γ(c t)`. -/
theorem IsJacobiAlong.comp_mul {γ : ℝ → X} {I : Set ℝ} {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I)
    (c : ℝ) : S.IsJacobiAlong (fun s => γ (c * s)) (fun s => J (c * s)) ((c * ·) ⁻¹' I) := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hJ (c * t) ht
  have hcov : S.covDA (fun s => γ (c * s)) (fun s => J (c * s)) =
      fun s => c • S.covDA γ J (c * s) := funext fun s => S.covDA_comp_mul γ J c s
  have hlin : DifferentiableAt ℝ (fun s : ℝ => c * s) t := differentiableAt_id.const_mul c
  refine ⟨h1.comp t hlin, ?_, ?_⟩
  · rw [hcov]
    have : rep (chartAt E (γ (c * t))) (fun s => γ (c * s)) (fun s => c • S.covDA γ J (c * s)) =
        fun s => c • rep (chartAt E (γ (c * t))) γ (S.covDA γ J) (c * s) :=
      funext fun s => by simp [rep]
    rw [this]
    exact (h2.comp t hlin).const_smul c
  · rw [hcov, show (fun s => c • S.covDA γ J (c * s)) = fun s => (fun r => c • S.covDA γ J r) (c * s)
      from rfl, S.covDA_comp_mul γ (fun r => c • S.covDA γ J r) c t]
    have hsm := S.covDA_smul (γ := γ) (φ := fun _ => c) (V := S.covDA γ J) (t := c * t)
      (differentiableAt_const c) h2
    simp only [deriv_const, zero_smul, zero_add] at hsm
    rw [hsm]
    simp only [riemA] at h3 ⊢
    rw [vel_comp_mul, LorentzMetric.riem_smul_smul, ← mul_smul, ← smul_add, h3, smul_zero]

/-- **Maximal geodesics with rescaled initial velocity**: `geodAt p (c v) t = geodAt p v (c t)`. -/
theorem geodAt_smul (p : X) (v : E) {c : ℝ} (hc : c ≠ 0) :
    S.geodDom p (c • v) = (c * ·) ⁻¹' S.geodDom p v ∧
      EqOn (S.geodAt p (c • v)) (fun t => S.geodAt p v (c * t)) (S.geodDom p (c • v)) := by
  obtain ⟨h0, hp, hv, -, -⟩ := S.geodAt_spec p v
  obtain ⟨h0', hp', hv', -, hmax'⟩ := S.geodAt_spec p (c • v)
  have hσ := (S.geodAt_isGeodesic p v).comp_mul S hc
  have hτ := (S.geodAt_isGeodesic p (c • v)).comp_mul S (inv_ne_zero hc)
  obtain ⟨hsub1, heq1⟩ := hmax' _ _ hσ (by simpa using h0) (by simpa using hp)
    (by rw [vel_comp_mul, mul_zero, hv])
  obtain ⟨hsub2, -⟩ := (S.geodAt_spec p v).2.2.2.2 _ _ hτ (by simpa using h0')
    (by simpa using hp') (by rw [vel_comp_mul, mul_zero, hv', smul_smul, inv_mul_cancel₀ hc, one_smul])
  have hdom : S.geodDom p (c • v) = (c * ·) ⁻¹' S.geodDom p v := by
    refine Subset.antisymm (fun t ht => ?_) hsub1
    exact hsub2 (show c⁻¹ * (c * t) ∈ S.geodDom p (c • v) by rwa [inv_mul_cancel_left₀ hc])
  refine ⟨hdom, fun t ht => (heq1 (by rw [← hdom]; exact ht)).symm⟩

end LorentzSpacetime

/-! ### The two null normal directions (pointwise) -/

namespace IsLorentzian

variable {b : E →L[ℝ] E →L[ℝ] ℝ}

/-- **Exactly two null normal directions**: for a spacelike 2-plane `D(F₂)` of a 4-dimensional
Lorentzian space and two null normals `k, l` with `b(k,l) = −1`, every null normal vector is a
multiple of `k` or of `l`. -/
theorem null_normal_dichotomy (hb : IsLorentzian b) (hE : Module.finrank ℝ E = 4)
    [FiniteDimensional ℝ F₂] (hF : Module.finrank ℝ F₂ = 2) {D : F₂ →L[ℝ] E}
    (hD : Function.Injective D) {k l : E} (hkk : b k k = 0) (hll : b l l = 0) (hkl : b k l = -1)
    (hkD : ∀ u, b k (D u) = 0) (hlD : ∀ u, b l (D u) = 0) {n : E} (hnD : ∀ u, b n (D u) = 0)
    (hnn : b n n = 0) : (∃ α : ℝ, n = α • k) ∨ ∃ β : ℝ, n = β • l := by
  classical
  set B := Module.finBasisOfFinrankEq ℝ F₂ hF
  have hlk : b l k = -1 := by rw [hb.symm]; exact hkl
  have hli : LinearIndependent ℝ ![D (B 0), D (B 1), k, l] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_four] at hg
    have h3 : g 3 = 0 := by
      have := congrArg (b k) hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hkD, hkk, hkl] at this
      linarith
    have h2 : g 2 = 0 := by
      have := congrArg (b l) hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero, hlD, hll, hlk] at this
      linarith
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
    have hD0 : D (g 0 • B 0 + g 1 • B 1) = D 0 := by
      rw [map_zero D, map_add, map_smul, map_smul]; exact hg
    have hB := (Fintype.linearIndependent_iff.1 B.linearIndependent) ![g 0, g 1] (by
      simpa [Fin.sum_univ_two] using hD hD0)
    intro i
    fin_cases i
    · simpa using hB 0
    · simpa using hB 1
    · exact h2
    · exact h3
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hE])
  have hm0 : ∀ i, b (n + b n l • k + b n k • l) (![D (B 0), D (B 1), k, l] i) = 0 := by
    intro i
    fin_cases i <;>
      simp [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
        hkD, hlD, hnD, hkk, hll, hkl, hlk]
  have hm : n + b n l • k + b n k • l = 0 := hb.eq_zero_of_forall fun w => by
    have h := LinearMap.ext_on_range
      (f := ((b (n + b n l • k + b n k • l) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) (g := 0) hspan
      (fun i => by simpa using hm0 i)
    simpa using congrArg (fun F => F w) h
  obtain ⟨α, β, hn⟩ : ∃ α β : ℝ, n = α • k + β • l :=
    ⟨-b n l, -b n k, by rw [neg_smul, neg_smul, ← sub_eq_zero, ← hm]; abel⟩
  rw [hn, symm_form_comb hb.1, hkk, hll, hkl] at hnn
  have hαβ : α * β = 0 := by linarith
  rcases mul_eq_zero.1 hαβ with h | h
  · exact Or.inr ⟨β, by rw [hn, h, zero_smul, zero_add]⟩
  · exact Or.inl ⟨α, by rw [hn, h, zero_smul, add_zero]⟩

/-- Two null vectors with `b(k,l) < 0` lie in the same time cone. -/
theorem future_of_null_pair (hb : IsLorentzian b) {T k l : E} (hT : b T T < 0)
    (hkk : b k k = 0) (hll : b l l = 0) (hk0 : k ≠ 0) (hl0 : l ≠ 0) (hkl : b k l < 0)
    (hTk : b T k < 0) : b T l < 0 := by
  have hlk : b l k = b k l := hb.symm l k
  have hww : b (k + l) (k + l) < 0 := by
    simp only [map_add, _root_.add_apply, hkk, hll, hlk]; linarith
  have hw0 : k + l ≠ 0 := fun h => by rw [h] at hww; simp at hww
  have hTw : b T (k + l) < 0 := by
    rcases lt_trichotomy (b T (k + l)) 0 with h | h | h
    · exact h
    · exact absurd (hb.pos_of_perp_timelike hT h hw0) (not_lt.2 hww.le)
    · have hww' : b (-(k + l)) (-(k + l)) < 0 := by
        simp only [map_neg, _root_.neg_apply, neg_neg]; exact hww
      have h' : b T (-(k + l)) < 0 := by rw [map_neg, neg_lt_zero]; exact h
      have := cone_same hb hT hww' h' hkk.le hk0 hTk
      simp only [map_neg, _root_.neg_apply, map_add, _root_.add_apply,
        hkk, hlk] at this
      linarith
  have hwT : b (k + l) T < 0 := by rw [hb.symm]; exact hTw
  have hwl : b (k + l) l < 0 := by
    simp only [map_add, _root_.add_apply, hll]; linarith
  exact cone_same hb hww hT hwT hll.le hl0 hwl

end IsLorentzian

/-! ### Rescaling the null normal -/

namespace LorentzMetric

variable {M : LorentzMetric E}

namespace NullNormalPatch

variable (P : M.NullNormalPatch F₂)

/-- The patch with rescaled null normal `k' = f k` (`f > 0` smooth). -/
noncomputable def rescale (f : F₂ → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.V)
    (hpos : ∀ y ∈ P.V, 0 < f y) : M.NullNormalPatch F₂ where
  V := P.V
  isOpen_V := P.isOpen_V
  φ := P.φ
  k := fun y => f y • P.k y
  smooth_φ := P.smooth_φ
  smooth_k := hf.smul P.smooth_k
  finiteDimensional := P.finiteDimensional
  dim_two := P.dim_two
  immersion := P.immersion
  mem_U := P.mem_U
  spacelike := P.spacelike
  normal := fun y hy u => by simp [map_smul, P.normal y hy u]
  null := fun y hy => by simp [map_smul, P.null y hy]
  ne_zero := fun y hy => smul_ne_zero (hpos y hy).ne' (P.ne_zero y hy)

variable {f : F₂ → ℝ} {hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y}

theorem rescale_secondFF (y u v : F₂) :
    (P.rescale f hf hpos).secondFF y u v = f y * P.secondFF y u v := by
  simp [secondFF, rescale, map_smul]

theorem rescale_weingarten {y : F₂} (hy : y ∈ P.V) (u : F₂) :
    (P.rescale f hf hpos).weingarten y u = fderiv ℝ f y u • P.k y + f y • P.weingarten y u :=
  P.weingarten_rescale hy ((hf.contDiffAt (P.isOpen_V.mem_nhds hy)).differentiableAt (by simp)) u


/-- **The second null normal**: near any point of a null normal patch there is a smooth null
normal field `l` with `g(k,l) = −1` (projection of a fixed vector to the normal plane via the
inverse Gram matrix of the surface, then normalisation). -/
theorem exists_partner {y₀ : F₂} (hy₀ : y₀ ∈ P.V) :
    ∃ P₂ : M.NullNormalPatch F₂, P₂.V ⊆ P.V ∧ y₀ ∈ P₂.V ∧ P₂.φ = P.φ ∧
      ∀ y ∈ P₂.V, M.g (P.φ y) (P.k y) (P₂.k y) = -1 := by
  classical
  have := P.finiteDimensional
  set B := Module.finBasisOfFinrankEq ℝ F₂ P.dim_two
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hφ1 := P.smooth_φ.fderiv_of_isOpen P.isOpen_V htop
  have hgφ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => M.g (P.φ y)) P.V :=
    M.smooth.comp P.smooth_φ fun y hy => P.mem_U y hy
  have hG : ∀ {s : Set F₂} {A C : F₂ → E}, s ⊆ P.V → ContDiffOn ℝ (⊤ : ℕ∞) A s →
      ContDiffOn ℝ (⊤ : ℕ∞) C s → ContDiffOn ℝ (⊤ : ℕ∞) (fun y => M.g (P.φ y) (A y) (C y)) s :=
    fun hs hA hC => ((hgφ.mono hs).clm_apply hA).clm_apply hC
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : E, M.g (P.φ y₀) (P.k y₀) X₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact P.ne_zero y₀ hy₀ ((M.lorentz _ (P.mem_U y₀ hy₀)).eq_zero_of_forall h)
  -- tangent frame, Gram determinant, projection of `X₀` to the normal plane, second null normal
  obtain ⟨t₁, ht₁⟩ : ∃ t : F₂ → E, t = fun y => fderiv ℝ P.φ y (B 0) := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t : F₂ → E, t = fun y => fderiv ℝ P.φ y (B 1) := ⟨_, rfl⟩
  have hDt : ∀ y u, fderiv ℝ P.φ y u = B.repr u 0 • t₁ y + B.repr u 1 • t₂ y := fun y u => by
    rw [ht₁, ht₂]
    conv_lhs => rw [← B.sum_repr u]
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : F₂ → ℝ, Δ = fun y => M.g (P.φ y) (t₁ y) (t₁ y) * M.g (P.φ y) (t₂ y) (t₂ y) -
      M.g (P.φ y) (t₁ y) (t₂ y) * M.g (P.φ y) (t₁ y) (t₂ y) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : F₂ → ℝ, κ = fun y => M.g (P.φ y) (P.k y) X₀ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : F₂ → E, n = fun y => X₀ - (Δ y)⁻¹ •
      ((M.g (P.φ y) (t₂ y) (t₂ y) * M.g (P.φ y) X₀ (t₁ y) -
          M.g (P.φ y) (t₁ y) (t₂ y) * M.g (P.φ y) X₀ (t₂ y)) • t₁ y +
        (M.g (P.φ y) (t₁ y) (t₁ y) * M.g (P.φ y) X₀ (t₂ y) -
          M.g (P.φ y) (t₁ y) (t₂ y) * M.g (P.φ y) X₀ (t₁ y)) • t₂ y) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : F₂ → E, l = fun y =>
      (-(κ y)⁻¹) • (n y - (M.g (P.φ y) (n y) (n y) / (2 * κ y)) • P.k y) := ⟨_, rfl⟩
  set V₂ : Set F₂ := P.V ∩ (fun y => (Δ y, κ y)) ⁻¹' ({p : ℝ × ℝ | p.1 ≠ 0} ∩ {p | p.2 ≠ 0})
  have hV₂V : V₂ ⊆ P.V := inter_subset_left
  -- smoothness
  have ht₁s : ContDiffOn ℝ (⊤ : ℕ∞) t₁ P.V := by rw [ht₁]; exact hφ1.clm_apply contDiffOn_const
  have ht₂s : ContDiffOn ℝ (⊤ : ℕ∞) t₂ P.V := by rw [ht₂]; exact hφ1.clm_apply contDiffOn_const
  have hΔs : ContDiffOn ℝ (⊤ : ℕ∞) Δ P.V := by
    rw [hΔ]
    exact ((hG subset_rfl ht₁s ht₁s).mul (hG subset_rfl ht₂s ht₂s)).sub
      ((hG subset_rfl ht₁s ht₂s).mul (hG subset_rfl ht₁s ht₂s))
  have hκs : ContDiffOn ℝ (⊤ : ℕ∞) κ P.V := by
    rw [hκ]; exact hG subset_rfl P.smooth_k contDiffOn_const
  have hV₂o : IsOpen V₂ :=
    (hΔs.continuousOn.prodMk hκs.continuousOn).isOpen_inter_preimage P.isOpen_V
      ((isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const))
  have h1 := ht₁s.mono hV₂V
  have h2 := ht₂s.mono hV₂V
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : F₂ => X₀) V₂ := contDiffOn_const
  have hns : ContDiffOn ℝ (⊤ : ℕ∞) n V₂ := by
    rw [hn]
    refine contDiffOn_const.sub (((hΔs.mono hV₂V).inv fun y hy => hy.2.1).smul ?_)
    exact ((((hG hV₂V h2 h2).mul (hG hV₂V hc h1)).sub ((hG hV₂V h1 h2).mul (hG hV₂V hc h2))).smul
      h1).add ((((hG hV₂V h1 h1).mul (hG hV₂V hc h2)).sub ((hG hV₂V h1 h2).mul
        (hG hV₂V hc h1))).smul h2)
  have hls : ContDiffOn ℝ (⊤ : ℕ∞) l V₂ := by
    rw [hl]
    have hκ2 := hκs.mono hV₂V
    exact ((hκ2.inv fun y hy => hy.2.2).neg).smul (hns.sub (((hG hV₂V hns hns).div
      (contDiffOn_const.mul hκ2) fun y hy => mul_ne_zero two_ne_zero hy.2.2).smul
        (P.smooth_k.mono hV₂V)))
  -- pointwise algebra
  have key : ∀ y ∈ V₂, (∀ u, M.g (P.φ y) (l y) (fderiv ℝ P.φ y u) = 0) ∧
      M.g (P.φ y) (l y) (l y) = 0 ∧ M.g (P.φ y) (P.k y) (l y) = -1 := by
    intro y hy
    have hyV := hy.1
    have hΔ0 : Δ y ≠ 0 := hy.2.1
    have hκ0 : κ y ≠ 0 := hy.2.2
    have hs := M.symm (P.mem_U y hyV)
    have hk1 : M.g (P.φ y) (P.k y) (t₁ y) = 0 := by rw [ht₁]; exact P.normal y hyV _
    have hk2 : M.g (P.φ y) (P.k y) (t₂ y) = 0 := by rw [ht₂]; exact P.normal y hyV _
    have hkk : M.g (P.φ y) (P.k y) (P.k y) = 0 := P.null y hyV
    have hΔy : Δ y = M.g (P.φ y) (t₁ y) (t₁ y) * M.g (P.φ y) (t₂ y) (t₂ y) -
        M.g (P.φ y) (t₁ y) (t₂ y) * M.g (P.φ y) (t₁ y) (t₂ y) := by rw [hΔ]
    have hn1 : M.g (P.φ y) (n y) (t₁ y) = 0 := by
      simp only [hn, map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul]
      rw [hs (t₂ y) (t₁ y)]
      field_simp
      rw [hΔy]
      ring
    have hn2 : M.g (P.φ y) (n y) (t₂ y) = 0 := by
      simp only [hn, map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul]
      field_simp
      rw [hΔy]
      ring
    have hkn : M.g (P.φ y) (P.k y) (n y) = κ y := by
      simp only [hn, hκ, map_sub, map_add, map_smul, smul_eq_mul, hk1, hk2, mul_zero, add_zero,
        sub_zero]
    have hnk : M.g (P.φ y) (n y) (P.k y) = κ y := by rw [hs]; exact hkn
    have hl1 : M.g (P.φ y) (l y) (t₁ y) = 0 := by
      simp only [hl, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, hn1, hk1,
        mul_zero, sub_zero]
    have hl2 : M.g (P.φ y) (l y) (t₂ y) = 0 := by
      simp only [hl, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, hn2, hk2,
        mul_zero, sub_zero]
    refine ⟨fun u => ?_, ?_, ?_⟩
    · rw [hDt y u, map_add, map_smul, map_smul, hl1, hl2]; simp
    · simp only [hl, map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul, hnk, hkn,
        hkk]
      field_simp
      ring
    · simp only [hl, map_smul, map_sub, smul_eq_mul, hkn, hkk, mul_zero, sub_zero]
      field_simp
  -- the base point lies in the new patch
  have hy₀V₂ : y₀ ∈ V₂ := by
    refine ⟨hy₀, ?_, by simpa [hκ] using hX₀⟩
    show Δ y₀ ≠ 0
    have hs := M.symm (P.mem_U y₀ hy₀)
    have hp1 : 0 < M.g (P.φ y₀) (t₁ y₀) (t₁ y₀) := by
      rw [ht₁]; exact P.spacelike y₀ hy₀ _ (B.ne_zero 0)
    have hBli : LinearIndependent ℝ ![B 0, B 1] := by
      convert B.linearIndependent; ext i; fin_cases i <;> rfl
    set a := M.g (P.φ y₀) (t₁ y₀) (t₁ y₀)
    set c := M.g (P.φ y₀) (t₁ y₀) (t₂ y₀)
    have hw : a • B 1 - c • B 0 ≠ 0 := fun h => by
      have := (LinearIndependent.pair_iff.1 hBli) (-c) a (by rw [neg_smul, ← h]; abel)
      exact hp1.ne' this.2
    have hp := P.spacelike y₀ hy₀ _ hw
    rw [map_sub, map_smul, map_smul] at hp
    rw [show fderiv ℝ P.φ y₀ (B 1) = t₂ y₀ by rw [ht₂],
      show fderiv ℝ P.φ y₀ (B 0) = t₁ y₀ by rw [ht₁]] at hp
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul] at hp
    rw [hs (t₂ y₀) (t₁ y₀)] at hp
    have hp' : 0 < a * Δ y₀ := by simp only [hΔ]; nlinarith [hp]
    exact (pos_of_mul_pos_right hp' hp1.le).ne'
  refine ⟨⟨V₂, hV₂o, P.φ, l, P.smooth_φ.mono hV₂V, hls, P.finiteDimensional, P.dim_two,
    fun y hy => P.immersion y hy.1, fun y hy => P.mem_U y hy.1, fun y hy => P.spacelike y hy.1,
    fun y hy => (key y hy).1, fun y hy => (key y hy).2.1, fun y hy h => by
      have := (key y hy).2.2
      rw [h, map_zero] at this
      norm_num at this⟩, hV₂V, hy₀V₂, rfl, fun y hy => (key y hy).2.2⟩

end NullNormalPatch

end LorentzMetric

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

section rescale

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ} {hf : ContDiffOn ℝ (⊤ : ℕ∞) f P.V}
  {hpos : ∀ y ∈ P.V, 0 < f y}

/-- The rescaled null normal geodesic is the affine reparametrisation `t ↦ γ(f(y₀) t)`. -/
theorem normalGeod_rescale (y₀ : F₂) (hy₀ : y₀ ∈ P.V) :
    S.normalDom (P.rescale f hf hpos) y₀ = (f y₀ * ·) ⁻¹' S.normalDom P y₀ ∧
      EqOn (S.normalGeod (P.rescale f hf hpos) y₀) (fun t => S.normalGeod P y₀ (f y₀ * t))
        (S.normalDom (P.rescale f hf hpos) y₀) := by
  have h := S.geodAt_smul (e.symm (P.φ y₀))
    (trD e (chartAt E (e.symm (P.φ y₀))) (e.symm (P.φ y₀)) (P.k y₀)) (hpos y₀ hy₀).ne'
  rw [← map_smul] at h
  exact h

theorem normalGeod_rescale_eventually {y₀ : F₂} (hy₀ : y₀ ∈ P.V) {t : ℝ}
    (ht : t ∈ S.normalDom (P.rescale f hf hpos) y₀) :
    (fun s => S.normalGeod P y₀ (f y₀ * s)) =ᶠ[𝓝 t] S.normalGeod (P.rescale f hf hpos) y₀ :=
  Filter.mem_of_superset ((S.normalGeod_isGeodesic _ y₀).1.mem_nhds ht) fun _ hs =>
    ((S.normalGeod_rescale P y₀ hy₀).2 hs).symm

theorem normalGeod_rescale_vel {y₀ : F₂} (hy₀ : y₀ ∈ P.V) {t : ℝ}
    (ht : t ∈ S.normalDom (P.rescale f hf hpos) y₀) :
    vel (E := E) (S.normalGeod (P.rescale f hf hpos) y₀) t =
      f y₀ • vel (E := E) (S.normalGeod P y₀) (f y₀ * t) :=
  (vel_congr (S.normalGeod_rescale_eventually P hy₀ ht)).symm.trans (vel_comp_mul _ _ _)

/-- **Normal Jacobi fields of the rescaled patch**: `J'(t) = J(c t) + (Df(v)/c) t γ'(t)` with
`c = f(y₀)` — the original field reparametrised, plus a tangential term. -/
theorem normalJac_rescale {y₀ : F₂} (hy₀ : y₀ ∈ P.V) (v : F₂) :
    EqOn (S.normalJac (P.rescale f hf hpos) y₀ v)
      (fun t => S.normalJac P y₀ v (f y₀ * t) +
        (fderiv ℝ f y₀ v / f y₀) • ((t - 0) • vel (S.normalGeod (P.rescale f hf hpos) y₀) t))
      (S.normalDom (P.rescale f hf hpos) y₀) := by
  set P' := P.rescale f hf hpos
  set c := f y₀
  have hc : c ≠ 0 := (hpos y₀ hy₀).ne'
  have hy₀' : y₀ ∈ P'.V := hy₀
  have hγ' := S.normalGeod_isGeodesic P' y₀
  obtain ⟨hI', hEq⟩ := S.normalGeod_rescale P y₀ hy₀ (hf := hf) (hpos := hpos)
  obtain ⟨hJ, hJ0, hDJ0⟩ := S.normalJac_spec P hy₀ v
  obtain ⟨hJ', hJ'0, hDJ'0⟩ := S.normalJac_spec P' hy₀' v
  obtain ⟨h0', hsrc', -, hvel'⟩ := S.normalGeod_zero P' hy₀'
  set γ := S.normalGeod P y₀
  set γ' := S.normalGeod P' y₀
  set I' := S.normalDom P' y₀
  set J := S.normalJac P y₀ v
  have hloc : ∀ t ∈ I', (fun s => γ (c * s)) =ᶠ[𝓝 t] γ' := fun t ht =>
    S.normalGeod_rescale_eventually P hy₀ ht
  have hJc : S.IsJacobiAlong γ' (fun s => J (c * s)) I' := by
    intro t ht
    have h := (IsJacobiAlong.comp_mul S hJ c) t (by rw [← hI']; exact ht)
    exact JacobiAt.congr_curve S (hloc t ht) h
  obtain ⟨hT, hDT⟩ := hγ'.jacobi_tangent S 0
  set K : Fin 2 → ℝ → E := ![fun s => J (c * s), fun t => (t - 0) • vel γ' t]
  set a : Fin 2 → ℝ := ![1, fderiv ℝ f y₀ v / c]
  obtain ⟨hKs, hDKs⟩ := IsJacobiAlong.sum S hγ' Finset.univ a (J := K) (fun j _ => by
    fin_cases j
    · exact hJc
    · exact hT)
  have hfun : (fun τ => ∑ j ∈ Finset.univ, a j • K j τ) = fun t => J (c * t) +
      (fderiv ℝ f y₀ v / c) • ((t - 0) • vel γ' t) := funext fun τ => by
    simp [a, K, Fin.sum_univ_two]
  have hDK0 := hDKs 0 h0'
  rw [hfun] at hKs hDK0
  simp only [Fin.sum_univ_two, a, K, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul] at hDK0
  have hγ0 : γ' 0 = γ 0 := by simpa using hEq h0'
  have hinj := trD_injective (chart_mem_atlas E (γ' 0)) he (mem_chart_source E _) hsrc'
  refine IsJacobiAlong.eqOn S hγ' hγ'.1 hγ'.2.1 subset_rfl hJ' hKs h0' ?_ ?_
  · apply hinj
    change rep e γ' (S.normalJac P' y₀ v) 0 = trD _ e (γ' 0) (J (c * 0) + _)
    rw [hJ'0, mul_zero, sub_zero, zero_smul, smul_zero, add_zero]
    change fderiv ℝ P.φ y₀ v = _
    rw [← hJ0]
    simp only [rep, hγ0]
  · apply hinj
    change rep e γ' (S.covDA γ' (S.normalJac P' y₀ v)) 0 = trD _ e (γ' 0) (S.covDA γ' _ 0)
    rw [hDJ'0, hDK0, ← S.covDA_congr_curve (hloc 0 h0'), S.covDA_comp_mul, hDT 0 h0', mul_zero]
    have e1 : trD (chartAt E (γ' 0)) e (γ' 0) (S.covDA γ J 0) = P.weingarten y₀ v := by
      rw [hγ0]; exact hDJ0
    have e2 : trD (chartAt E (γ' 0)) e (γ' 0) (vel γ' 0) = c • P.k y₀ := hvel'
    rw [LorentzMetric.NullNormalPatch.rescale_weingarten P hy₀]
    simp only [map_add, map_smul, e1, e2, smul_smul, div_mul_cancel₀ _ hc]
    abel

/-- **Focal points are independent of the normalisation of the null normal** (up to the affine
parameter): `IsNullFocal P' y₀ b ↔ IsNullFocal P y₀ (f(y₀) b)`. -/
theorem isNullFocal_rescale {y₀ : F₂} (hy₀ : y₀ ∈ P.V) {b : ℝ} :
    S.IsNullFocal (P.rescale f hf hpos) y₀ b ↔ S.IsNullFocal P y₀ (f y₀ * b) := by
  have hc0 := hpos y₀ hy₀
  have hc : f y₀ ≠ 0 := hc0.ne'
  have hI' := (S.normalGeod_rescale P y₀ hy₀ (hf := hf) (hpos := hpos)).1
  constructor
  · rintro ⟨-, hb, hbI, v, hv, μ, hμ⟩
    refine ⟨hy₀, mul_pos hc0 hb, by rw [hI'] at hbI; exact hbI, v, hv,
      μ * f y₀ - fderiv ℝ f y₀ v * b, ?_⟩
    have hJb := S.normalJac_rescale P hy₀ v hbI
    simp only at hJb
    rw [hJb, S.normalGeod_rescale_vel P hy₀ hbI] at hμ
    rw [eq_sub_of_add_eq hμ]
    simp only [smul_smul, ← sub_smul]
    congr 1
    field_simp
    ring
  · rintro ⟨-, hb, hbI, v, hv, ν, hν⟩
    have hbI' : b ∈ S.normalDom (P.rescale f hf hpos) y₀ := by rw [hI']; exact hbI
    refine ⟨hy₀, pos_of_mul_pos_right hb hc0.le, hbI', v, hv,
      (ν + fderiv ℝ f y₀ v * b) / f y₀, ?_⟩
    have hJb := S.normalJac_rescale P hy₀ v hbI'
    simp only at hJb
    rw [hJb, S.normalGeod_rescale_vel P hy₀ hbI', hν]
    simp only [smul_smul, ← add_smul]
    congr 1
    field_simp
    ring

end rescale

section future

variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

/-- **Future null normal patch**: `k` is future directed for the time orientation of the
space-time (chart form, `g(T, k) < 0`). -/
def IsFutureNullPatch (P : (S.metric e he).NullNormalPatch F₂) : Prop :=
  ∀ y ∈ P.V, (S.metric e he).g (P.φ y) (S.timeField e he (P.φ y)) (P.k y) < 0

/-- The chart condition is the intrinsic future direction of the null normal geodesic. -/
theorem isFutureVec_normalGeod_iff (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂}
    (hy₀ : y₀ ∈ P.V) :
    S.IsFutureVec (S.normalGeod P y₀ 0) (vel (S.normalGeod P y₀) 0) ↔
      (S.metric e he).g (P.φ y₀) (S.timeField e he (P.φ y₀)) (P.k y₀) < 0 := by
  obtain ⟨-, hsrc, hpos, hvel⟩ := S.normalGeod_zero P hy₀
  have hgv : S.gA (S.normalGeod P y₀) (vel (S.normalGeod P y₀)) (vel (S.normalGeod P y₀)) 0 = 0 := by
    rw [S.gA_chart he hsrc, hpos, hvel]; exact P.null y₀ hy₀
  have hv0 : vel (E := E) (S.normalGeod P y₀) 0 ≠ 0 := fun h => P.ne_zero y₀ hy₀ (by
    rw [← hvel]; simp [rep, h])
  rw [S.isFutureVec_iff_chart hgv.le hv0 he hsrc, hpos]
  exact Iff.of_eq (by rw [show trD (chartAt E _) e _ (vel (S.normalGeod P y₀) 0) = P.k y₀ from hvel])

/-- **The two future null normals of a spacelike 2-surface**: for a future null normal patch `k`
and any point `y₀`, there is a future null normal patch `l` of the same surface near `y₀` with
`g(k,l) = −1`; at every point of it, every future null normal vector is a positive multiple of
`k` or of `l`.  Every result stated for a null normal patch therefore covers both branches. -/
theorem exists_future_partner (P : (S.metric e he).NullNormalPatch F₂)
    (hfut : S.IsFutureNullPatch P) {y₀ : F₂} (hy₀ : y₀ ∈ P.V) :
    ∃ P₂ : (S.metric e he).NullNormalPatch F₂, P₂.V ⊆ P.V ∧ y₀ ∈ P₂.V ∧ P₂.φ = P.φ ∧
      S.IsFutureNullPatch P₂ ∧ (∀ y ∈ P₂.V, (S.metric e he).g (P.φ y) (P.k y) (P₂.k y) = -1) ∧
      ∀ y ∈ P₂.V, ∀ n : E, (∀ u, (S.metric e he).g (P.φ y) n (fderiv ℝ P.φ y u) = 0) →
        (S.metric e he).g (P.φ y) n n = 0 →
        (S.metric e he).g (P.φ y) (S.timeField e he (P.φ y)) n < 0 →
        (∃ α : ℝ, 0 < α ∧ n = α • P.k y) ∨ ∃ β : ℝ, 0 < β ∧ n = β • P₂.k y := by
  obtain ⟨P₂, hsub, hy₂, hφ, hkl⟩ := P.exists_partner hy₀
  have := P.finiteDimensional
  have hE : Module.finrank ℝ E = 4 := Fact.out
  have hdata : ∀ y ∈ P₂.V, IsLorentzian ((S.metric e he).g (P.φ y)) ∧
      (S.metric e he).g (P.φ y) (S.timeField e he (P.φ y)) (S.timeField e he (P.φ y)) < 0 ∧
      (S.metric e he).g (P.φ y) (P₂.k y) (P₂.k y) = 0 ∧
      ∀ u, (S.metric e he).g (P.φ y) (P₂.k y) (fderiv ℝ P.φ y u) = 0 := fun y hy => by
    refine ⟨(S.metric e he).lorentz _ (P.mem_U y (hsub hy)),
      S.timeField_timelike e he _ (S.φ_mem_target P (hsub hy)), ?_, ?_⟩
    · have := P₂.null y hy; rwa [hφ] at this
    · intro u; have := P₂.normal y hy u; rwa [hφ] at this
  have hfut₂ : S.IsFutureNullPatch P₂ := fun y hy => by
    obtain ⟨hb, hT, hll, -⟩ := hdata y hy
    rw [hφ]
    exact hb.future_of_null_pair hT (P.null y (hsub hy)) hll (P.ne_zero y (hsub hy))
      (P₂.ne_zero y hy) (by rw [hkl y hy]; norm_num) (hfut y (hsub hy))
  refine ⟨P₂, hsub, hy₂, hφ, hfut₂, hkl, fun y hy n hnD hnn hTn => ?_⟩
  obtain ⟨hb, hT, hll, hlD⟩ := hdata y hy
  have hTk := hfut y (hsub hy)
  have hTl : (S.metric e he).g (P.φ y) (S.timeField e he (P.φ y)) (P₂.k y) < 0 := by
    have := hfut₂ y hy; rwa [hφ] at this
  rcases hb.null_normal_dichotomy hE P.dim_two (P.immersion y (hsub hy)) (P.null y (hsub hy)) hll
      (hkl y hy) (P.normal y (hsub hy)) hlD hnD hnn with ⟨α, hα⟩ | ⟨β, hβ⟩
  · refine Or.inl ⟨α, ?_, hα⟩
    rw [hα, map_smul, smul_eq_mul] at hTn
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) hTk.le]
  · refine Or.inr ⟨β, ?_, hβ⟩
    rw [hβ, map_smul, smul_eq_mul] at hTn
    by_contra h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) hTl.le]

end future

end LorentzSpacetime

end SingularityLab.Geometry
