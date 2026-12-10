import SingularityLab.Geometry.C2NullFamily

/-!
# SG-25 §3: the uniform second-order estimate of the corrected energy

For each fixed `u` the actual radial energy `r ↦ e(r,u,t)` has the actual derivatives
`e_r = 2 g(P,U)`, `e_rr = 2[g(P,P) − g(R(U,W)W,U)]` on the common box (`AuxEnergyProps`), and
`e_rr` is jointly continuous in `(r,u,t)`.  On the compact `[−η/2,η/2]² × [a,b]` it is uniformly
continuous; two applications of the one-dimensional mean value inequality along `r ∈ [0,s]` at
`u = s/2` give `|corrEnergy(s,t) − s² Q(t)| ≤ ε s²` uniformly in `t ∈ [a,b]`.  No second
`s`-derivative of `corrEnergy`, no joint `C²` of any family and no regularity of `V`, `Z` beyond
`C1Along` is used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

theorem abs_le_of_mem_uIcc_zero {x s : ℝ} (hx : x ∈ uIcc 0 s) : |x| ≤ |s| := by
  rcases le_total 0 s with h | h
  · rw [uIcc_of_le h] at hx
    rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
  · rw [uIcc_of_ge h] at hx
    rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]

/-- Scalar second-order bound from two actual derivatives on `[0,s]` (either sign of `s`). -/
theorem taylor2_bound_uIcc {F F₁ F₂ : ℝ → ℝ} {s m ε : ℝ}
    (hF : ∀ r ∈ uIcc 0 s, HasDerivAt F (F₁ r) r)
    (hF₁ : ∀ r ∈ uIcc 0 s, HasDerivAt F₁ (F₂ r) r)
    (hb : ∀ r ∈ uIcc 0 s, |F₂ r - 2 * m| ≤ ε) :
    |F s - F 0 - s * F₁ 0 - m * s ^ 2| ≤ ε * s ^ 2 := by
  have hK : Convex ℝ (uIcc (0 : ℝ) s) := convex_uIcc 0 s
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) s := left_mem_uIcc
  have hs : s ∈ uIcc (0 : ℝ) s := right_mem_uIcc
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hb 0 h0)
  have hd1 : ∀ x ∈ uIcc (0 : ℝ) s, HasDerivAt (fun y => F₁ y - F₁ 0 - 2 * m * y)
      (F₂ x - 2 * m) x := by
    intro x hx
    exact (((hF₁ x hx).sub_const (F₁ 0)).fun_sub ((hasDerivAt_id' x).const_mul (2 * m))).congr_deriv
      (by ring)

  have h1 : ∀ x ∈ uIcc (0 : ℝ) s, |F₁ x - F₁ 0 - 2 * m * x| ≤ ε * |s| := by
    intro x hx
    have h := hK.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => F₁ y - F₁ 0 - 2 * m * y) (f' := fun y => F₂ y - 2 * m) (C := ε)
      (fun y hy => (hd1 y hy).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hb y hy) h0 hx
    simp only [Real.norm_eq_abs, sub_zero, mul_zero, sub_self] at h
    calc |F₁ x - F₁ 0 - 2 * m * x| ≤ ε * |x| := h
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hx) hε0
  have hd0 : ∀ x ∈ uIcc (0 : ℝ) s, HasDerivAt (fun y => F y - F 0 - y * F₁ 0 - m * y ^ 2)
      (F₁ x - F₁ 0 - 2 * m * x) x := by
    intro x hx
    exact ((((hF x hx).sub_const (F 0)).fun_sub ((hasDerivAt_id' x).mul_const (F₁ 0))).fun_sub
      ((hasDerivAt_pow 2 x).const_mul m)).congr_deriv
      (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)

  have h2 := hK.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => F y - F 0 - y * F₁ 0 - m * y ^ 2) (f' := fun y => F₁ y - F₁ 0 - 2 * m * y)
    (C := ε * |s|) (fun y hy => (hd0 y hy).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact h1 y hy) h0 hs
  simp only [Real.norm_eq_abs, sub_zero, zero_mul, sub_self] at h2

  have hsq : |s| * |s| = s ^ 2 := by rw [abs_mul_abs_self, sq]
  calc |F s - F 0 - s * F₁ 0 - m * s ^ 2| ≤ ε * |s| * |s| := by simpa using h2
    _ = ε * s ^ 2 := by rw [mul_assoc, hsq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- **§3 uniform second-order energy estimate** (`CorrEnergyUniform`). -/
theorem corrEnergyUniform : SG25Spec.CorrEnergyUniform (E := E) (X := X) := by
  intro S γ I V Z a b hγ hab habI hV hZ hnull hDV ε hε
  obtain ⟨η, L, R, hη, hLa, hbR, hLR, hbox⟩ := S.aux_uniform hγ hV hZ hab habI
  have hE := S.auxEnergyProps hγ hV hZ hη hLR hbox
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKc : IsCompact (Icc (-(η / 2)) (η / 2) ×ˢ (Icc (-(η / 2)) (η / 2) ×ˢ Icc a b)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKsub : Icc (-(η / 2)) (η / 2) ×ˢ (Icc (-(η / 2)) (η / 2) ×ˢ Icc a b) ⊆
      Ioo (-η) η ×ˢ (Ioo (-η) η ×ˢ Ioo L R) := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hab_sub hp.2.2⟩
  have huc := hKc.uniformContinuousOn_of_continuous (hE.2.2.2.2.2.mono hKsub)
  obtain ⟨δ₁, hδ₁, hδ₁K⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min (η / 2) δ₁, lt_min (by linarith) hδ₁, fun s hs t ht => ?_⟩
  have hs₀ : |s| < η / 2 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs₁ : |s| < δ₁ := lt_of_lt_of_le hs (min_le_right _ _)
  have hs2 : |s / 2| ≤ |s| := by
    rw [abs_div, abs_two]; linarith [abs_nonneg s]
  have hu : s / 2 ∈ Ioo (-η) η := by
    have := abs_lt.1 (lt_of_le_of_lt hs2 hs₀); constructor <;> linarith [this.1, this.2]
  have htLR := hab_sub ht
  have hrmem : ∀ r ∈ uIcc (0 : ℝ) s, r ∈ Ioo (-η) η := fun r hr => by
    have := abs_lt.1 (lt_of_le_of_lt (abs_le_of_mem_uIcc_zero hr) hs₀)
    constructor <;> linarith [this.1, this.2]
  have hF : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun ρ => S.auxEnergy γ V Z ρ (s / 2) t)
      (2 * SG23Spec.gPU S γ (auxField V Z (s / 2)) r t) r :=
    fun r hr => (hE.1 (s / 2) hu t htLR r (hrmem r hr)).1
  have hF₁ : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt (fun ρ => 2 * SG23Spec.gPU S γ (auxField V Z (s / 2)) ρ t)
      (2 * SG23Spec.gSecond S γ (auxField V Z (s / 2)) r t) r :=
    fun r hr => (hE.1 (s / 2) hu t htLR r (hrmem r hr)).2
  have hq := hE.2.2.1 t htLR
  have hb : ∀ r ∈ uIcc (0 : ℝ) s,
      |2 * SG23Spec.gSecond S γ (auxField V Z (s / 2)) r t - 2 * S.indexDensity γ V t| ≤ ε := by
    intro r hr
    have hr' := abs_le_of_mem_uIcc_zero hr
    have hx : ((r, (s / 2, t)) : ℝ × ℝ × ℝ) ∈
        Icc (-(η / 2)) (η / 2) ×ˢ (Icc (-(η / 2)) (η / 2) ×ˢ Icc a b) :=
      ⟨abs_le.1 (le_of_lt (lt_of_le_of_lt hr' hs₀)),
        abs_le.1 (le_of_lt (lt_of_le_of_lt hs2 hs₀)), ht⟩
    have hy : (((0 : ℝ), ((0 : ℝ), t)) : ℝ × ℝ × ℝ) ∈
        Icc (-(η / 2)) (η / 2) ×ˢ (Icc (-(η / 2)) (η / 2) ×ˢ Icc a b) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ht⟩
    have hd : dist ((r, (s / 2, t)) : ℝ × ℝ × ℝ) ((0 : ℝ), ((0 : ℝ), t)) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self, sub_zero,
        sub_zero]
      refine max_lt (lt_of_le_of_lt hr' hs₁) (max_lt (lt_of_le_of_lt hs2 hs₁) hδ₁)
    have h := hδ₁K _ hx _ hy hd
    rw [Real.dist_eq] at h
    rw [← hq]
    exact h.le
  have hmain := taylor2_bound_uIcc hF hF₁ hb
  obtain ⟨he0, hp0, -⟩ := hE.2.1 (s / 2) hu t htLR
  have key : S.auxEnergy γ V Z s (s / 2) t - s ^ 2 * S.corrDensity γ V Z t =
      S.auxEnergy γ V Z s (s / 2) t - S.auxEnergy γ V Z 0 (s / 2) t -
        s * (2 * SG23Spec.gPU S γ (auxField V Z (s / 2)) 0 t) -
        S.indexDensity γ V t * s ^ 2 := by
    rw [he0, hp0, hnull t ht, hDV t ht]
    simp only [corrDensity]
    ring
  show |S.auxEnergy γ V Z s (s / 2) t - s ^ 2 * S.corrDensity γ V Z t| ≤ ε * s ^ 2
  rw [key]
  exact hmain

end LorentzSpacetimeC2

end SingularityLab.Geometry
