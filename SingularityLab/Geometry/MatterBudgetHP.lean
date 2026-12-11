import SingularityLab.Geometry.MatterConvergence
import SingularityLab.Geometry.FiniteBudgetHP
import SingularityLab.Geometry.TrappedSurface

/-!
# SG-10 C: matter index cost, matter budget predicates, three-branch HP condition
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)
variable {T : StressTensorField (E := E) (X := X)}

/-! ### Bridge -/

theorem fluxT_eq_ricA_null_pointwise {κ Λ : ℝ}
    (hefe : S.EinsteinEquation T κ Λ) {γ : ℝ → X}
    (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0) (t : ℝ) :
    κ * fluxT T γ t = S.ricA γ t := by
  have hy := S.met_mem_U (γ t)
  have hefe_t := hefe _ (chart_mem_atlas E (γ t)) _ hy
  have key := S.fluxT_eq_ricA_null hy hefe_t (vel γ t) (hnull t)
  simp only [ricA, met, fluxT, matterFormA]; linarith [key]

theorem halfQ_fluxT_eq {κ Λ : ℝ} (_hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0) (a R : ℝ) :
    κ * halfQ (fluxT T γ) a R = halfQ (S.ricA γ) a R := by
  simp only [halfQ]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext t
  linear_combination MatrixODE.bumpAt a R t ^ 2 * S.fluxT_eq_ricA_null_pointwise hefe hnull t

/-! ### Matter index cost and budget predicates -/

/-- **Matter index cost**: `d * E(a,R) − κ * Q⁺_{F_T}(a,R)`. -/
noncomputable def matterIndexCost (d : ℕ) (T : StressTensorField (E := E) (X := X)) (κ : ℝ)
    (γ : ℝ → X) (a R : ℝ) : ℝ :=
  d * plateauEnergy a R - κ * halfQ (fluxT T γ) a R

theorem matterIndexCost_eq_indexCost {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} (hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0) (a R : ℝ) :
    matterIndexCost 2 T κ γ a R = indexCost 2 (S.ricA γ) a R := by
  simp only [matterIndexCost, indexCost]
  linarith [S.halfQ_fluxT_eq hκ hefe hnull a R]

/-- **Matter plateau focusing budget**: `∃ R > 0, matterIndexCost d T κ γ a R < -θ`. -/
def matterPlateauFocusingBudget (d : ℕ) (T : StressTensorField (E := E) (X := X)) (κ : ℝ)
    (γ : ℝ → X) (a θ : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ matterIndexCost d T κ γ a R < -θ

def hasMatterNullFiniteBudget {Sg : Set X} (P : S.SpacelikePatch Sg F2)
    (T : StressTensorField (E := E) (X := X)) (κ : ℝ) : Prop :=
  ∀ y ∈ P.V, ∀ k : E, (S.metric P.e P.he).g (P.φ y) k k = 0 →
    (∀ w, (S.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
    (S.metric P.e P.he).g (P.φ y) (S.timeField P.e P.he (P.φ y)) k < 0 →
    ∀ u : Fin 2 → F2, (∀ i j, (S.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) →
    S.IsSpacetimeGeodesic (S.geodAt (P.e.symm (P.φ y))
      (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)) univ →
    ∃ R : ℝ, 0 < R ∧
      matterIndexCost 2 T κ (S.geodAt (P.e.symm (P.φ y))
        (trD P.e (chartAt E (P.e.symm (P.φ y))) (P.e.symm (P.φ y)) k)) 0 R <
        ∑ i, S.secondFFv (he := P.he) P.φ y k (u i) (u i)

def TrappedSurfaceMatterBudget (Sg : Set X) (T : StressTensorField (E := E) (X := X))
    (κ : ℝ) : Prop :=
  ∀ P : S.SpacelikePatch Sg F2, P.IsTrappedPatch → S.hasMatterNullFiniteBudget P T κ

def ReconvergingMatterBudget (T : StressTensorField (E := E) (X := X)) (κ : ℝ) (p : X) : Prop :=
  ∀ k : E, S.CCone p k → (S.met p).g (chartAt E p p) k k = 0 →
  ∀ (l : ℝ → E) (f : Fin 2 → ℝ → E) (J : Fin 2 → ℝ → E),
    S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
    (∀ j, S.IsJacobiAlong (S.geodAt p k) (J j) (S.geodDom p k)) →
    (∀ j, J j 0 = 0) → (∀ j, S.covDA (S.geodAt p k) (J j) 0 = f j 0) →
    S.IsSpacetimeGeodesic (S.geodAt p k) univ →
    ∀ t₁, t₁ ∈ S.geodDom p k → 0 < t₁ →
      (S.jacobiMatA (S.geodAt p k) f J t₁).det ≠ 0 →
      theta (S.jacobiMatA (S.geodAt p k) f J t₁) (S.jacobiMatA' (S.geodAt p k) f J t₁) < 0 →
      matterPlateauFocusingBudget 2 T κ (S.geodAt p k) t₁
        (theta (S.jacobiMatA (S.geodAt p k) f J t₁) (S.jacobiMatA' (S.geodAt p k) f J t₁))

/-! ### Budget implications under EFE -/

theorem hasMatterNullFiniteBudget.implies {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {Sg : Set X} (P : S.SpacelikePatch Sg F2)
    (h : S.hasMatterNullFiniteBudget P T κ) : P.HasNullFiniteBudget := by
  intro y hy k hk0 hkN hkT u hon hγ
  obtain ⟨R, hR, hbud⟩ := h y hy k hk0 hkN hkT u hon hγ
  obtain ⟨hCC, hhvv⟩ := normal_cCone P hy hk0 hkT
  obtain ⟨-, hnullAll⟩ := geodAt_null_of_univ hCC hhvv hγ
  rw [matterIndexCost_eq_indexCost S hκ hefe hnullAll 0 R] at hbud
  exact ⟨R, hR, hbud⟩

theorem HasNullFiniteBudget.implies_matter {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {Sg : Set X} (P : S.SpacelikePatch Sg F2)
    (h : P.HasNullFiniteBudget) : S.hasMatterNullFiniteBudget P T κ := by
  intro y hy k hk0 hkN hkT u hon hγ
  obtain ⟨R, hR, hbud⟩ := h y hy k hk0 hkN hkT u hon hγ
  obtain ⟨hCC, hhvv⟩ := normal_cCone P hy hk0 hkT
  obtain ⟨-, hnullAll⟩ := geodAt_null_of_univ hCC hhvv hγ
  refine ⟨R, hR, ?_⟩
  rw [matterIndexCost_eq_indexCost S hκ hefe hnullAll 0 R]
  exact hbud

theorem ReconvergingMatterBudget.implies {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {p : X}
    (h : S.ReconvergingMatterBudget T κ p) : S.ReconvergingFiniteBudget p := by
  intro k hC hvv l f J hF hJ hJ0 hDJ0 hγ t₁ ht₁ hpos hdet hθ
  obtain ⟨R, hR, hbud⟩ := h k hC hvv l f J hF hJ hJ0 hDJ0 hγ t₁ ht₁ hpos hdet hθ
  obtain ⟨-, hnullAll⟩ := geodAt_null_of_univ hC hvv hγ
  rw [matterIndexCost_eq_indexCost S hκ hefe hnullAll t₁ R] at hbud
  exact ⟨R, hR, hbud⟩

/-! ### Three-branch matter HP condition -/

def HPMatterBudgetTrappingCondition (T : StressTensorField (E := E) (X := X)) (κ : ℝ) : Prop :=
  (∃ Sg : Set X, S.IsClosedTrappedSurface Sg ∧ S.TrappedSurfaceMatterBudget Sg T κ) ∨
    (∃ p : X, S.IsPastReconvergingCone p ∧ S.rev.ReconvergingMatterBudget T κ p) ∨
      ∃ Sg : Set X, S.IsCompactSpacelikeHypersurface Sg

def HPMatterBudgetTrappingConditionDual (T : StressTensorField (E := E) (X := X)) (κ : ℝ) : Prop :=
  (∃ Sg : Set X, S.IsClosedPastTrappedSurface Sg ∧ S.rev.TrappedSurfaceMatterBudget Sg T κ) ∨
    ∃ p : X, S.IsFutureReconvergingCone p ∧ S.ReconvergingMatterBudget T κ p


/-! ### Conversion to the SG-09 finite-budget trapping conditions and the matter roots -/

section Roots

variable {S}

/-- Under the full Einstein equation and `κ > 0`, the matter surface budget is the SG-09 surface
finite budget. -/
theorem TrappedSurfaceMatterBudget.implies_finiteBudget {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {Sg : Set X}
    (h : S.TrappedSurfaceMatterBudget Sg T κ) : S.TrappedSurfaceFiniteBudget Sg :=
  fun P hP => hasMatterNullFiniteBudget.implies S hκ hefe P (h P hP)

/-- The three-branch matter trigger gives the SG-09 three-branch finite-budget trigger.  The past
reconverging branch uses `S.rev`, whose metric and Einstein equation are those of `S`. -/
theorem HPMatterBudgetTrappingCondition.implies_finiteBudget {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (h : S.HPMatterBudgetTrappingCondition T κ) :
    S.HPFiniteBudgetTrappingCondition := by
  have hefe' : S.rev.EinsteinEquation T κ Λ := hefe
  rcases h with ⟨Sg, hSg, hbud⟩ | ⟨p, hp, hbud⟩ | ⟨Sg, hSg⟩
  · exact Or.inl ⟨Sg, hSg, TrappedSurfaceMatterBudget.implies_finiteBudget hκ hefe hbud⟩
  · exact Or.inr (Or.inl ⟨p, hp, ReconvergingMatterBudget.implies S.rev hκ hefe' hbud⟩)
  · exact Or.inr (Or.inr ⟨Sg, hSg⟩)

/-- The time-dual matter trigger gives the SG-09 dual finite-budget trigger. -/
theorem HPMatterBudgetTrappingConditionDual.implies_finiteBudget {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (h : S.HPMatterBudgetTrappingConditionDual T κ) :
    S.HPFiniteBudgetTrappingConditionDual := by
  have hefe' : S.rev.EinsteinEquation T κ Λ := hefe
  rcases h with ⟨Sg, hSg, hbud⟩ | ⟨p, hp, hbud⟩
  · exact Or.inl ⟨Sg, hSg, TrappedSurfaceMatterBudget.implies_finiteBudget hκ hefe' hbud⟩
  · exact Or.inr ⟨p, hp, ReconvergingMatterBudget.implies S hκ hefe hbud⟩

/-- **SG-10 main root**: full Einstein equation, `κ > 0`, chronology, the timelike and null matter
averages, causal genericity and the three-branch matter trigger imply causal incompleteness.  The
proof converts each matter hypothesis to its SG-09 counterpart and calls the SG-09 root. -/
theorem hawking_penrose_matterBudget {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    (hchr : S.IsChronological) (htl : S.TimelikeMatterPlateauAverage T κ Λ)
    (hnl : S.NullMatterPlateauAverage T) (hgen : S.CausalGeneric)
    (htrap : S.HPMatterBudgetTrappingCondition T κ) : ¬ S.IsCausallyComplete :=
  hawking_penrose_finiteBudget hchr (htl.implies_timelikePlateauAverage hefe)
    ((nullMatter_iff_nullPlateau hκ hefe).1 hnl) hgen (htrap.implies_finiteBudget hκ hefe)

/-- **SG-10 dual root**: the same with the time-dual matter trigger. -/
theorem hawking_penrose_matterBudget_dual {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (hchr : S.IsChronological)
    (htl : S.TimelikeMatterPlateauAverage T κ Λ) (hnl : S.NullMatterPlateauAverage T)
    (hgen : S.CausalGeneric) (htrap : S.HPMatterBudgetTrappingConditionDual T κ) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_finiteBudget_dual hchr (htl.implies_timelikePlateauAverage hefe)
    ((nullMatter_iff_nullPlateau hκ hefe).1 hnl) hgen (htrap.implies_finiteBudget hκ hefe)


/-! ### Finite maximal affine endpoint witnesses -/

/-- **Witness for the SG-10 main root**: a maximal causal space-time geodesic whose maximal affine
domain has a finite supremum (not attained) or a finite infimum (not attained).  Which end is
finite is not asserted, and no local window bound is presented as a global endpoint bound. -/
theorem hawking_penrose_matterBudget_witness {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (hchr : S.IsChronological)
    (htl : S.TimelikeMatterPlateauAverage T κ Λ) (hnl : S.NullMatterPlateauAverage T)
    (hgen : S.CausalGeneric) (htrap : S.HPMatterBudgetTrappingCondition T κ) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_matterBudget hκ hefe hchr htl hnl hgen htrap)

/-- **Witness for the SG-10 dual root**. -/
theorem hawking_penrose_matterBudget_dual_witness {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (hchr : S.IsChronological)
    (htl : S.TimelikeMatterPlateauAverage T κ Λ) (hnl : S.NullMatterPlateauAverage T)
    (hgen : S.CausalGeneric) (htrap : S.HPMatterBudgetTrappingConditionDual T κ) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_matterBudget_dual hκ hefe hchr htl hnl hgen htrap)

end Roots


/-! ### Window-restricted bridge, matter point-source lemma and reverse budget directions -/

/-- Pointwise bridge at one parameter: if `g(γ',γ') = 0` at `t`, then `κ F_T = Ric(γ',γ')` there. -/
theorem fluxT_eq_ricA_null_at {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) {γ : ℝ → X} {t : ℝ}
    (hnull : S.gA γ (vel γ) (vel γ) t = 0) : κ * fluxT T γ t = S.ricA γ t := by
  have hy := S.met_mem_U (γ t)
  have hefe_t := hefe _ (chart_mem_atlas E (γ t)) _ hy
  have key := S.fluxT_eq_ricA_null hy hefe_t (vel γ t) hnull
  simp only [ricA, met, fluxT, matterFormA]; linarith [key]

/-- The matter bridge on a window: `κ Q⁺_{F_T}(a,R) = Q⁺_{Ric}(a,R)` when the curve is null on a set
`I` containing `[a, a+2R]`.  Nothing is assumed off the window. -/
theorem halfQ_fluxT_eq_window {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) {γ : ℝ → X}
    {I : Set ℝ} (hnull : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0) {a R : ℝ} (hR : 0 ≤ R)
    (hsub : Icc a (a + 2 * R) ⊆ I) :
    κ * halfQ (fluxT T γ) a R = halfQ (S.ricA γ) a R := by
  have hle : a ≤ a + 2 * R := by linarith
  simp only [halfQ]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hle] at ht
  have key := S.fluxT_eq_ricA_null_at hefe (hnull t (hsub ht))
  show κ * (MatrixODE.bumpAt a R t ^ 2 * fluxT T γ t) = MatrixODE.bumpAt a R t ^ 2 * S.ricA γ t
  linear_combination MatrixODE.bumpAt a R t ^ 2 * key

/-- The matter index cost equals the Ricci index cost on a window inside the null domain. -/
theorem matterIndexCost_eq_indexCost_window {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} {I : Set ℝ} (hnull : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0) {a R : ℝ}
    (hR : 0 ≤ R) (hsub : Icc a (a + 2 * R) ⊆ I) :
    matterIndexCost 2 T κ γ a R = indexCost 2 (S.ricA γ) a R := by
  have h := S.halfQ_fluxT_eq_window hefe hnull hR hsub
  simp only [matterIndexCost, indexCost]
  linarith

/-- **SG-10 C matter point-source lemma**: the same conclusion as SG-09 A, including the upper bound,
with the Ricci finite-window inequality replaced by the matter one.  The Einstein equation and the
actual null frame turn the matter window into the Ricci window; SG-09 A is then called. -/
theorem conjugate_of_matterFiniteWindow_null_along {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {a t₁ R : ℝ} (ha : a ∈ I) (hat₁ : a < t₁) (hR : 0 < R)
    (hsub : Icc t₁ (t₁ + 2 * R) ⊆ I) (hJa : ∀ j, J j a = 0)
    (hDJa : ∀ j, S.covDA γ (J j) a = e j a) (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hJc : matterIndexCost 2 T κ γ t₁ R <
      -theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁)) :
    ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b := by
  have hnull : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0 := fun t ht => hF.null t ht
  rw [S.matterIndexCost_eq_indexCost_window hefe hnull hR.le hsub] at hJc
  exact S.conjugate_of_finiteWindow_null_along hF hJ ha hat₁ hR hsub hJa hDJa h1 hJc

/-- Existence form: the matter finite budget at `t₁` alone gives a window and a conjugate point. -/
theorem exists_conjugate_of_matterPointBudget_along {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hJ : ∀ j, S.IsJacobiAlong γ (J j) I)
    {a t₁ : ℝ} (ha : a ∈ I) (hat₁ : a < t₁) (hsub : Ici t₁ ⊆ I)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (h1 : (S.jacobiMatA γ e J t₁).det ≠ 0)
    (hbud : matterPlateauFocusingBudget 2 T κ γ t₁
      (theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁))) :
    ∃ R, 0 < R ∧ ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b := by
  obtain ⟨R, hR, hJc⟩ := hbud
  obtain ⟨b, hb, hbR, hconj⟩ := S.conjugate_of_matterFiniteWindow_null_along hefe hF hJ ha hat₁ hR
    (fun t ht => hsub ht.1) hJa hDJa h1 hJc
  exact ⟨R, hR, b, hb, hbR, hconj⟩

/-- Reverse direction of the point-source budget bridge (the Ricci budget gives the matter budget). -/
theorem ReconvergingFiniteBudget.implies_matter {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) {p : X} (h : S.ReconvergingFiniteBudget p) :
    S.ReconvergingMatterBudget T κ p := by
  intro k hC hvv l f J hF hJ hJ0 hDJ0 hγ t₁ ht₁ hpos hdet hθ
  obtain ⟨R, hR, hbud⟩ := h k hC hvv l f J hF hJ hJ0 hDJ0 hγ t₁ ht₁ hpos hdet hθ
  obtain ⟨-, hnullAll⟩ := geodAt_null_of_univ hC hvv hγ
  refine ⟨R, hR, ?_⟩
  rw [matterIndexCost_eq_indexCost S hκ hefe hnullAll t₁ R]
  exact hbud

/-- **Surface budget iff** under the full Einstein equation and `κ > 0`. -/
theorem trappedSurfaceMatterBudget_iff {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    (Sg : Set X) : S.TrappedSurfaceMatterBudget Sg T κ ↔ S.TrappedSurfaceFiniteBudget Sg :=
  ⟨fun h => TrappedSurfaceMatterBudget.implies_finiteBudget hκ hefe h,
   fun h P hP => HasNullFiniteBudget.implies_matter S hκ hefe P (h P hP)⟩

/-- **Point-source budget iff** under the full Einstein equation and `κ > 0`. -/
theorem reconvergingMatterBudget_iff {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    (p : X) : S.ReconvergingMatterBudget T κ p ↔ S.ReconvergingFiniteBudget p :=
  ⟨fun h => ReconvergingMatterBudget.implies S hκ hefe h,
   fun h => ReconvergingFiniteBudget.implies_matter S hκ hefe h⟩

/-- The past versions use `S.rev`, which has the same chart metrics and the same `T`. -/
theorem reconvergingMatterBudget_rev_iff {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (p : X) :
    S.rev.ReconvergingMatterBudget T κ p ↔ S.rev.ReconvergingFiniteBudget p :=
  S.rev.reconvergingMatterBudget_iff hκ hefe p

/-- Time reversal keeps the matter trace. -/
theorem rev_traceT (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) :
    S.rev.traceT T e he y = S.traceT T e he y := rfl

end LorentzSpacetime

end SingularityLab.Geometry
