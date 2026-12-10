import SingularityLab.Geometry.PointSourceBudgetAlong
import SingularityLab.Geometry.SurfaceBudgetHP
import SingularityLab.Geometry.HalfLineHP

/-!
# SG-09 B: the point-source finite budget and the real light-cone exit

`ReconvergingFiniteBudget p` is the **finite** replacement for the null half-line condition at a
point: for every actual future null initial direction `k` at `p`, every point-source null frame
and Jacobi family along the maximal geodesic `G = geodAt p k`, and every `t₁` in the domain with
`0 < t₁`, invertible screen tensor and negative expansion, **if** `G` is a space-time geodesic on
all of `ℝ`, then the actual curvature `Ric(G',G')` carries a finite focusing budget at `t₁`
against the actual expansion `θ(t₁)`.  It contains only the curvature integral and the
point-source initial-value data — no focus, conjugate, chronology, `IFut` or incompleteness field,
and no arbitrary matrix or unbound `r`.

* `nullHalfLinePlateauAverage.reconvergingFiniteBudget`: the SG-06 null half-line condition
  implies the point-source budget at **every** point (comparison; consumes the old condition, and
  the new roots do not use it).
* `exit_of_reconverging_pointBudget` (main): causal completeness, the original
  `IsReconvergingDir p k` and the point-source budget send the geodesic into `I⁺(p)`.  The
  conjugate-point branch is unchanged from SG-04 and uses no budget; on the negative-expansion
  branch the budget picks a window and SG-09 A gives the conjugate pair `(0,b)`, then
  `chron_of_conjugate_null` gives the exit.
* `isCompact_EFut_point_budget`, `isFutureTrapped_point_budget`: the compact horismos and the
  future trapped singleton.
* `incomplete_of_futureReconvergingCone_budget` and the time-dual
  `incomplete_of_pastReconvergingCone_budget`: the two point-source branch roots with their
  finite maximal affine endpoint witnesses.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Point-source finite budget of the light cone at `p`** (SG-09 contract §2).  For every actual
future null initial direction and every point-source screen Jacobi family along the maximal
geodesic, every `t₁ > 0` in the domain with invertible screen tensor and negative expansion has a
finite window whose index cost beats `−θ(t₁)`, **provided** the geodesic is a space-time geodesic
on all of `ℝ`.  Only actual curvature, actual initial data and the actual expansion occur. -/
def ReconvergingFiniteBudget (p : X) : Prop :=
  ∀ k : E, S.CCone p k → (S.met p).g (chartAt E p p) k k = 0 →
  ∀ (l : ℝ → E) (f : Fin 2 → ℝ → E) (J : Fin 2 → ℝ → E),
    S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
    (∀ j, S.IsJacobiAlong (S.geodAt p k) (J j) (S.geodDom p k)) →
    (∀ j, J j 0 = 0) → (∀ j, S.covDA (S.geodAt p k) (J j) 0 = f j 0) →
    S.IsSpacetimeGeodesic (S.geodAt p k) univ →
    ∀ t₁, t₁ ∈ S.geodDom p k → 0 < t₁ →
      (S.jacobiMatA (S.geodAt p k) f J t₁).det ≠ 0 →
      theta (S.jacobiMatA (S.geodAt p k) f J t₁) (S.jacobiMatA' (S.geodAt p k) f J t₁) < 0 →
      PlateauFocusingBudget 2 (S.ricA (S.geodAt p k)) t₁
        (theta (S.jacobiMatA (S.geodAt p k) f J t₁) (S.jacobiMatA' (S.geodAt p k) f J t₁))

variable {S}

/-- **Comparison** (not used by the new roots): the SG-06 null half-line condition implies the
point-source finite budget at every point.  A complete null geodesic is future null at every
parameter (`geodAt_null_of_univ`), so the half-line lower bound at `t₁` and `θ(t₁) < 0` give the
budget (`plateauFocusingBudget_of_halfAvg`). -/
theorem nullHalfLinePlateauAverage.reconvergingFiniteBudget (hhalf : S.NullHalfLinePlateauAverage)
    (p : X) : S.ReconvergingFiniteBudget p := by
  intro k hC hk l f J hF hJ hJ0 hDJ0 hγ t₁ _ ht₁ _ hθ₁
  obtain ⟨hCall, hnullAll⟩ := geodAt_null_of_univ hC hk hγ
  exact plateauFocusingBudget_of_halfAvg (d := 2) hθ₁ ((hhalf _ hγ hCall hnullAll).1 t₁)

/-- **SG-09 B: a reconverging null geodesic with the point-source budget enters `I⁺(p)`**
(causal completeness, the original `IsReconvergingDir p k` and the budget).  On the
conjugate-point branch the original argument is used unchanged and no budget is consumed; on the
negative-expansion branch the budget picks a window `R`, SG-09 A produces a conjugate point
`b > t₁` of the vertex `0`, and `chron_of_conjugate_null` gives the exit at `b + 1`. -/
theorem exit_of_reconverging_pointBudget (hcomp : S.IsCausallyComplete)
    {p : X} {k : E} (hk : S.CCone p k) (hnull : (S.met p).g (chartAt E p p) k k = 0)
    (hbud : S.ReconvergingFiniteBudget p) (hrec : S.IsReconvergingDir p k) :
    ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p} := by
  obtain ⟨h0, hp, hv, hmax, -⟩ := S.geodAt_spec p k
  obtain ⟨hD, hCall⟩ := geodDom_eq_univ hcomp hk
  set G := S.geodAt p k
  have hγ : S.IsSpacetimeGeodesic G univ := hD ▸ hmax.1
  have hnull0 : S.gA G (vel G) (vel G) 0 = 0 := by simp only [gA, hp, hv]; exact hnull
  have hne0 : vel (E := E) G 0 ≠ 0 := (hCall 0).1
  have hfut : ∀ t, S.IsFutureVec (G t) (vel G t) := fun t => (hCall t).2.2
  have hnullAll : ∀ t, (S.met (G t)).g (chartAt E (G t) (G t)) (vel G t) (vel G t) = 0 :=
    fun t => (hγ.gA_vel_const S (mem_univ t) (mem_univ 0)).trans hnull0
  have hexit : ∀ b, 0 < b → S.IsConjugateAlong G univ 0 b →
      ∃ t, 0 ≤ t ∧ G t ∈ S.IFut {p} := by
    intro b hb hconj
    refine ⟨b + 1, by linarith, p, rfl, ?_⟩
    have := S.chron_of_conjugate_null hγ (subset_univ (Icc 0 (b + 1))) le_rfl
      (show b < b + 1 by linarith) hconj hnull0 hne0 fun t _ => hfut t
    rwa [hp] at this
  rcases hrec with ⟨t, ht, -, hconj⟩ | ⟨l, f, J, hF, hJ, hJ0, hDJ0, t₁, ht₁d, ht₁, hdet, hθ⟩
  · rw [hD] at hconj; exact hexit t ht hconj
  · -- the point-source budget at `t₁` supplies a window, SG-09 A a conjugate point of the vertex
    obtain ⟨R, hR, b, hb, hbR, hconj⟩ :=
      LorentzSpacetime.exists_conjugate_of_pointBudget_along (S := S)
        (I := univ) (hD ▸ hF) (fun j => hD ▸ hJ j) (mem_univ 0) ht₁ (subset_univ _)
        hJ0 hDJ0 hdet
        (hbud k hk hnull l f J hF hJ hJ0 hDJ0 hγ t₁ ht₁d ht₁ hdet hθ)
    exact hexit b (ht₁.trans hb) hconj

/-- **The future horismos of a point with reconverging light cone is compact** under the
point-source finite budget. -/
theorem isCompact_EFut_point_budget (hcomp : S.IsCausallyComplete)
    (hsc : ∀ x, S.StronglyCausalAt x) {p : X} (hrec : S.IsFutureReconvergingCone p)
    (hbud : S.ReconvergingFiniteBudget p) : IsCompact (S.EFut {p}) :=
  isCompact_EFut_point_of_exit hcomp hsc fun k hC hk =>
    exit_of_reconverging_pointBudget hcomp hC hk hbud (hrec k hC hk)

/-- **A point with reconverging light cone and the point-source budget is a future trapped
set.** -/
theorem isFutureTrapped_point_budget (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hsc : ∀ x, S.StronglyCausalAt x) {p : X} (hrec : S.IsFutureReconvergingCone p)
    (hbud : S.ReconvergingFiniteBudget p) : S.IsFutureTrapped {p} :=
  ⟨singleton_nonempty p, fun x hx y hy hxy => by
    rw [mem_singleton_iff] at hx hy; subst hx hy; exact hchr _ hxy,
    isClosed_singleton, isCompact_EFut_point_budget hcomp hsc hrec hbud⟩

/-! ### The two point-source branch roots -/

/-- **SG-09 B: future point-source root** — chronology, the timelike plateau average, the null
**full-line** plateau average, causal genericity, a reconverging future light cone and the
point-source finite budget imply causal geodesic incompleteness.  No half-line condition, NCC,
TCC, strong causality, conjugate/focal point or exit hypothesis. -/
theorem incomplete_of_futureReconvergingCone_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hrec : S.IsFutureReconvergingCone p) (hbud : S.ReconvergingFiniteBudget p) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  have hconj := allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull hgen
  have hsc := stronglyCausal_of_HP hchr hconj
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_point_budget hchr hcomp hsc hrec hbud))

/-- **SG-09 B: past point-source root** — the same with a reconverging **past** light cone and the
budget of the time-reversed space-time. -/
theorem incomplete_of_pastReconvergingCone_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hrec : S.IsPastReconvergingCone p) (hbud : S.rev.ReconvergingFiniteBudget p) :
    ¬ S.IsCausallyComplete := fun hcomp =>
  incomplete_of_futureReconvergingCone_budget (S := S.rev)
    ((rev_isChronological S).2 hchr) havg.rev hnull.rev hgen.rev hrec hbud hcomp.rev

/-- **Finite maximal affine endpoint witness** for the future point-source root. -/
theorem incomplete_of_futureReconvergingCone_budget_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hrec : S.IsFutureReconvergingCone p) (hbud : S.ReconvergingFiniteBudget p) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end
    (incomplete_of_futureReconvergingCone_budget hchr havg hnull hgen hrec hbud)

/-- Finite maximal affine endpoint witness for the past point-source root. -/
theorem incomplete_of_pastReconvergingCone_budget_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {p : X} (hrec : S.IsPastReconvergingCone p) (hbud : S.rev.ReconvergingFiniteBudget p) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end
    (incomplete_of_pastReconvergingCone_budget hchr havg hnull hgen hrec hbud)

end LorentzSpacetime

end SingularityLab.Geometry
