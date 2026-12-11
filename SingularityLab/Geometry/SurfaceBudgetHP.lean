import SingularityLab.Geometry.NullPlateauBudget
import SingularityLab.Geometry.HalfLineHP

/-!
# SG-08 C: the trapped-surface branch of Hawking–Penrose under a finite normal budget

Same smooth four-dimensional time-oriented Lorentzian space-time as SG-04…SG-07.

* `NullPlateauAverage.rev`, `CausalGeneric.rev`: the **full-line** null condition and causal
  genericity pass to the time-reversed space-time `S.rev`.  Under reversal the metric and hence
  `Ric` are unchanged, while the time field is **negated** (`ChartCausal.lean`, `rev`:
  `timeField := fun e he y => -S.timeField e he y`), so the future cone flips and the future
  direction is carried to the past one; `Ric(γ',γ')` is unaffected and only the cones change.
* `isCompact_EFut_trapped_budget`, `isFutureTrapped_trappedSurface_budget`: the SG-04 compactness
  reduction `isCompact_EFut_trapped_of_exit` with the budget exit
  `exit_of_trapped_normal_budget`.  `Sg` need not be achronal; no global achronality is added.
* `isPastTrapped_trappedSurface_budget`: the past version through `S.rev`.
* `incomplete_of_trappedSurface_budget` (main root, future branch):
  `IsChronological + TimelikePlateauAverage + NullPlateauAverage + CausalGeneric +
  IsClosedTrappedSurface Sg + TrappedSurfaceFiniteBudget Sg ⇒ ¬ IsCausallyComplete`.
  The proof assumes completeness, gets `AllCausalGeodesicsConjugate` and strong causality from
  SG-06 (`allCausalGeodesicsConjugate_of_fullavg`, `stronglyCausal_of_HP`) — the null **full-line**
  average, not the half-line one — and the trapped set from the budget exit, then applies SG-03's
  HP core `hawking_penrose`.  No strong causality, conjugate point, focal point, exit or
  incompleteness hypothesis is added.
* `incomplete_of_pastTrappedSurface_budget`: the past branch with `S.rev.TrappedSurfaceFiniteBudget`.
* `hawking_penrose_surfaceBudget`, `hawking_penrose_surfaceBudget_past` and their `_witness`
  versions (`exists_incomplete_end`): a genuine maximal causal geodesic whose maximal affine
  domain has a finite, non-attained end.  No claim is made that the future theorem always
  produces a future (rather than a past) end, and the local bound `2R` is **not** claimed to be a
  uniform bound on the incomplete endpoint.
* Comparison (`incomplete_of_trappedSurface_halfavg_via_budget`,
  `incomplete_of_pastTrappedSurface_halfavg_via_budget`): the SG-06 half-line branch assumptions
  imply those of the budget roots; the original SG-06 theorems keep their own proof.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-! ### Reversal bridges for the full-line null condition and genericity -/

/-- **Time reversal of the null full-line condition**: the metric — hence `Ric(γ',γ')` — is
unchanged by reversal, while the time field is negated (future cone flips) and the future
direction is carried to the past one; the two-sided statements themselves are untouched, and
`PlateauAverageNonneg` is invariant under the orientation-reversing affine change `s ↦ −s`. -/
theorem NullPlateauAverage.rev (h : S.NullPlateauAverage) : S.rev.NullPlateauAverage := by
  intro G hG hC hnull
  have hG' : S.IsSpacetimeGeodesic (fun s => G ((-1) * s + 0)) univ := by
    simpa using (show S.IsSpacetimeGeodesic G univ from hG).comp_affine S
      (by norm_num : (-1 : ℝ) ≠ 0) 0
  have hC' : ∀ s, S.CCone (G ((-1) * s + 0)) (vel (fun u => G ((-1) * u + 0)) s) := by
    intro s
    rw [vel_comp_affine, neg_one_smul]
    exact S.rev_cCone.1 (hC _)
  have hnull' : ∀ s, S.gA (fun u => G ((-1) * u + 0)) (vel fun u => G ((-1) * u + 0))
      (vel fun u => G ((-1) * u + 0)) s = 0 := by
    intro s
    have h0 : S.gA G (vel G) (vel G) ((-1) * s + 0) = 0 := by
      rw [← rev_gA]; exact hnull _
    simp only [gA] at h0 ⊢
    rw [vel_comp_affine, neg_one_smul]
    simp only [map_neg, _root_.neg_apply, neg_neg]
    exact h0
  have := h _ hG' hC' hnull'
  rw [plateauAverage_ricA_comp_affine_iff G (by norm_num : (-1 : ℝ) ≠ 0) 0] at this
  exact this

/-- **Time reversal of causal genericity**: `S.rev` has the same metric, so `IsGenericAt` is
unchanged; only the causal cones flip. -/
theorem CausalGeneric.rev (h : S.CausalGeneric) : S.rev.CausalGeneric := by
  intro G D hG hC
  set σ : ℝ → X := fun u => G (-u) with hσ
  set D' : Set ℝ := (fun u => -u) ⁻¹' D with hD'
  have hG' : S.IsMaximalSpacetimeGeodesic σ D' := hG.reverse
  have hC' : ∀ t ∈ D', S.CCone (σ t) (vel σ t) := by
    intro t ht
    have h1 : S.rev.CCone (G (-t)) (vel G (-t)) := hC (-t) ht
    have h2 : S.CCone (G (-t)) (-vel G (-t)) := (S.rev_cCone).1 h1
    simpa only [hσ, vel_comp_neg] using h2
  obtain ⟨t, htD', hgt⟩ := h σ D' hG' hC'
  refine ⟨-t, htD', ?_⟩
  have h1 : S.IsGenericAt (G (-t)) (-vel G (-t)) := by
    simpa only [hσ, vel_comp_neg, IsGenericAt, rev_met] using hgt
  have h2 : S.IsGenericAt (G (-t)) ((-1 : ℝ) • vel G (-t)) := by
    rw [neg_one_smul]; exact h1
  exact (isGenericAt_smul (S := S) (x := G (-t)) (v := vel G (-t)) (k := (-1 : ℝ))
    (by norm_num)).mp h2

/-! ### Compact horismos and trapped sets under the finite budget -/

/-- **The future horismos of a closed trapped surface is compact** under the finite normal budget
(no null half-line condition). -/
theorem isCompact_EFut_trapped_budget (hcomp : S.IsCausallyComplete) (hsc : ∀ x, S.StronglyCausalAt x)
    {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) (hbud : S.TrappedSurfaceFiniteBudget Sg) :
    IsCompact (S.EFut Sg) :=
  isCompact_EFut_trapped_of_exit hcomp hsc hSg fun P hP _ hy _ hk hkn hkf =>
    exit_of_trapped_normal_budget hcomp P (hbud P hP) hy hk hkn hkf

/-- **A closed trapped surface with finite normal budget yields the future trapped set
`Sg \ I⁺(Sg)`** (no achronality of `Sg` assumed). -/
theorem isFutureTrapped_trappedSurface_budget (hcomp : S.IsCausallyComplete) {Sg : Set X}
    (hbud : S.TrappedSurfaceFiniteBudget Sg) (hsc : ∀ x, S.StronglyCausalAt x)
    (hSg : S.IsClosedTrappedSurface Sg) : S.IsFutureTrapped (Sg \ S.IFut Sg) :=
  isFutureTrapped_inner hSg.2.1
    (isLocallyAchronal_of_patches hsc fun x hx => (hSg.2.2 x hx).imp fun _ h => h.1) hSg.1
    (isCompact_EFut_trapped_budget hcomp hsc hSg hbud)

/-- **A closed past trapped surface with finite past normal budget yields the past trapped set
`Sg \ I⁻(Sg)`** (time reversal). -/
theorem isPastTrapped_trappedSurface_budget (hcomp : S.IsCausallyComplete) {Sg : Set X}
    (hbud : S.rev.TrappedSurfaceFiniteBudget Sg) (hsc : ∀ x, S.StronglyCausalAt x)
    (hSg : S.IsClosedPastTrappedSurface Sg) : S.IsPastTrapped (Sg \ S.IPast Sg) := by
  have h := isFutureTrapped_trappedSurface_budget (S := S.rev) hcomp.rev hbud
    (fun x => (hsc x).rev) hSg
  rw [rev_IFut] at h
  exact isPastTrapped_iff_rev.2 h

/-! ### The branch roots -/

/-- **SG-08 C: branch (i), future** — chronology, the timelike plateau average, the null
**full-line** plateau average, causal genericity, a closed trapped surface and the finite normal
budget imply causal geodesic incompleteness.  No half-line condition, NCC, TCC, strong causality,
conjugate/focal point or exit hypothesis. -/
theorem incomplete_of_trappedSurface_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) (hbud : S.TrappedSurfaceFiniteBudget Sg) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  have hconj := allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull hgen
  have hsc := stronglyCausal_of_HP hchr hconj
  exact hawking_penrose hchr hconj
    (Or.inl (isFutureTrapped_trappedSurface_budget hcomp hbud hsc hSg))

/-- **SG-08 C: branch (i), past** — the same with a closed past trapped surface whose past
normal budget is the budget of the time-reversed space-time. -/
theorem incomplete_of_pastTrappedSurface_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg)
    (hbud : S.rev.TrappedSurfaceFiniteBudget Sg) : ¬ S.IsCausallyComplete := fun hcomp => by
  have hconj := allCausalGeodesicsConjugate_of_fullavg hcomp havg hnull hgen
  have hsc := stronglyCausal_of_HP hchr hconj
  exact hawking_penrose hchr hconj
    (Or.inr (isPastTrapped_trappedSurface_budget hcomp hbud hsc hSg))

/-- **SG-08 C main root (future trapped surface)**: the type stated in the contract. -/
theorem hawking_penrose_surfaceBudget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) (hbud : S.TrappedSurfaceFiniteBudget Sg) :
    ¬ S.IsCausallyComplete :=
  incomplete_of_trappedSurface_budget hchr havg hnull hgen hSg hbud

/-- **SG-08 C past root**: the time-dual form. -/
theorem hawking_penrose_surfaceBudget_past (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg)
    (hbud : S.rev.TrappedSurfaceFiniteBudget Sg) : ¬ S.IsCausallyComplete :=
  incomplete_of_pastTrappedSurface_budget hchr havg hnull hgen hSg hbud

/-- **Finite maximal affine endpoint witness** for the future branch: a maximal space-time
geodesic with future causal velocity whose maximal affine domain has a finite supremum or infimum
`T` that is not attained.  Which end (future or past) is finite is not specified. -/
theorem hawking_penrose_surfaceBudget_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) (hbud : S.TrappedSurfaceFiniteBudget Sg) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_surfaceBudget hchr havg hnull hgen hSg hbud)

/-- Finite maximal affine endpoint witness for the past branch. -/
theorem hawking_penrose_surfaceBudget_past_witness (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hnull : S.NullPlateauAverage) (hgen : S.CausalGeneric)
    {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg)
    (hbud : S.rev.TrappedSurfaceFiniteBudget Sg) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_surfaceBudget_past hchr havg hnull hgen hSg hbud)

/-! ### Comparison with the SG-06 half-line branch -/

/-- **Comparison**: the SG-06 future trapped-surface branch (null **half-line** condition) is
re-derived from the budget root through `trappedSurfaceFiniteBudget_of_halfavg`.  The SG-06
theorem `incomplete_of_trappedSurface_halfavg` keeps its own proof. -/
theorem incomplete_of_trappedSurface_halfavg_via_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    ¬ S.IsCausallyComplete :=
  incomplete_of_trappedSurface_budget hchr havg hhalf.nullPlateauAverage hgen hSg
    (trappedSurfaceFiniteBudget_of_halfavg hhalf Sg)

/-- **Comparison**: the SG-06 past trapped-surface branch is re-derived from the past budget
root; the past budget is supplied by the half-line condition for `S.rev`. -/
theorem incomplete_of_pastTrappedSurface_halfavg_via_budget (hchr : S.IsChronological)
    (havg : S.TimelikePlateauAverage) (hhalf : S.NullHalfLinePlateauAverage)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsClosedPastTrappedSurface Sg) :
    ¬ S.IsCausallyComplete :=
  incomplete_of_pastTrappedSurface_budget hchr havg hhalf.nullPlateauAverage hgen hSg
    (trappedSurfaceFiniteBudget_of_halfavg (S := S.rev) hhalf.rev Sg)

end LorentzSpacetime

end SingularityLab.Geometry
