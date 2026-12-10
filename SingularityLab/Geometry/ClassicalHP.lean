import SingularityLab.Geometry.TrappedSurface

/-!
# SG-04 C: the classical smooth Hawking–Penrose theorem (HP 1970 §3, Corollary (3.20)–(3.23))

On a smooth (`C^∞`) four-dimensional time-oriented Lorentzian space-time (`LorentzSpacetime`,
Hausdorff, second countable):

**Chronology + Ricci convergence + causal genericity + (closed trapped surface ∨ point with
reconverging past light cone ∨ compact spacelike hypersurface) ⟹ causal geodesic
incompleteness.**

* Chronology: `IsChronological` (no closed timelike curve).
* Ricci convergence (HP (3.4)/(3.5) in their geometric form): `RicciConvergence`,
  `Ric(v,v) ≥ 0` for future causal `v`; equivalently for timelike `v`
  (`ricciConvergence_iff_timelike`, `hawking_penrose_classical_timelike`).
* Causal genericity (HP (3.22)): `CausalGeneric`, every maximal causal geodesic has a point where
  the HP (3.10) tensor `T_[a R_b]cd[e T_f] T^c T^d` is non-zero.  This is **not** a strict Ricci
  sign condition (it only asks for some non-zero transverse tidal component).  Both curvature
  conditions are chart independent (`isGenericAt_iff_chart`, `ricci_chart`); genericity is also
  invariant under rescaling the tangent (`isGenericVec_smul`).
* Trapping data (HP (3.23)), real geometric data only (`HPTrappingCondition`):
  `IsClosedTrappedSurface` (compact embedded spacelike 2-surface, every future null normal with
  negative expansion), `IsPastReconvergingCone` (every past null geodesic from `p` has a point
  conjugate to `p` or negative expansion of the past light cone — an explicit point-source Jacobi
  predicate; its full equivalence with HP's light-cone wording is not proved), `IsCompactSpacelikeHypersurface`
  (compact embedded spacelike 3-surface; no achronality, Cauchy property or global hyperbolicity
  assumed).
* Conclusion: `¬ IsCausallyComplete` — some maximal causal geodesic is not defined on all of `ℝ`;
  `hawking_penrose_classical_witness` exhibits a maximal geodesic with future causal velocity whose
  (open, connected) maximal affine domain has a finite supremum or infimum, not attained.

Every branch is a separate theorem (`incomplete_of_trappedSurface`,
`incomplete_of_pastReconvergingCone`, `incomplete_of_compactHypersurface`, and the time-dual
`incomplete_of_pastTrappedSurface`, `incomplete_of_futureReconvergingCone`); each is proved by
contradiction from completeness through SG-04 A (all causal geodesics have conjugate pairs,
strong causality), SG-04 B (the trapping data give a future or past trapped set) and the abstract
SG-03 core `hawking_penrose`.

**Not proved here (disclosed):** the bridge from the Einstein equations with a matter model and an
energy condition (e.g. the strong energy condition with a stated `κ > 0` and `Λ` convention) to
`RicciConvergence`; the `C²` (or lower) regularity version.  (SG-05 relaxes the timelike part of
the Ricci hypothesis to a plateau-weighted average, keeping pointwise NCC: `Geometry/AverageHP`.)
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **HP's trapping alternative (3.23)**: a closed trapped surface, a point with reconverging past
light cone, or a compact spacelike hypersurface. -/
def HPTrappingCondition : Prop :=
  (∃ Sg : Set X, S.IsClosedTrappedSurface Sg) ∨ (∃ p : X, S.IsPastReconvergingCone p) ∨
    ∃ Sg : Set X, S.IsCompactSpacelikeHypersurface Sg

/-- The time-dual alternative (closed past trapped surface, reconverging future light cone). -/
def HPTrappingConditionDual : Prop :=
  (∃ Sg : Set X, S.IsClosedPastTrappedSurface Sg) ∨ ∃ p : X, S.IsFutureReconvergingCone p

variable {S}

/-! ### Chart independence of the curvature hypotheses

`RicciConvergence` and `IsGenericAt` are read in the preferred chart at each point; the curvature
transforms tensorially (`riem_transition`, `ricci_transition`, metric compatibility), so both
conditions hold in the preferred chart iff they hold in any atlas chart, for the transported
vector.  Together with `isGenericVec_smul` (invariance under `T ↦ cT`, `c ≠ 0`) and
`isGenericVec_iff` (equivalence with a non-zero transverse tidal component), genericity is a
frame-, chart- and scaling-independent condition. -/

theorem Rm_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u v w z : E) :
    (S.metric e he).Rm (e x) u v w z =
      (S.metric e' he').Rm (e' x) (trD e e' x u) (trD e e' x v) (trD e e' x w) (trD e e' x z) := by
  have hR := S.riem_transition he he' (mem_transition_source hx hx') u v w
  rw [transition_apply_chart hx] at hR
  rw [LorentzMetric.Rm, LorentzMetric.Rm, S.g_trD he he' hx hx']
  simp only [trD]
  rw [hR]

theorem genTensor_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (T a b c d : E) :
    (S.metric e he).genTensor (e x) T a b c d =
      (S.metric e' he').genTensor (e' x) (trD e e' x T) (trD e e' x a) (trD e e' x b)
        (trD e e' x c) (trD e e' x d) := by
  simp only [LorentzMetric.genTensor, LorentzMetric.tidalForm, Rm_trD he he' hx hx',
    S.g_trD he he' hx hx']

/-- **Chart independence of genericity** at a point. -/
theorem isGenericVec_trD {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (T : E) :
    (S.metric e he).IsGenericVec (e x) T ↔
      (S.metric e' he').IsGenericVec (e' x) (trD e e' x T) := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    exact ⟨_, _, _, _, by rwa [genTensor_trD he he' hx hx'] at h⟩
  · rintro ⟨a, b, c, d, h⟩
    refine ⟨trD e' e x a, trD e' e x b, trD e' e x c, trD e' e x d, ?_⟩
    rw [genTensor_trD he he' hx hx']
    simp only [trD_inv he' he hx' hx]
    exact h

/-- `IsGenericAt` (preferred chart) is equivalent to genericity read in any atlas chart. -/
theorem isGenericAt_iff_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (v : E) :
    S.IsGenericAt x v ↔ (S.metric e he).IsGenericVec (e x) (trD (chartAt E x) e x v) :=
  isGenericVec_trD (chart_mem_atlas E x) he (mem_chart_source E x) hx v

/-- The Ricci form of the preferred chart agrees with the one of any atlas chart. -/
theorem ricci_chart {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (v w : E) :
    (S.met x).ricci (chartAt E x x) v w =
      (S.metric e he).ricci (e x) (trD (chartAt E x) e x v) (trD (chartAt E x) e x w) := by
  have h := S.ricci_transition (chart_mem_atlas E x) he
    (mem_transition_source (mem_chart_source E x) hx) v w
  rwa [transition_apply_chart (mem_chart_source E x)] at h

/-- Under the classical hypotheses, completeness yields conjugate pairs and strong causality. -/
theorem classical_core (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) :
    S.AllCausalGeodesicsConjugate ∧ ∀ x, S.StronglyCausalAt x := by
  have hconj := allCausalGeodesicsConjugate_of_complete hcomp hric hgen
  exact ⟨hconj, stronglyCausal_of_HP hchr hconj⟩

/-- **Branch (i): a closed trapped surface.** -/
theorem incomplete_of_trappedSurface (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) {Sg : Set X} (hSg : S.IsClosedTrappedSurface Sg) :
    ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := classical_core hchr hcomp hric hgen
  exact hawking_penrose hchr hconj (Or.inl (isFutureTrapped_trappedSurface hcomp hric hsc hSg))

/-- **Branch (ii): a point with reconverging past light cone.** -/
theorem incomplete_of_pastReconvergingCone (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) {p : X}
    (hp : S.IsPastReconvergingCone p) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := classical_core hchr hcomp hric hgen
  exact hawking_penrose hchr hconj (Or.inr (isPastTrapped_point hchr hcomp hric hsc hp))

/-- **Branch (iii): a compact spacelike hypersurface.** -/
theorem incomplete_of_compactHypersurface (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) {Sg : Set X}
    (hSg : S.IsCompactSpacelikeHypersurface Sg) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := classical_core hchr hcomp hric hgen
  exact hawking_penrose hchr hconj (Or.inl (isFutureTrapped_hypersurface hsc hSg))

/-- **Time-dual branch: a closed past trapped surface.** -/
theorem incomplete_of_pastTrappedSurface (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) {Sg : Set X}
    (hSg : S.IsClosedPastTrappedSurface Sg) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := classical_core hchr hcomp hric hgen
  exact hawking_penrose hchr hconj (Or.inr (isPastTrapped_trappedSurface hcomp hric hsc hSg))

/-- **Time-dual branch: a point with reconverging future light cone.** -/
theorem incomplete_of_futureReconvergingCone (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) {p : X}
    (hp : S.IsFutureReconvergingCone p) : ¬ S.IsCausallyComplete := fun hcomp => by
  obtain ⟨hconj, hsc⟩ := classical_core hchr hcomp hric hgen
  exact hawking_penrose hchr hconj (Or.inl (isFutureTrapped_point hchr hcomp hric hsc hp))

/-- **The classical smooth Hawking–Penrose theorem** (HP 1970 §3 Corollary, conditions
(3.20)–(3.23), in geometric Ricci form):
chronology, Ricci convergence, causal genericity and one of the three trapping data imply causal
geodesic incompleteness. -/
theorem hawking_penrose_classical (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩ | ⟨Sg, hSg⟩
  · exact incomplete_of_trappedSurface hchr hric hgen hSg
  · exact incomplete_of_pastReconvergingCone hchr hric hgen hp
  · exact incomplete_of_compactHypersurface hchr hric hgen hSg

/-- The theorem with the time-dual trapping data. -/
theorem hawking_penrose_classical_dual (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete := by
  rcases htrap with ⟨Sg, hSg⟩ | ⟨p, hp⟩
  · exact incomplete_of_pastTrappedSurface hchr hric hgen hSg
  · exact incomplete_of_futureReconvergingCone hchr hric hgen hp

/-- **Incompleteness witness in the sense of the maximal affine domain**: a maximal geodesic with
future causal velocity whose maximal domain `D` has a finite supremum (or infimum) `T`, not
attained. -/
theorem hawking_penrose_classical_witness (hchr : S.IsChronological)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  exists_incomplete_end (hawking_penrose_classical hchr hric hgen htrap)

/-- The theorem with the **timelike** convergence condition (HP (3.4)), equivalent to Ricci
convergence on causal vectors by continuity. -/
theorem hawking_penrose_classical_timelike (hchr : S.IsChronological)
    (hric : S.TimelikeRicciConvergence) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_classical hchr (ricciConvergence_iff_timelike.2 hric) hgen htrap

end LorentzSpacetime

end SingularityLab.Geometry
