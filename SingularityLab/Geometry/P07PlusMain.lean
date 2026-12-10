import SingularityLab.Geometry.P07PlusSpec
import SingularityLab.Geometry.HalfLineHP
import SingularityLab.Geometry.CosmicFlrwRigidity
import SingularityLab.Geometry.PlaneWaveControls

/-!
# P-07+ structural results (no witness)

Three unconditional structural statements about the fixed package
`H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`,
`New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`, `Old = RicciConvergence`:

* `p07Plus_witness_incomplete` — the frozen SG-06 theorem `hawking_penrose_halfline` has the
  conclusion `¬ IsCausallyComplete`; hence **every** package carrier is causally incomplete.  In
  particular a P-07+ witness (which must carry a complete timelike line and a complete null line)
  lives on an incomplete space-time; completeness of its test families is a property of the
  individual geodesics, not of the whole space-time.
* `p07Plus_causallyComplete_elimination` — consequently **no causally complete** space-time carries
  `H ∧ New` (hence none carries the package).  This eliminates every complete candidate model at
  once, independently of its averaged Ricci behaviour.
* `p07Plus_planeWave_elimination`, `p07Plus_flrw_elimination` — the two frozen model families fail
  the frozen genericity requirement (`PlaneWave.not_causalGeneric`; `CosmicFlrw.not_TPA_and_causalGeneric`).

No witness is constructed and none is claimed: P-07+ remains `OPEN_WITH_CONTROLS`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace P07PlusSpec

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- **Every package carrier is causally incomplete** (frozen SG-06 theorem). -/
theorem p07Plus_witness_incomplete (S : LorentzSpacetime E X) (h : P07PlusSameSpacetimePackage S) :
    ¬ S.IsCausallyComplete := by
  obtain ⟨hH, hN, -, -, -, -, -, -⟩ := h
  exact LorentzSpacetime.hawking_penrose_halfline hH.1 hN.1 hN.2 hH.2.1 hH.2.2

/-- `P07PlusWitnessIncomplete`. -/
theorem p07PlusWitnessIncomplete : P07PlusWitnessIncomplete E X :=
  fun S h => p07Plus_witness_incomplete S h

/-- **No causally complete space-time carries `H ∧ New`.** -/
theorem p07Plus_causallyComplete_elimination (S : LorentzSpacetime E X)
    (hc : S.IsCausallyComplete) : ¬ (HFixed S ∧ NewFixed S) := by
  rintro ⟨hH, hN⟩
  exact LorentzSpacetime.hawking_penrose_halfline hH.1 hN.1 hN.2 hH.2.1 hH.2.2 hc

/-- **The plane-wave family is eliminated** (frozen `PlaneWave.not_causalGeneric`). -/
theorem p07Plus_planeWave_elimination (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ¬ (PlaneWave.spacetime q hq).CausalGeneric :=
  PlaneWave.not_causalGeneric (q := q) hq

/-- **The full-cosmic-time flat FLRW family is eliminated** (frozen
`CosmicFlrw.not_TPA_and_causalGeneric`). -/
theorem p07Plus_flrw_elimination (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) :
    ¬ ((CosmicFlrw.spacetime a ha hpos).TimelikePlateauAverage ∧
      (CosmicFlrw.spacetime a ha hpos).CausalGeneric) :=
  CosmicFlrw.not_TPA_and_causalGeneric (a := a) ha hpos

/-- `P07PlusCandidateElimination` (all three clauses, no witness asserted). -/
theorem p07PlusCandidateElimination : P07PlusCandidateElimination E X :=
  ⟨fun S hc => p07Plus_causallyComplete_elimination S hc,
    fun q hq => p07Plus_planeWave_elimination q hq,
    fun a ha hpos => p07Plus_flrw_elimination a ha hpos⟩

end P07PlusSpec

end SingularityLab.Geometry
