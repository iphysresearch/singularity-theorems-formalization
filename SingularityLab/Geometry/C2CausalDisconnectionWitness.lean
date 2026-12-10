import SingularityLab.Geometry.C2HPGlobalBridge

/-!
# Explicit C² causal-disconnection witness

The HP global bridge uses an escaping-sequence predicate.  This structure exposes its concrete
same-spacetime fields without asserting that such a witness exists.  Its conversion theorem is
purely definitional and can be used to fill the corresponding `C2HPGlobalBridge` field once a
geometric construction is available.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Concrete escaping sequences and finite-curve intersection data for a compact `K`. -/
structure C2CausalDisconnectionWitness (K : Set X) where
  p : ℕ → X
  q : ℕ → X
  p_escape : Tendsto p atTop (cocompact X)
  q_escape : Tendsto q atTop (cocompact X)
  chronological : ∀ n, S.C2Chron (p n) (q n)
  hits : ∀ n (c : ℝ → X) (a b : ℝ), S.C2CausalCurveOn c a b →
    c a = p n → c b = q n → ∃ t ∈ Icc a b, c t ∈ K

theorem C2CausalDisconnectionWitness.toDisconnectionBy {K : Set X}
    (W : C2CausalDisconnectionWitness (S := S) K) :
    S.C2CausalDisconnectionBy K :=
  ⟨W.p, W.q, W.p_escape, W.q_escape, W.chronological, W.hits⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
