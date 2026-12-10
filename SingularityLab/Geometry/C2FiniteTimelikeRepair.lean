import SingularityLab.Geometry.C2CausalRelations
import SingularityLab.Geometry.C2LinearRepairTimelike

/-!
# Finite repaired timelike pieces give an actual chronological connection

The inputs here are actual finite curves, their checked timelike pieces and exact endpoint
values. Chronology composes these witnesses into an actual finite piecewise C¹ curve.
A finite intersection supplies one positive parameter radius; no limiting curve, affine chart
transition, or equality of the one-sided velocities is needed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Compose a nonempty finite list of actual timelike pieces, with their actual endpoints. -/
theorem c2Chron_of_finite_tlPieces {N : ℕ} (hN : 0 < N)
    {x : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hpiece : ∀ i < N, S.TLPiece (c i) (a i) (b i))
    (hleft : ∀ i < N, c i (a i) = x i)
    (hright : ∀ i < N, c i (b i) = x (i + 1)) :
    S.C2Chron (x 0) (x N) := by
  have hedge : ∀ i < N, S.C2Chron (x i) (x (i + 1)) := by
    intro i hi
    exact ⟨c i, a i, b i, PWC2.piece (c i) (hpiece i hi) (fun _ _ => rfl),
      hleft i hi, hright i hi, fun _ _ => mem_univ _⟩
  have hprefix : ∀ k, k < N → S.C2Chron (x 0) (x (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun hk => hedge 0 hk
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hedge (k + 1) hk)
  have h := hprefix (N - 1) (by omega)
  simpa only [Nat.sub_add_cancel hN] using h

/-- Actual endpoint values may vary with the variation parameter. The finite intersection
constructs one positive radius on which all repaired pieces compose. -/
theorem c2Chron_of_finite_eventual_tlPieces {N : ℕ} (hN : 0 < N)
    {x : ℝ → ℕ → X} {c : ℕ → ℝ → ℝ → X} {a b : ℕ → ℝ}
    (hpiece : ∀ i < N, ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
      S.TLPiece (c i s) (a i) (b i) ∧
        c i s (a i) = x s i ∧ c i s (b i) = x s (i + 1)) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (x s 0) (x s N) := by
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin N, s ≠ 0 →
      S.TLPiece (c i s) (a i) (b i) ∧
        c i s (a i) = x s i ∧ c i s (b i) = x s (i + 1) :=
    Filter.eventually_all.mpr fun i => hpiece i i.isLt
  have hchron : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 →
      S.C2Chron (x s 0) (x s N) := by
    filter_upwards [hall] with s hs
    intro hs0
    exact S.c2Chron_of_finite_tlPieces hN (x := x s) (c := fun i => c i s)
      (a := a) (b := b)
      (fun i hi => (hs ⟨i, hi⟩ hs0).1)
      (fun i hi => (hs ⟨i, hi⟩ hs0).2.1)
      (fun i hi => (hs ⟨i, hi⟩ hs0).2.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hchron
  refine ⟨δ, hδ, fun s hs0 hs => hball ?_ hs0⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs

end LorentzSpacetimeC2

end SingularityLab.Geometry
