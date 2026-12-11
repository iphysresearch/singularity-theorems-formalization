import SingularityLab.Geometry.C2CausalSets
import SingularityLab.Geometry.C2HPDefs

/-!
A genuine compact-source minimum under actual chronology.
Only actual Chron openness/transitivity and finite compact subcovers are used. No local
achronality, strong causality, limit-curve theorem, EFut compactness or core provider is needed.
This proves nonemptiness and a closed achronal inner subset, not equality of their horismos sets.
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
variable {S : LorentzSpacetimeC2 E X}

/-- Every nonempty compact source has a point with NO chronological predecessor in that same
source, provided the actual spacetime is chronological. -/
theorem c2_inner_nonempty_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (K \ S.C2IFut K).Nonempty := by
  classical
  by_contra hno
  have hKI : K ⊆ S.C2IFut K := by
    intro p hp
    by_contra hpI
    exact hno ⟨p, hp, hpI⟩
  let U (p : K) : Set X := {q | S.C2Chron p q}
  have hU : ∀ p, IsOpen (U p) := fun p => S.isOpen_c2ChronFuture p
  have hcov : K ⊆ ⋃ p : K, U p := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hKI hp
    exact mem_iUnion.2 ⟨⟨q, hq⟩, hqp⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU hcov
  have hpred : ∀ p : K, ∃ q : F, S.C2Chron q.1 p := by
    intro p
    have h := hF p.2
    simp only [mem_iUnion] at h
    obtain ⟨q, hqF, hqp⟩ := h
    exact ⟨⟨q, hqF⟩, hqp⟩
  obtain ⟨p₀, hp₀⟩ := hKn
  obtain ⟨q₀, hq₀⟩ := hpred ⟨p₀, hp₀⟩
  choose g hg using (fun q : F => hpred q.1)
  let seq : ℕ → F := fun n => Nat.rec (motive := fun _ => F) q₀ (fun _ q => g q) n
  have hstep : ∀ n, S.C2Chron (seq (n + 1)).1 (seq n).1 := fun n => hg (seq n)
  have hchain : ∀ n d, S.C2Chron (seq (n + d + 1)).1 (seq n).1 := by
    intro n d
    induction d with
    | zero => exact hstep n
    | succ d ih =>
      rw [show n + (d + 1) + 1 = n + d + 1 + 1 by ring]
      exact (hstep (n + d + 1)).trans ih
  obtain ⟨j, k, hjk, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have key : ∀ j k, j < k → seq j = seq k → False := by
    intro j k hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have h := hchain j d
    rw [← heq] at h
    exact hchr _ h
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h heq
  · exact key k j h heq.symm

theorem c2EFut_nonempty_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (S.C2EFut K).Nonempty := by
  obtain ⟨p, hpK, hpI⟩ := c2_inner_nonempty_of_compact_chronological hK hKn hchr
  exact ⟨p, ⟨p, hpK, C2Caus.refl p⟩, hpI⟩

/-- The minimum subset is an actual nonempty closed achronal set. Compactness of ITS
horismos is still a separate obligation and is not supplied by this theorem. -/
theorem c2_inner_closed_achronal_of_compact_chronological {K : Set X}
    (hK : IsCompact K) (hKn : K.Nonempty) (hchr : S.C2IsChronological) :
    (K \ S.C2IFut K).Nonempty ∧ IsClosed (K \ S.C2IFut K) ∧
      S.C2IsAchronal (K \ S.C2IFut K) := by
  refine ⟨c2_inner_nonempty_of_compact_chronological hK hKn hchr,
    hK.isClosed.sdiff (S.isOpen_c2IFut K), ?_⟩
  intro x hx y hy hxy
  exact hy.2 ⟨x, hx.1, hxy⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
