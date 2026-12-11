import SingularityLab.Geometry.C2CompactHorizon
import Mathlib.Topology.Compactness.SigmaCompact

/-!
Noncompact actual development and actual escaping
sequence. Chronology is the ORIGINAL HP hypothesis, retained explicitly here
rather than relying on an as-yet unported SC=>chronology convenience lemma.
No noncompact Cauchy surface, GH or escaping-sequence provider is assumed.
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
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}

/-- Noncompactness is a conclusion from original chronology and actual SC,
not an external noncompact-Cauchy premise. -/
theorem not_isCompact_closure_c2DPlusT (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) :
    ¬ IsCompact (closure (S.C2DPlusT (S.C2EFut Z))) := by
  classical
  intro hK
  let D := S.C2DPlusT (S.C2EFut Z)
  have hHc : IsCompact (S.C2HPlus (S.C2EFut Z)) :=
    hK.of_isClosed_subset (isClosed_closure.sdiff (isOpen_c2IPast D)) sdiff_subset
  have hH := c2HPlus_eq_empty_of_isCompact hsc hZc hZa hHc
  have hsub : closure D ⊆ ⋃ d : D, {u | S.C2Chron u d} := by
    intro x hx
    have hx' : x ∈ S.C2IPast D := by
      by_contra h
      have hbad : x ∈ S.C2HPlus (S.C2EFut Z) := ⟨hx, h⟩
      rw [hH] at hbad
      exact hbad
    obtain ⟨d, hd, hxd⟩ := hx'
    exact mem_iUnion.2 ⟨⟨d, hd⟩, hxd⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
    (fun d => S.isOpen_c2ChronPast _) hsub
  have hg : ∀ x : X, ∃ d : D, x ∈ closure D → d ∈ t ∧ S.C2Chron x d := by
    intro x
    by_cases hx : x ∈ closure D
    · have hc := ht hx
      simp only [mem_iUnion] at hc
      obtain ⟨d, hd, h⟩ := hc
      exact ⟨d, fun _ => ⟨hd, h⟩⟩
    · obtain ⟨z, hz⟩ := hZn
      exact ⟨⟨z, subset_c2DPlusT _ (hZa.subset_c2EFut hz)⟩,
        fun h => absurd h hx⟩
  choose g hg using hg
  obtain ⟨z, hz⟩ := hZn
  let x : ℕ → X := fun k => Nat.rec (motive := fun _ => X) z
    (fun _ y => (g y : X)) k
  have hxD : ∀ k, x k ∈ closure D := by
    intro k
    cases k with
    | zero => exact subset_closure (subset_c2DPlusT _ (hZa.subset_c2EFut hz))
    | succ k => exact subset_closure (g (x k)).2
  have hstep : ∀ k, S.C2Chron (x k) (x (k + 1)) :=
    fun k => (hg (x k) (hxD k)).2
  have hchain : ∀ k d, S.C2Chron (x k) (x (k + d + 1)) := by
    intro k d
    induction d with
    | zero => exact hstep k
    | succ d ih =>
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by ring]
      exact ih.trans (hstep (k + d + 1))
  obtain ⟨j, hj, k, hk, hjk, hijk⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (t.card + 1)) (t := t) (f := fun k => g (x k))
      (by simp) (fun k _ => (hg (x k) (hxD k)).1)
  have key : ∀ j k, j < k → g (x j) = g (x k) → False := by
    intro j k hjk hijk
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have h1 : x (j + 1) = x (j + d + 1 + 1) := by
      show (g (x j) : X) = (g (x (j + d + 1)) : X)
      rw [hijk]
    have h2 : S.C2Chron (x (j + 1)) (x (j + 1 + d + 1)) := hchain (j + 1) d
    rw [show j + 1 + d + 1 = j + d + 1 + 1 by ring, ← h1] at h2
    exact hchr _ h2
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h hijk
  · exact key k j h hijk.symm

/-- Construct actual future-escaping interior points, with actual chronological
endpoints on the original compact horismos and in its timelike development. -/
theorem exists_c2_escaping_seq (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hA : IsCompact (S.C2EFut Z)) :
    ∃ a y d : ℕ → X,
      (∀ n, a n ∈ S.C2EFut Z ∧ S.C2Chron (a n) (y n) ∧
        S.C2Chron (y n) (d n) ∧ d n ∈ S.C2DPlusT (S.C2EFut Z)) ∧
      Tendsto y atTop (cocompact X) := by
  classical
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let A := S.C2EFut Z
  let D := S.C2DPlusT A
  let Ex := CompactExhaustion.choice X
  obtain ⟨m, hm⟩ := Ex.exists_superset_of_isCompact hA
  have hfar : ∀ n : ℕ, ∃ d ∈ D, d ∉ Ex (n + m) := by
    intro n
    by_contra h
    push Not at h
    exact not_isCompact_closure_c2DPlusT hchr hsc hZn hZc hZa
      ((Ex.isCompact (n + m)).of_isClosed_subset isClosed_closure
        (closure_minimal h (Ex.isCompact (n + m)).isClosed))
  choose d hdD hdEx using hfar
  have hdA : ∀ n, d n ∉ A :=
    fun n h => hdEx n (Ex.subset (by omega) (hm h))
  have hy : ∀ n : ℕ, ∃ a y : X,
      a ∈ A ∧ S.C2Chron a y ∧ S.C2Chron y (d n) ∧ y ∉ Ex (n + m) := by
    intro n
    obtain ⟨c, hc, hc0⟩ := S.exists_c2PastInextTimelike (d n)
    obtain ⟨t, ht, htA⟩ := hdD n c hc hc0
    have ht0 : t < 0 := lt_of_le_of_ne ht fun h => hdA n (by
      rw [← hc0, ← h]
      exact htA)
    obtain ⟨u, hu, huW⟩ := c2_exists_near_left (hc.1 t ht0).continuousOn
      ⟨ht0.le, le_rfl⟩ ht0
      ((Ex.isCompact (n + m)).isClosed.isOpen_compl.mem_nhds
        (by rw [hc0]; exact hdEx n))
    exact ⟨c t, c u, htA, hc.1.chron hu.1 hu.2.le,
      hc0 ▸ hc.1.chron hu.2 le_rfl, huW⟩
  choose a y haA hay hyd hyEx using hy
  refine ⟨a, y, d, fun n => ⟨haA n, hay n, hyd n, hdD n⟩, ?_⟩
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
  obtain ⟨N, hN⟩ := Ex.exists_superset_of_isCompact hQ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hQs fun hyQ => hyEx n (Ex.subset (by omega) (hN hyQ))

end LorentzSpacetimeC2
end SingularityLab.Geometry
