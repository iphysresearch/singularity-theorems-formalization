import SingularityLab.Geometry.C2HorismosInnerRelations

/-! Actual relation-algebra port of compact locally achronal
inner-set extraction. Local achronality is an explicit geometric obligation; this file does
not infer it from chronology or compact EFut. No smooth geometry or core provider. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}
def C2IsLocallyAchronal (S : LorentzSpacetimeC2 E X) (Z : Set X) : Prop :=
  ∀ z ∈ Z, ∃ U ∈ 𝓝 z, S.C2IsAchronal (Z ∩ U)

/-- **No infinite descending chronological chain in a compact locally achronal set.** -/
theorem c2_no_descending_chain {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    {p : ℕ → X} (hpZ : ∀ k, p k ∈ Z) (hstep : ∀ k, S.C2Chron (p (k + 1)) (p k)) : False := by
  classical
  have hU : ∀ z : X, ∃ U : Set X, z ∈ Z → U ∈ 𝓝 z ∧ S.C2IsAchronal (Z ∩ U) := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨U, hU, ha⟩ := hloc z hz; exact ⟨U, fun _ => ⟨hU, ha⟩⟩
    · exact ⟨univ, fun h => absurd h hz⟩
  choose U hU using hU
  obtain ⟨F, hFZ, hcov⟩ := hZc.elim_nhds_subcover (fun z => interior (U z))
    fun z hz => interior_mem_nhds.2 (hU z hz).1
  have hidx : ∀ k, ∃ i : F, p k ∈ interior (U i) := fun k => by
    have := hcov (hpZ k)
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨⟨i, hi⟩, h⟩
  choose idx hidx using hidx
  have hchain : ∀ k d, S.C2Chron (p (k + d + 1)) (p k) := by
    intro k d
    induction d with
    | zero => exact hstep k
    | succ d ih =>
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by ring]
      exact (hstep (k + d + 1)).trans ih
  obtain ⟨j, k, hjk, heq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have key : ∀ j k, j < k → idx j = idx k → False := by
    intro j k hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have hi := hFZ (idx j).1 (idx j).2
    refine (hU _ hi).2 ⟨hpZ _, ?_⟩ ⟨hpZ _, ?_⟩ (hchain j d)
    · rw [heq]; exact interior_subset (hidx _)
    · exact interior_subset (hidx j)
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h heq
  · exact key k j h heq.symm

/-- **`I⁺(Z) = I⁺(Z \ I⁺(Z))`** for compact locally achronal `Z`. -/
theorem c2IFut_subset_c2IFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z) :
    S.C2IFut Z ⊆ S.C2IFut (Z \ S.C2IFut Z) := by
  classical
  rintro q ⟨p₀, hp₀, hp₀q⟩
  by_contra hno
  have hstep : ∀ p : X, ∃ p' : X, p ∈ Z → S.C2Chron p q → p' ∈ Z ∧ S.C2Chron p' p := by
    intro p
    by_cases h : p ∈ Z ∧ S.C2Chron p q
    · have hpI : p ∈ S.C2IFut Z := by
        by_contra hpI
        exact hno ⟨p, ⟨h.1, hpI⟩, h.2⟩
      obtain ⟨p', hp', hpp⟩ := hpI
      exact ⟨p', fun _ _ => ⟨hp', hpp⟩⟩
    · exact ⟨p, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose st hst using hstep
  set p : ℕ → X := fun k => Nat.rec (motive := fun _ => X) p₀ (fun _ y => st y) k
  have hinv : ∀ k, p k ∈ Z ∧ S.C2Chron (p k) q := by
    intro k
    induction k with
    | zero => exact ⟨hp₀, hp₀q⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hst _ ih.1 ih.2
      exact ⟨h1, h2.trans ih.2⟩
  exact c2_no_descending_chain hZc hloc (fun k => (hinv k).1) fun k => (hst _ (hinv k).1 (hinv k).2).2

/-- `Z \ I⁺(Z)` is non-empty for non-empty compact locally achronal `Z`. -/
theorem c2_inner_nonempty_of_locallyAchronal {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    (hZn : Z.Nonempty) : (Z \ S.C2IFut Z).Nonempty := by
  classical
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  have hstep : ∀ p : X, ∃ p' : X, p ∈ Z → p' ∈ Z ∧ S.C2Chron p' p := by
    intro p
    by_cases h : p ∈ Z
    · have hpI : p ∈ S.C2IFut Z := by
        by_contra hpI
        have : p ∈ Z \ S.C2IFut Z := ⟨h, hpI⟩
        rw [hno] at this; exact this
      obtain ⟨p', hp', hpp⟩ := hpI
      exact ⟨p', fun _ => ⟨hp', hpp⟩⟩
    · exact ⟨p, fun h1 => absurd h1 h⟩
  choose st hst using hstep
  obtain ⟨p₀, hp₀⟩ := hZn
  set p : ℕ → X := fun k => Nat.rec (motive := fun _ => X) p₀ (fun _ y => st y) k
  have hinv : ∀ k, p k ∈ Z := by
    intro k
    induction k with
    | zero => exact hp₀
    | succ k ih => exact (hst _ ih).1
  exact c2_no_descending_chain hZc hloc hinv fun k => (hst _ (hinv k)).2

/-- **`E⁺(Z \ I⁺(Z)) = E⁺(Z)`** for compact locally achronal `Z`. -/
theorem c2EFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z) :
    S.C2EFut (Z \ S.C2IFut Z) = S.C2EFut Z := by
  have hI : S.C2IFut (Z \ S.C2IFut Z) = S.C2IFut Z :=
    Subset.antisymm (fun _ ⟨x, hx, h⟩ => ⟨x, hx.1, h⟩) (c2IFut_subset_c2IFut_inner hZc hloc)
  ext q
  change (q ∈ S.C2JFut (Z \ S.C2IFut Z) ∧ q ∉ S.C2IFut (Z \ S.C2IFut Z)) ↔
    (q ∈ S.C2JFut Z ∧ q ∉ S.C2IFut Z)
  rw [hI]
  constructor
  · rintro ⟨⟨x, hx, h⟩, hq⟩; exact ⟨⟨x, hx.1, h⟩, hq⟩
  · rintro ⟨⟨x, hx, h⟩, hq⟩
    refine ⟨⟨x, ⟨hx, fun ⟨z, hz, hzx⟩ => hq ⟨z, hz, hzx.trans_caus h⟩⟩, h⟩, hq⟩

/-- **Reduction to a future trapped set**: a non-empty compact locally achronal set with compact
future horismos yields the future trapped set `Z \ I⁺(Z)`. -/
theorem c2_isFutureTrapped_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.C2IsLocallyAchronal Z)
    (hZn : Z.Nonempty) (hE : IsCompact (S.C2EFut Z)) : S.C2IsFutureTrapped (Z \ S.C2IFut Z) := by
  refine ⟨c2_inner_nonempty_of_locallyAchronal hZc hloc hZn, fun x hx y hy hxy => hy.2 ⟨x, hx.1, hxy⟩,
    hZc.isClosed.sdiff (S.isOpen_c2IFut Z), ?_⟩
  rw [c2EFut_inner hZc hloc]; exact hE


end LorentzSpacetimeC2
end SingularityLab.Geometry
