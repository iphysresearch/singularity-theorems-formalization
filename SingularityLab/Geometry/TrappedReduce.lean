import SingularityLab.Geometry.HawkingPenrose

/-!
# SG-04 B: from a compact locally achronal set with compact horismos to a trapped set

The abstract HP theorem (SG-03) needs a *trapped set*: non-empty, achronal, closed, with compact
`E⁺`.  A closed trapped surface or a compact spacelike hypersurface need not be achronal.  Here,
for a compact set `Z` that is only **locally achronal** (`IsLocallyAchronal`: every point has a
neighbourhood `U` with `Z ∩ U` achronal), we show (Senovilla 1998 Prop. 4.3; Minguzzi 2019,
arXiv:1709.06494v4, Prop. 2.253 and the remark after it) that

  `A = Z \ I⁺(Z)` is non-empty, closed, achronal, `I⁺(A) = I⁺(Z)` and `E⁺(A) = E⁺(Z)`,

so `A` is a future trapped set as soon as `E⁺(Z)` is compact (`isFutureTrapped_inner`).  No global
achronality, Cauchy surface or global hyperbolicity is used; the only input besides compactness is
local achronality, which for spacelike submanifolds is proved in `SpacelikePatch`.

Proof of `I⁺(Z) ⊆ I⁺(A)`: otherwise every point of `Z ∩ I⁻(q)` has a chronological predecessor in
`Z ∩ I⁻(q)`, giving an infinite descending chain `p₀ ≫ p₁ ≫ …` in `Z`; by the pigeonhole principle
on a finite cover by locally achronal pieces two chain points lie in the same piece, contradicting
its achronality (`no_descending_chain`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- `Z` is **locally achronal**: every point of `Z` has a neighbourhood `U` with `Z ∩ U`
achronal (in the whole space-time). -/
def IsLocallyAchronal (Z : Set X) : Prop := ∀ z ∈ Z, ∃ U ∈ 𝓝 z, S.IsAchronal (Z ∩ U)

variable {S}

theorem rev_isLocallyAchronal {Z : Set X} : S.rev.IsLocallyAchronal Z ↔ S.IsLocallyAchronal Z := by
  simp only [IsLocallyAchronal, rev_isAchronal]

theorem IsAchronal.isLocallyAchronal {Z : Set X} (h : S.IsAchronal Z) : S.IsLocallyAchronal Z :=
  fun _ _ => ⟨univ, univ_mem, IsAchronal.subset S h inter_subset_left⟩

/-- **No infinite descending chronological chain in a compact locally achronal set.** -/
theorem no_descending_chain {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z)
    {p : ℕ → X} (hpZ : ∀ k, p k ∈ Z) (hstep : ∀ k, S.Chron (p (k + 1)) (p k)) : False := by
  classical
  have hU : ∀ z : X, ∃ U : Set X, z ∈ Z → U ∈ 𝓝 z ∧ S.IsAchronal (Z ∩ U) := fun z => by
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
  have hchain : ∀ k d, S.Chron (p (k + d + 1)) (p k) := by
    intro k d
    induction d with
    | zero => exact hstep k
    | succ d ih =>
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by ring]
      exact (hstep _).trans ih
  obtain ⟨j, k, hjk, heq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  have key : ∀ j k, j < k → idx j = idx k → False := by
    intro j k hjk heq
    obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - j - 1, by omega⟩
    have hi := hFZ (idx j).1 (idx j).2
    refine (hU _ hi).2 (p (j + d + 1)) ⟨hpZ _, ?_⟩ (p j) ⟨hpZ _, ?_⟩ (hchain j d)
    · rw [heq]; exact interior_subset (hidx _)
    · exact interior_subset (hidx j)
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h heq
  · exact key k j h heq.symm

/-- **`I⁺(Z) = I⁺(Z \ I⁺(Z))`** for compact locally achronal `Z`. -/
theorem IFut_subset_IFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z) :
    S.IFut Z ⊆ S.IFut (Z \ S.IFut Z) := by
  classical
  rintro q ⟨p₀, hp₀, hp₀q⟩
  by_contra hno
  have hstep : ∀ p : X, ∃ p' : X, p ∈ Z → S.Chron p q → p' ∈ Z ∧ S.Chron p' p := by
    intro p
    by_cases h : p ∈ Z ∧ S.Chron p q
    · have hpI : p ∈ S.IFut Z := by
        by_contra hpI
        exact hno ⟨p, ⟨h.1, hpI⟩, h.2⟩
      obtain ⟨p', hp', hpp⟩ := hpI
      exact ⟨p', fun _ _ => ⟨hp', hpp⟩⟩
    · exact ⟨p, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose st hst using hstep
  set p : ℕ → X := fun k => Nat.rec (motive := fun _ => X) p₀ (fun _ y => st y) k
  have hinv : ∀ k, p k ∈ Z ∧ S.Chron (p k) q := by
    intro k
    induction k with
    | zero => exact ⟨hp₀, hp₀q⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hst _ ih.1 ih.2
      exact ⟨h1, h2.trans ih.2⟩
  exact no_descending_chain hZc hloc (fun k => (hinv k).1) fun k => (hst _ (hinv k).1 (hinv k).2).2

/-- `Z \ I⁺(Z)` is non-empty for non-empty compact locally achronal `Z`. -/
theorem inner_nonempty {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z)
    (hZn : Z.Nonempty) : (Z \ S.IFut Z).Nonempty := by
  classical
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  have hstep : ∀ p : X, ∃ p' : X, p ∈ Z → p' ∈ Z ∧ S.Chron p' p := by
    intro p
    by_cases h : p ∈ Z
    · have hpI : p ∈ S.IFut Z := by
        by_contra hpI
        have : p ∈ Z \ S.IFut Z := ⟨h, hpI⟩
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
  exact no_descending_chain hZc hloc hinv fun k => (hst _ (hinv k)).2

/-- **`E⁺(Z \ I⁺(Z)) = E⁺(Z)`** for compact locally achronal `Z`. -/
theorem EFut_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z) :
    S.EFut (Z \ S.IFut Z) = S.EFut Z := by
  have hI : S.IFut (Z \ S.IFut Z) = S.IFut Z :=
    Subset.antisymm (fun _ ⟨x, hx, h⟩ => ⟨x, hx.1, h⟩) (IFut_subset_IFut_inner hZc hloc)
  ext q
  simp only [EFut, Set.mem_sdiff, hI]
  constructor
  · rintro ⟨⟨x, hx, h⟩, hq⟩; exact ⟨⟨x, hx.1, h⟩, hq⟩
  · rintro ⟨⟨x, hx, h⟩, hq⟩
    refine ⟨⟨x, ⟨hx, fun ⟨z, hz, hzx⟩ => hq ⟨z, hz, hzx.trans_caus h⟩⟩, h⟩, hq⟩

/-- **Reduction to a future trapped set**: a non-empty compact locally achronal set with compact
future horismos yields the future trapped set `Z \ I⁺(Z)`. -/
theorem isFutureTrapped_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z)
    (hZn : Z.Nonempty) (hE : IsCompact (S.EFut Z)) : S.IsFutureTrapped (Z \ S.IFut Z) := by
  refine ⟨inner_nonempty hZc hloc hZn, fun x hx y hy hxy => hy.2 ⟨x, hx.1, hxy⟩,
    hZc.isClosed.sdiff (S.isOpen_IFut Z), ?_⟩
  rw [EFut_inner hZc hloc]; exact hE

/-- **Reduction to a past trapped set** (time reversal). -/
theorem isPastTrapped_inner {Z : Set X} (hZc : IsCompact Z) (hloc : S.IsLocallyAchronal Z)
    (hZn : Z.Nonempty) (hE : IsCompact (S.EPast Z)) : S.IsPastTrapped (Z \ S.IPast Z) := by
  have h := isFutureTrapped_inner (S := S.rev) hZc (rev_isLocallyAchronal.2 hloc) hZn
    (by rw [rev_EFut]; exact hE)
  rw [rev_IFut] at h
  exact isPastTrapped_iff_rev.2 h

end LorentzSpacetime

end SingularityLab.Geometry
