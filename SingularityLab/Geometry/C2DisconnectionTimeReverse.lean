import SingularityLab.Geometry.C2HorizonDisconnection

/-!
Actual time reversal of strong causality, compact causal disconnection and
past trapped sets. All reversals use the original finite PW curve class.
The past trapped-set argument is reduced to the proved future argument without
requiring a separate conjugacy theorem for reversed Jacobi fields.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem C2StronglyCausal.reverse_c2 (hsc : S.C2StronglyCausal) :
    (revC2 S).C2StronglyCausal := by
  intro p U hU
  obtain ⟨V, hV, hVU, hstay⟩ := hsc p U hU
  refine ⟨V, hV, hVU, ?_⟩
  intro c a b hc ha hb t ht
  have hrev : S.C2CausalCurveOn (fun u => c (-u)) (-b) (-a) :=
    ⟨by linarith [hc.1], by simpa only [revC2_revC2] using hc.2.reverse_c2⟩
  have hh := hstay (fun u => c (-u)) (-b) (-a) hrev
    (by simpa only [neg_neg] using hb) (by simpa only [neg_neg] using ha)
    (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using hh

/-- The escaping sequences are exchanged; every original connector is genuinely
reflected, with the same physical hit point and compact set. -/
theorem C2CausalDisconnectionBy.of_rev {K : Set X}
    (h : (revC2 S).C2CausalDisconnectionBy K) : S.C2CausalDisconnectionBy K := by
  obtain ⟨p, q, hp, hq, hpq, hhit⟩ := h
  refine ⟨q, p, hq, hp, fun n => revC2_chron.mp (hpq n), ?_⟩
  intro n c a b hc hca hcb
  have hrev : (revC2 S).C2CausalCurveOn (fun u => c (-u)) (-b) (-a) :=
    ⟨by linarith [hc.1], hc.2.reverse_c2⟩
  obtain ⟨t, ht, hK⟩ := hhit n (fun u => c (-u)) (-b) (-a) hrev
    (by simpa only [neg_neg] using hcb) (by simpa only [neg_neg] using hca)
  exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hK⟩

theorem revC2_c2EFut (Z : Set X) : (revC2 S).C2EFut Z = S.C2EPast Z := by
  ext y
  simp only [C2EFut, C2EPast, mem_setOf_eq, revC2_caus, revC2_chron]

theorem C2IsPastTrapped.reverse_c2 {Z : Set X} (hZ : S.C2IsPastTrapped Z) :
    (revC2 S).C2IsFutureTrapped Z := by
  refine ⟨hZ.1, ?_, hZ.2.2.1, ?_⟩
  · intro x hx y hy hxy
    exact hZ.2.1 hy hx (revC2_chron.mp hxy)
  · rw [revC2_c2EFut]
    exact hZ.2.2.2

/-- The original past trapped-set assumptions give actual causal disconnection
by its own past horismos, with all endpoint and curve quantifiers preserved. -/
theorem C2IsPastTrapped.causalDisconnection {Z : Set X} (hZ : S.C2IsPastTrapped Z)
    (hchr : S.C2IsChronological) (hsc : S.C2StronglyCausal) :
    S.C2CausalDisconnectionBy (S.C2EPast Z) := by
  have hd := hZ.reverse_c2.causalDisconnection
    (revC2_isChronological.mpr hchr) hsc.reverse_c2
  rw [revC2_c2EFut] at hd
  exact hd.of_rev

end LorentzSpacetimeC2
end SingularityLab.Geometry
