import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Actual endpoint length/image competitors, compact-region all-connector uniform length,
-- and a real supremum construction of the actual near-maximal family.
-- The limiting two-sided length-maximal geodesic has not yet been constructed.
-- C2CLIn includes an endpoint-free reflexive-zero alternative; chronology excludes that
-- branch when selecting connectors between the actual Chron endpoint pairs below.
#check PWC2.exists_piece_c2
#check PWC2.glue_c2
#check properTimeC2_nonneg_of_le
#check CCPiece.tendsto_properTimeC2_left
#check properTimeC2_comp_neg
#check isOpen_c2ChartT
#check exists_c2_end_nbhd_in
#check exists_c2_start_nbhd_in
#check c2_chron_open_len_in
#check C2CLIn
#check C2TL
#check properTimeC2_split
#check c2_not_TL_of_nearMax
#check c2_greedy_chain
#check properTimeC2_chain
#check C2LocalChart.continuousOn_logLength
#check C2LocalChart.properTimeC2_le_logLength
#check exists_c2CausalCover
#check C2CausalCover.exists_properTimeC2_bound
#check exists_properTimeC2_bound_of_compact
#check exists_bound_c2CLIn
#check exists_c2_nearMax_family

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}
example (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate)
    {K : Set X} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b → (∀ t ∈ Set.Icc a b, c t ∈ K) → S.properTimeC2 c a b ≤ B :=
  exists_properTimeC2_bound_of_compact hK (fun x _ => c2_stronglyCausal_of_HP hchr hconj x)
example (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate)
    {p q : ℕ → X} (hpq : ∀ n, S.C2Chron (p n) (q n)) :
    ∃ C : ℕ → Set X, (∀ n, IsCompact (C n)) ∧
      (∀ Q, IsCompact Q → ∀ᶠ n in Filter.atTop, Q ⊆ C n) ∧
      ∃ (c : ℕ → ℝ → X) (a b : ℕ → ℝ),
        (∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n)) ∧
        (∀ n, c n (a n) = p n) ∧ (∀ n, c n (b n) = q n) ∧
        (∀ n, ∀ t ∈ Set.Icc (a n) (b n), c n t ∈ C n) ∧
        ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
          ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1) :=
  exists_c2_nearMax_family hchr (c2_stronglyCausal_of_HP hchr hconj) hpq
end

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms PWC2.exists_piece_c2
#print axioms PWC2.glue_c2
#print axioms properTimeC2_nonneg_of_le
#print axioms CCPiece.tendsto_properTimeC2_left
#print axioms properTimeC2_comp_neg
#print axioms isOpen_c2ChartT
#print axioms exists_c2_end_nbhd_in
#print axioms exists_c2_start_nbhd_in
#print axioms c2_chron_open_len_in
#print axioms properTimeC2_split
#print axioms c2_not_TL_of_nearMax
#print axioms c2_greedy_chain
#print axioms properTimeC2_chain
#print axioms C2LocalChart.continuousOn_logLength
#print axioms C2LocalChart.properTimeC2_le_logLength
#print axioms exists_c2CausalCover
#print axioms C2CausalCover.exists_properTimeC2_bound
#print axioms exists_properTimeC2_bound_of_compact
#print axioms exists_bound_c2CLIn
#print axioms exists_c2_nearMax_family
