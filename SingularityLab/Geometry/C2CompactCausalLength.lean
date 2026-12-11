import SingularityLab.Geometry.C2FiniteCausalCover
import SingularityLab.Geometry.C2LengthInside

/-!
One proved uniform actual proper-time bound for EVERY
original finite-PW causal connector contained in a compact actual SC region.
The constant is constructed from a genuine finite SC cover and compact local
endpoint products. No uniform-length, limiting-curve or maximizing provider is an
input. The CLIn reflexive zero-length convention needs no endpoint in K.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The finite-cover data yield an actual uniform length bound. All local bounds
are proved from compactness and actual log-length continuity in this proof. -/
theorem C2CausalCover.exists_properTimeC2_bound {K : Set X} (C : C2CausalCover S K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b → (∀ t ∈ Icc a b, c t ∈ K) →
        S.properTimeC2 c a b ≤ B := by
  classical
  have hbounds : ∀ i : X, ∃ B : ℝ, i ∈ C.F →
      ∀ x ∈ closure (C.V i), ∀ y ∈ closure (C.V i), (C.L i).logLength x y ≤ B := by
    intro i
    by_cases hi : i ∈ C.F
    · have hsub : closure (C.V i) ⊆ (C.L i).outerSet :=
        (C.hVV' i hi).trans (C.hV'R i hi)
      have hprod := (C.hVc i hi).prod (C.hVc i hi)
      have hcont := (C.L i).continuousOn_logLength.mono (prod_mono hsub hsub)
      obtain ⟨B, hB⟩ := hprod.bddAbove_image hcont
      exact ⟨B, fun _ x hx y hy => hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose Bi hBi using hbounds
  let M : ℝ := ∑ i ∈ C.F, |Bi i|
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hBiM : ∀ i ∈ C.F, Bi i ≤ M := by
    intro i hi
    exact (le_abs_self (Bi i)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (Bi j)) hi)
  refine ⟨(C.F.card : ℝ) * M, mul_nonneg (by positivity) hM0,
    fun c a b hc htrace => ?_⟩
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  obtain ⟨m, τ, ι, hm, hτ0, hτm, hmono, hprop⟩ :=
    c2_greedy_chain (R := fun i => (C.L i).outerSet)
      C.hVo C.hVV' C.hsc C.hV'R hc C.F.card C.F subset_rfl le_rfl
      a ⟨le_rfl, hab.le⟩ (fun t ht => C.hcov (htrace t ht))
  have hb := c2_chain_bounds hmono
  have hτI : ∀ j ≤ m, a ≤ τ j ∧ τ j ≤ b := by
    intro j hj
    exact ⟨hτ0 ▸ (hb j hj).1, hτm ▸ (hb j hj).2⟩
  have hcell : ∀ j < m, S.properTimeC2 c (τ j) (τ (j + 1)) ≤ M := by
    intro j hj
    obtain ⟨hi, hx, hy, hR⟩ := hprop j hj
    rcases eq_or_lt_of_le (hmono j hj) with heq | hlt
    · rw [heq]
      simpa [properTimeC2] using hM0
    · have hlocal := (C.L (ι j)).properTimeC2_le_logLength
        (hc.restrict (hτI j hj.le).1 hlt (hτI (j + 1) hj).2) hR
      calc S.properTimeC2 c (τ j) (τ (j + 1))
          ≤ (C.L (ι j)).logLength (c (τ j)) (c (τ (j + 1))) := hlocal
        _ ≤ Bi (ι j) := hBi (ι j) hi _ hx _ hy
        _ ≤ M := hBiM _ hi
  rw [properTimeC2_chain hc hτ0 hτm hmono]
  calc (∑ j ∈ Finset.range m, S.properTimeC2 c (τ j) (τ (j + 1)))
      ≤ ∑ _j ∈ Finset.range m, M :=
        Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.1 hj))
    _ = (m : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ (C.F.card : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hM0

/-- Uniform actual proper time on a compact region with actual SC at every point
of that region. The ONE constant applies to all original finite PW connectors,
all endpoints and all finite affine parameter intervals inside K. -/
theorem exists_properTimeC2_bound_of_compact {K : Set X} (hK : IsCompact K)
    (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b → (∀ t ∈ Icc a b, c t ∈ K) →
        S.properTimeC2 c a b ≤ B := by
  obtain ⟨C⟩ := S.exists_c2CausalCover hK hsc
  exact C.exists_properTimeC2_bound

/-- Prescribed endpoint CLIn lengths are bounded, including its endpoint-free
reflexive-zero convention. This is the actual input for a supremum construction. -/
theorem exists_bound_c2CLIn {K : Set X} (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x)
    (hK : IsCompact K) (x y : X) :
    ∃ B : ℝ, ∀ ℓ, S.C2CLIn K x y ℓ → ℓ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_properTimeC2_bound_of_compact hK hsc
  refine ⟨B, fun ℓ hℓ => ?_⟩
  rcases hℓ with ⟨heq, rfl⟩ | ⟨c, a, b, hc, hca, hcb, htrace, rfl⟩
  · exact hB0
  · exact hB c a b hc htrace

end LorentzSpacetimeC2
end SingularityLab.Geometry
