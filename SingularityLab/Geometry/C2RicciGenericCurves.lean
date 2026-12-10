import SingularityLab.Geometry.C2RicciNonzeroGeneric

/-! A pointwise actual curvature criterion for every original maximal causal
geodesic quantifier. The actual nonempty affine domain is preserved. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

theorem c2_hpCausalGenericAntisym_of_ricci_ne_zero (hdim : Module.finrank ℝ E = 4)
    (hRic : ∀ x v, S.C2ConeAt x v → (S.met x).ricci (chartAt E x x) v v ≠ 0) :
    S.C2HPCausalGenericAntisym := by
  intro G D hG hC
  obtain ⟨t, ht⟩ := hG.1.2.2.1
  refine ⟨t, ht, ?_⟩
  exact (S.met (G t)).hpIsGenericVecAntisym_of_ricci_ne_zero hdim
    (S.met_mem_U (G t)) (hC t ht).1 (hRic (G t) (vel G t) (hC t ht))

theorem c2_causalGeneric_of_ricci_ne_zero (hdim : Module.finrank ℝ E = 4)
    (hRic : ∀ x v, S.C2ConeAt x v → (S.met x).ricci (chartAt E x x) v v ≠ 0) :
    S.C2CausalGeneric :=
  S.c2_hpCausalGenericAntisym_iff.mp (S.c2_hpCausalGenericAntisym_of_ricci_ne_zero hdim hRic)

theorem c2_hpCausalGenericAntisym_of_ricci_neg (hdim : Module.finrank ℝ E = 4)
    (hRic : ∀ x v, S.C2ConeAt x v → (S.met x).ricci (chartAt E x x) v v < 0) :
    S.C2HPCausalGenericAntisym :=
  S.c2_hpCausalGenericAntisym_of_ricci_ne_zero hdim fun x v hv => (hRic x v hv).ne

end LorentzSpacetimeC2
end SingularityLab.Geometry
