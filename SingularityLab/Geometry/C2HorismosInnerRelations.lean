import SingularityLab.Geometry.C2CausalSets
import SingularityLab.Geometry.C2HPDefs

/-!
Pure actual C² relation steps towards faithful inner-set
extraction. No equality EFut(inner K)=EFut K is asserted for a general compact source.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2IsAchronal_c2EFut (K : Set X) : S.C2IsAchronal (S.C2EFut K) := by
  intro x hx y hy hxy
  obtain ⟨z, hz, hzx⟩ := hx.1
  exact hy.2 ⟨z, hz, hzx.trans_chron hxy⟩

theorem C2IsAchronal.subset_c2EFut {K : Set X} (hK : S.C2IsAchronal K) :
    K ⊆ S.C2EFut K := by
  intro x hx
  refine ⟨⟨x, hx, C2Caus.refl x⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  exact hK hy hx hyx

theorem c2EFut_inner_superset (K : Set X) :
    S.C2EFut K ⊆ S.C2EFut (K \ S.C2IFut K) := by
  rintro y ⟨⟨p, hp, hpy⟩, hy⟩
  have hpI : p ∉ S.C2IFut K := by
    rintro ⟨z, hz, hzp⟩
    exact hy ⟨z, hz, hzp.trans_caus hpy⟩
  refine ⟨⟨p, ⟨hp, hpI⟩, hpy⟩, ?_⟩
  rintro ⟨z, hz, hzy⟩
  exact hy ⟨z, hz.1, hzy⟩

theorem c2EFut_idempotent_of_achronal {K : Set X} (hK : S.C2IsAchronal K) :
    S.C2EFut (S.C2EFut K) = S.C2EFut K := by
  apply Subset.antisymm
  · rintro y ⟨⟨p, hp, hpy⟩, hy⟩
    obtain ⟨z, hz, hzp⟩ := hp.1
    refine ⟨⟨z, hz, hzp.trans hpy⟩, ?_⟩
    rintro ⟨w, hw, hwy⟩
    exact hy ⟨w, hK.subset_c2EFut hw, hwy⟩
  · exact (c2IsAchronal_c2EFut (S := S) K).subset_c2EFut

/-- The frozen faithful trapped-set package already implies compactness of its source;
therefore a future theorem with a compact-source hypothesis can consume it unchanged. -/
theorem C2IsFutureTrapped.isCompact {K : Set X} (hK : S.C2IsFutureTrapped K) :
    IsCompact K :=
  hK.2.2.2.of_isClosed_subset hK.2.2.1 hK.2.1.subset_c2EFut

end LorentzSpacetimeC2
end SingularityLab.Geometry
