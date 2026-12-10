import SingularityLab.Geometry.C2FocalTimelikeBridge
import SingularityLab.Geometry.C2Q3Continuation

/-!
# Corrected focal slices as global chronology

The SG40 consumer produces an actual finite piecewise future-timelike curve with specified
endpoints.  This module converts that local/finite output to the existing global `C2Chron`
relation.  It does not add any global hyperbolicity or limit-curve argument.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec SG32Spec SG34Spec SG35Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Every admissible small corrected slice supplied by the focal/SG40 bridge gives a global
chronological relation between its prescribed endpoints. -/
theorem C2FocalTimelikeResult.to_global_chronology
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F)
    (hR : C2FocalTimelikeResult (S := S) F D) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • (∑ a, F.c a • u a))) (normalGeo S σ ℓ u₀ D.b) := by
  rcases hR with ⟨ν, hν0, hνb, hνc, δ, hδ, hfamily⟩
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  have hPW := hfamily s hs hsδ
  have hIn : S.ChronIn (Set.univ : Set X)
      (σ (u₀ + s • (∑ a, F.c a • u a))) (normalGeo S σ ℓ u₀ D.b) := by
    refine ⟨corrSurfFam S σ ℓ u₀ (∑ a, F.c a • u a) D.V₁ D.V₂ D.τ F.t₁ D.e₂ ν D.L₁ D.L₂ s,
      0, D.b, hPW.2.2, ?_, ?_, ?_⟩
    · exact hPW.1
    · exact hPW.2.1
    · intro t ht
      exact Set.mem_univ _
  exact S.chronIn_to_global hIn

/-- A corrected focal slice cannot have both prescribed endpoints on an achronal set.  This is the
explicit local-to-global causal obstruction that a later Cauchy-projection argument may consume. -/
theorem C2FocalTimelikeResult.not_achronal_pair
    {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ℓ : (Fin d → ℝ) → E}
    {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) d σ ℓ u₀ u J)
    (D : C2FocalSG40Provider (S := S) F)
    (hR : C2FocalTimelikeResult (S := S) F D)
    {A : Set X} (hA : S.C2IsAchronal A) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈ A ∧
        normalGeo S σ ℓ u₀ D.b ∈ A) := by
  rcases C2FocalTimelikeResult.to_global_chronology F D hR with ⟨δ, hδ, hchron⟩
  refine ⟨δ, hδ, fun s hs hsδ hmem => ?_⟩
  exact hA hmem.1 hmem.2 (hchron s hs hsδ)

end LorentzSpacetimeC2

end SingularityLab.Geometry
