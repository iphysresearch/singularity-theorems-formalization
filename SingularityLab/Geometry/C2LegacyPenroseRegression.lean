import SingularityLab.Geometry.C2TrappedWitnessCompatibility

/-!
# Regression diagnoses for the 1494d4ad Penrose interfaces

These are refutations of supplied hypotheses, not singularity theorems.  In particular the
old universal future selector and the unconditional Cauchy double-meet package have no instances.
Keep the diagnoses separate from any future proof by contradiction under causal completeness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace SG32Spec

/-- Null normality does not choose a time orientation. -/
theorem IsNullNormalSurfaceAt.neg {S : LorentzSpacetimeC2 E X} {d : ℕ}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (h : IsNullNormalSurfaceAt S σ ell u₀) :
    IsNullNormalSurfaceAt S σ (fun u => -ell u) u₀ := by
  rcases h with ⟨hsource, hσ, hell, hspace, hnormal, hne⟩
  refine ⟨hsource, hσ, hell.neg, hspace, ?_, neg_ne_zero.mpr hne⟩
  filter_upwards [hnormal] with u hu
  simpa only [map_neg, neg_apply, neg_neg, neg_eq_zero] using hu

end SG32Spec

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Opposite nonzero vectors cannot both be future-directed. -/
theorem c2_not_future_and_neg_future {x : X} {v : E}
    (h : S.IsFutureVecC2 x v) (hn : S.IsFutureVecC2 x (-v)) : False := by
  unfold IsFutureVecC2 at h hn
  rw [map_neg] at hn
  linarith

/-- Regression: the old all-normal `hfuture` premise from 1494d4ad is inconsistent at a
trapped point.  This proof uses no completeness, Ricci sign, or global causality. -/
theorem c2_legacy_universal_future_false
    (D : C2TrappedFocalPointData (S := S))
    (hfuture : ∀ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ),
      σ u₀ = D.point →
      IsNullNormalSurfaceAt S σ ellPlus u₀ →
      IsNullNormalSurfaceAt S σ ellMinus u₀ →
      IsOrthonormalTangent S σ u₀ u →
      S.IsFutureVecC2 (σ u₀) (ellPlus u₀)) : False := by
  obtain ⟨σ, ellPlus, ellMinus, u₀, u, hσ, hPlus, hMinus, hu, -, -⟩ :=
    D.trapped.local_trapped D.point D.point_mem
  exact c2_not_future_and_neg_future
    (hfuture σ ellPlus ellMinus u₀ u hσ hPlus hMinus hu)
    (hfuture σ (fun z => -ellPlus z) ellMinus u₀ u hσ hPlus.neg hMinus hu)

/-- Regression: an unconditional Cauchy double-meet provider is already false before any
completeness assumption is made. -/
theorem C2Q4CauchyProjectionData.false
    {D : C2TrappedAllCausalData (S := S)}
    (P : C2Q4CauchyProjectionData D) : False := by
  obtain ⟨u, hu⟩ := D.trapped.nonempty
  obtain ⟨a, b, ha, hb, hab, haA, hbA⟩ := P.meet u hu
  let W := P.toWitness D hu ha hb hab haA hbA
  exact c2_cauchyDoubleMeet_false S P.cauchy W.maximal W.causal W.double

/-- The historical named weak package has no witness, independently of its future selector. -/
theorem c2_legacy_weak_penrose_data_false (D : C2WeakPenroseData (S := S)) : False := by
  exact (D.focalQ3Q5.q3Meet.toProjectionData D.focalQ3Q5.allCausal D.hQ3).false

end LorentzSpacetimeC2
end SingularityLab.Geometry
