import SingularityLab.Geometry.C2TrappedFocalSurfaceBridge
import SingularityLab.Geometry.C2TrappedCongruence
import SingularityLab.Geometry.C2Q3AchronalCauchy
import SingularityLab.Geometry.C2Q3Continuation

/-!
# Same-spacetime trapped witness compatibility

This module packages the local SG34 Jacobi/Ricci provider and the finite Q4 null congruence
provider over one common `C2TrappedSurfaceData`.  The package is a witness contract: it does not
construct either provider from negative expansions, and it does not identify a finite congruence
with the whole-domain Q4 family used under completeness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- One same-spacetime witness carrying both the local focal-index provider and the finite Q4
congruence families.  The two providers are indexed by the very same `trapped` carrier. -/
structure C2TrappedFocalQ4Witness where
  trapped : C2TrappedSurfaceData S
  dim4 : Module.finrank ℝ E = 2 + 1 + 1
  jacobiRicci : ∀ x ∈ trapped.carrier,
    ∀ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ),
      σ u₀ = x →
      IsNullNormalSurfaceAt S σ ellPlus u₀ →
      IsNullNormalSurfaceAt S σ ellMinus u₀ →
      IsOrthonormalTangent S σ u₀ u →
      ∃ J : Fin 2 → ℝ → E,
        (∀ t ∈ normalDom S σ ellPlus u₀, 0 ≤ t →
          0 ≤ S.ricA (normalGeo S σ ellPlus u₀) t) ∧
        IsSurfaceJacobi S σ ellPlus u₀ u J
  τ : ℝ
  τ_pos : 0 < τ
  plus : C2NullCongruenceFamily S trapped.carrier τ
  minus : C2NullCongruenceFamily S trapped.carrier τ

/-- Forgetting the Q4 families gives the local focal/Jacobi witness on the same carrier. -/
def C2TrappedFocalQ4Witness.toFocalSurfaceData
    (D : C2TrappedFocalQ4Witness (S := S)) : C2TrappedFocalSurfaceData (S := S) where
  trapped := D.trapped
  dim4 := D.dim4
  jacobiRicci := D.jacobiRicci

/-- Forgetting the Jacobi/Ricci provider gives the finite Q4 congruence witness on the same
carrier. -/
def C2TrappedFocalQ4Witness.toCongruenceData
    (D : C2TrappedFocalQ4Witness (S := S)) : C2TrappedSurfaceCongruenceData (S := S) where
  trapped := D.trapped
  τ := D.τ
  τ_pos := D.τ_pos
  plus := D.plus
  minus := D.minus

/-- The two projections retain exactly the same carrier and the same spacetime witness. -/
theorem C2TrappedFocalQ4Witness.carrier_compatibility
    (D : C2TrappedFocalQ4Witness (S := S)) :
    D.toFocalSurfaceData.trapped.carrier = D.trapped.carrier ∧
      D.toCongruenceData.trapped.carrier = D.trapped.carrier := by
  constructor <;> rfl

/-- Nonemptiness is preserved by both projections; no new carrier witness is fabricated. -/
theorem C2TrappedFocalQ4Witness.nonempty_compatibility
    (D : C2TrappedFocalQ4Witness (S := S)) :
    D.toFocalSurfaceData.trapped.carrier.Nonempty ∧
      D.toCongruenceData.trapped.carrier.Nonempty := by
  constructor <;> exact D.trapped.nonempty

/-- Every carrier point receives the SG34 typed focal-time/affine dichotomy from the same witness
that will later feed Q4 compactness. -/
theorem C2TrappedFocalQ4Witness.toDichotomy
    (D : C2TrappedFocalQ4Witness (S := S)) {x : X}
    (hx : x ∈ D.trapped.carrier) :
    ∃ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E),
      σ u₀ = x ∧
      IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
      IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
      IsOrthonormalTangent S σ u₀ u ∧
      nullExpansion S σ ellPlus u₀ u < 0 ∧
      nullExpansion S σ ellMinus u₀ u < 0 ∧
      C2TrappedFocalDichotomy S 2 σ ellPlus u₀ u J := by
  exact D.toFocalSurfaceData.toDichotomy hx

/-- The same witness supplies the concrete finite-segment Q4 compactness package. -/
def C2TrappedFocalQ4Witness.toQ4Data
    (D : C2TrappedFocalQ4Witness (S := S)) : C2Q4CompactnessData S :=
  D.toCongruenceData.toQ4Data

/-- The Q4 compact-support projection remains over the same trapped carrier. -/
theorem C2TrappedFocalQ4Witness.q4_carrier_compatibility
    (D : C2TrappedFocalQ4Witness (S := S)) :
    D.toQ4Data.surface.carrier = D.trapped.carrier := by
  rfl

/-- Compactness of both swept Q4 images follows from the supplied congruence continuity fields;
no focal or trapped field is silently used to construct a congruence. -/
theorem c2_trapped_focal_q4_witness_compactness
    (D : C2TrappedFocalQ4Witness (S := S)) :
    C2Q4Compactness (S := S) D.toQ4Data := by
  exact c2_trapped_surface_congruence_compactness (S := S) D.toCongruenceData

/-- A composite same-spacetime witness for the local focal/Q4 package and the whole-domain Q3/Q5
provider.  The equality field is deliberate: it prevents the two packages from silently using
different trapped surfaces or different carriers.  The Q3 meet provider remains an external input.
-/
structure C2TrappedFocalQ3Q5Witness where
  focal : C2TrappedFocalQ4Witness (S := S)
  allCausal : C2TrappedAllCausalData (S := S)
  same_trapped : allCausal.trapped = focal.trapped
  q3Meet : C2Q3AchronalMeetProvider (S := S) allCausal

/-- The composite witness has one carrier for its focal, congruence, and Q3/Q5 projections. -/
theorem C2TrappedFocalQ3Q5Witness.trapped_carrier_compatibility
    (W : C2TrappedFocalQ3Q5Witness (S := S)) :
    W.allCausal.trapped.carrier = W.focal.trapped.carrier := by
  exact congrArg (fun T : C2TrappedSurfaceData (S := S) => T.carrier) W.same_trapped

/-- The common carrier keeps the original nonempty witness in both projections. -/
theorem C2TrappedFocalQ3Q5Witness.nonempty_compatibility
    (W : C2TrappedFocalQ3Q5Witness (S := S)) :
    W.allCausal.trapped.carrier.Nonempty ∧ W.focal.trapped.carrier.Nonempty := by
  constructor
  · rw [W.trapped_carrier_compatibility]
    exact W.focal.trapped.nonempty
  · exact W.focal.trapped.nonempty

/-- The finite Q4 projection is the same carrier as the whole-domain Q3/Q5 package. -/
theorem C2TrappedFocalQ3Q5Witness.q4_carrier_compatibility
    (W : C2TrappedFocalQ3Q5Witness (S := S)) :
    W.focal.toQ4Data.surface.carrier = W.allCausal.trapped.carrier := by
  exact W.focal.q4_carrier_compatibility.trans W.trapped_carrier_compatibility.symm

/-- The composite witness exposes the existing same-surface Q5 data without constructing its
noncompactness or two-meet fields. -/
noncomputable def C2TrappedFocalQ3Q5Witness.toQ5Data
    (W : C2TrappedFocalQ3Q5Witness (S := S))
    (hQ3 : S.C2Q3GlobalCausality) : C2Q5Data (S := S) :=
  W.q3Meet.toQ5Data W.allCausal hQ3

theorem c2_trapped_focal_q3q5_witness_not_complete
    (W : C2TrappedFocalQ3Q5Witness (S := S))
    (hQ3 : S.C2Q3GlobalCausality) :
    ¬ S.C2IsCausallyComplete := by
  exact c2_q3_achronal_meet_provider_q5_not_complete W.allCausal W.q3Meet hQ3

/-- A point focal witness can be pushed one step further when an explicit SG40 correction
provider is supplied for every focal certificate.  The affine branch yields incompleteness; the
focal branch yields a corrected slice whose endpoints cannot both lie on the selected achronal
Cauchy surface.  The correction provider and the Q3 achronality/Cauchy data remain hypotheses.
-/
theorem C2TrappedFocalPointData.to_incomplete_or_cauchy_endpoint_obstruction
    (D : C2TrappedFocalPointData (S := S))
    (hfuture : ∀ (σ : (Fin 2 → ℝ) → X)
      (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
      (u : Fin 2 → Fin 2 → ℝ),
      σ u₀ = D.point →
      IsNullNormalSurfaceAt S σ ellPlus u₀ →
      IsNullNormalSurfaceAt S σ ellMinus u₀ →
      IsOrthonormalTangent S σ u₀ u →
      S.IsFutureVecC2 (σ u₀) (ellPlus u₀))
    (P : C2Q3AchronalCauchyProvider (S := S))
    (hQ3 : S.C2Q3GlobalCausality)
    (hcorrect : ∀ {σ : (Fin 2 → ℝ) → X}
      {ellPlus : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ}
      {u : Fin 2 → Fin 2 → ℝ} {J : Fin 2 → ℝ → E}
      (F : C2FocalTimeCertificate (S := S) 2 σ ellPlus u₀ u J),
      ∃ C : C2FocalSG40Provider F, C2FocalTimelikeResult F C) :
    (¬ S.C2IsCausallyComplete) ∨
      ∃ (σ : (Fin 2 → ℝ) → X)
        (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
        (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E)
        (F : C2FocalTimeCertificate (S := S) 2 σ ellPlus u₀ u J)
        (C : C2FocalSG40Provider F),
        σ u₀ = D.point ∧
        IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
        IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
        IsOrthonormalTangent S σ u₀ u ∧
        nullExpansion S σ ellPlus u₀ u < 0 ∧
        nullExpansion S σ ellMinus u₀ u < 0 ∧
        C2FocalTimelikeResult F C ∧
        (∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
          ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈ (P.toSurface hQ3).carrier ∧
            normalGeo S σ ellPlus u₀ C.b ∈ (P.toSurface hQ3).carrier)) := by
  rcases D.to_incomplete_or_focal hfuture with hbad | hfocus
  · exact Or.inl hbad
  · rcases hfocus with ⟨σ, ellPlus, ellMinus, u₀, u, J, hσx, hPlus, hMinus,
      hu, hθPlus, hθMinus, ⟨F⟩⟩
    obtain ⟨C, hR⟩ := hcorrect F
    have hEndpoint := c2_q3_focal_not_cauchy_pair P hQ3 F C hR
    exact Or.inr ⟨σ, ellPlus, ellMinus, u₀, u, J, F, C, hσx, hPlus, hMinus,
      hu, hθPlus, hθMinus, hR, hEndpoint⟩

/-- Explicit hypotheses for the weakened Penrose-style theorem.

LEGACY / UNINHABITED: `c2_legacy_weak_penrose_data_false` refutes this package without assuming
causal completeness.  It is not a nonempty weakened singularity theorem or a construction target.

The fields deliberately keep the global/provider contracts visible.  In particular, the Q4
congruence package and Q3/Q5 two-meet provider are supplied witnesses, and the theorem below does
not claim to construct them from negative expansion or local focal data.
-/
structure C2WeakPenroseData where
  focalQ3Q5 : C2TrappedFocalQ3Q5Witness (S := S)
  focalPoint : C2TrappedFocalPointData (S := S)
  same_carrier : focalPoint.trapped.carrier = focalQ3Q5.focal.trapped.carrier
  hfuture : ∀ (σ : (Fin 2 → ℝ) → X)
    (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
    (u : Fin 2 → Fin 2 → ℝ),
    σ u₀ = focalPoint.point →
    IsNullNormalSurfaceAt S σ ellPlus u₀ →
    IsNullNormalSurfaceAt S σ ellMinus u₀ →
    IsOrthonormalTangent S σ u₀ u →
    S.IsFutureVecC2 (σ u₀) (ellPlus u₀)
  hQ3 : S.C2Q3GlobalCausality
  correction : ∀ {σ : (Fin 2 → ℝ) → X}
    {ellPlus : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ}
    {u : Fin 2 → Fin 2 → ℝ} {J : Fin 2 → ℝ → E}
    (F : C2FocalTimeCertificate (S := S) 2 σ ellPlus u₀ u J),
    ∃ C : C2FocalSG40Provider F, C2FocalTimelikeResult F C
  continuation : S.C2Q3ContinuationPackage

/-- Outputs of the weakened theorem.  The result keeps the conditional affine/focal split, the
Q4 compactness consequence, and the explicit Q5 incompleteness consequence together. -/
structure C2WeakPenroseConclusion (D : C2WeakPenroseData (S := S)) where
  same_carrier : D.focalPoint.trapped.carrier = D.focalQ3Q5.focal.trapped.carrier
  continuation : S.C2Q3ContinuationPackage
  q4_compactness : C2Q4Compactness (S := S) D.focalQ3Q5.focal.toQ4Data
  affine_or_endpoint :
    (¬ S.C2IsCausallyComplete) ∨
      ∃ (σ : (Fin 2 → ℝ) → X)
        (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
        (u : Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ → E)
        (F : C2FocalTimeCertificate (S := S) 2 σ ellPlus u₀ u J)
        (C : C2FocalSG40Provider F),
        σ u₀ = D.focalPoint.point ∧
        IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
        IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
        IsOrthonormalTangent S σ u₀ u ∧
        nullExpansion S σ ellPlus u₀ u < 0 ∧
        nullExpansion S σ ellMinus u₀ u < 0 ∧
        C2FocalTimelikeResult F C ∧
        (∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
          ¬ (σ (u₀ + s • (∑ a, F.c a • u a)) ∈
              (D.focalQ3Q5.q3Meet.toProjectionData D.focalQ3Q5.allCausal D.hQ3).cauchySet ∧
            normalGeo S σ ellPlus u₀ C.b ∈
              (D.focalQ3Q5.q3Meet.toProjectionData D.focalQ3Q5.allCausal D.hQ3).cauchySet))
  q5_incomplete : ¬ S.C2IsCausallyComplete

/-- Weakened Penrose-style conditional theorem.

LEGACY: the input has no instances.  The theorem is retained as history and does not count as
either a classical HP theorem or a genuine weakening.  See `C2LegacyPenroseRegression`.

Relative to a full Penrose theorem, the SG40 correction, Q3 Cauchy/achronality, Q4 congruence and
Q5 two-meet/projection contracts are explicit hypotheses.  Every conclusion below actually
consumes those contracts; no field is treated as a physical construction. -/
theorem c2_weak_penrose_conditional
    (D : C2WeakPenroseData (S := S)) :
    C2WeakPenroseConclusion D := by
  have hA := D.focalQ3Q5.q3Meet.toAchronalCauchyProvider D.focalQ3Q5.allCausal
  have hsplit := D.focalPoint.to_incomplete_or_cauchy_endpoint_obstruction
    D.hfuture hA D.hQ3 D.correction
  have hcompact := c2_trapped_focal_q4_witness_compactness D.focalQ3Q5.focal
  have hq5 := c2_trapped_focal_q3q5_witness_not_complete D.focalQ3Q5 D.hQ3
  exact
    { same_carrier := D.same_carrier
      continuation := D.continuation
      q4_compactness := hcompact
      affine_or_endpoint := by
        rcases hsplit with hbad | hend
        · exact Or.inl hbad
        · exact Or.inr hend
      q5_incomplete := hq5 }

end LorentzSpacetimeC2

end SingularityLab.Geometry
