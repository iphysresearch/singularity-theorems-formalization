import SingularityLab.Geometry.C2Q3Spec
import SingularityLab.Geometry.SG32Spec

/-!
# Q4 C1 registration: compact actual C² null congruence data

This file records only the data needed for the compactness step.  The carrier is a compact,
closed support with local actual `C²` spacelike/null-normal charts, and each of the two families is
made of actual maximal `C²` geodesics with a common finite segment.  The compact image conclusion
is proved below; no global trapped-surface theorem or HP conclusion is asserted here.

The local chart witnesses do not yet provide a compatible embedded surface atlas, and the two
families are not asserted to be the complete normal bundle.  Those are explicit Q4 gaps.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- A compact support carrying local actual C² spacelike/null-normal surface witnesses.

This is deliberately weaker than a compatible embedded surface atlas; the missing compatibility is
tracked in `notes/C2_Q4_C1.md` rather than hidden in a placeholder predicate.
-/
structure C2CompactSurfaceSupport where
  carrier : Set X
  nonempty : carrier.Nonempty
  closed : IsClosed carrier
  compact : IsCompact carrier
  local_surface : ∀ x ∈ carrier, ∃ (σ : (Fin 2 → ℝ) → X)
    (ℓ : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ),
    σ u₀ = x ∧ SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀

/-- One actual future null maximal-geodesic family over a compact support. -/
structure C2NullCongruenceFamily (A : Set X) (τ : ℝ) where
  ray : X → ℝ → X
  dom : X → Set ℝ
  maxGeo : ∀ u ∈ A, S.IsMaximalSpacetimeGeodesic (ray u) (dom u)
  complete : ∀ u ∈ A, dom u = univ
  segment : ∀ u ∈ A, Icc 0 τ ⊆ dom u
  anchored : ∀ u ∈ A, ray u 0 = u
  future_null : ∀ u ∈ A, ∀ t ∈ Icc 0 τ,
    S.C2ConeAt (ray u t) (vel (E := E) (ray u) t) ∧
      S.gA (ray u) (vel (ray u)) (vel (ray u)) t = 0
  normal_anchor : ∀ u ∈ A, ∃ (σ : (Fin 2 → ℝ) → X)
    (ℓ : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ),
    σ u₀ = u ∧ SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀ ∧
      vel (E := E) (ray u) 0 = ℓ u₀
  continuousOn : ContinuousOn (fun q : X × ℝ => ray q.1 q.2) (A ×ˢ Icc 0 τ)

/-- The image swept by a family on the common compact affine segment. -/
def C2CongruenceImage {A : Set X} {τ : ℝ} (F : C2NullCongruenceFamily S A τ) : Set X :=
  (fun q : X × ℝ => F.ray q.1 q.2) '' (A ×ˢ Icc 0 τ)

/-- Q4's two-family compactness package, before the embedded-atlas and focal-time bridges. -/
structure C2Q4CompactnessData where
  surface : C2CompactSurfaceSupport S
  τ : ℝ
  τ_pos : 0 < τ
  plus : C2NullCongruenceFamily S surface.carrier τ
  minus : C2NullCongruenceFamily S surface.carrier τ

def C2Q4Compactness (D : C2Q4CompactnessData S) : Prop :=
  IsCompact (C2CongruenceImage (S := S) D.plus) ∧
    IsCompact (C2CongruenceImage (S := S) D.minus)

/-- Compactness follows from compact support, a compact finite interval, and joint continuity. -/
theorem c2_congruenceImage_compact {A : Set X} {τ : ℝ}
    (F : C2NullCongruenceFamily S A τ) (hA : IsCompact A) :
    IsCompact (C2CongruenceImage (S := S) F) := by
  unfold C2CongruenceImage
  exact (hA.prod isCompact_Icc).image_of_continuousOn F.continuousOn

/-- The two compact swept images are obtained from the actual Q4 data. -/
theorem c2Q4Compactness_of_data (D : C2Q4CompactnessData S) :
    C2Q4Compactness (S := S) D := by
  refine ⟨?_, ?_⟩
  · exact c2_congruenceImage_compact (S := S) D.plus D.surface.compact
  · exact c2_congruenceImage_compact (S := S) D.minus D.surface.compact

end LorentzSpacetimeC2

end SingularityLab.Geometry
