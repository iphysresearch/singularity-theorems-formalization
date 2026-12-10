import SingularityLab.Geometry.C2Q4Spec
import SingularityLab.Geometry.C2HPDefs
import SingularityLab.Geometry.C2TrappedSurface

/-!
# Q4 congruence families under causal completeness

This module separates the completeness assumption from the finite-segment Q4 family contract.
`C2NullCongruenceFamilyAllCausal` stores maximal geodesics whose cone/null properties hold on
their whole declared domains.  Under `C2IsCausallyComplete`, those domains become `univ`, and the
data are converted to the existing finite-segment `C2NullCongruenceFamily`.  No congruence is
constructed from trappedness or negative expansions.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A maximal null/future geodesic family with cone data on its whole declared domain. -/
structure C2NullCongruenceFamilyAllCausal (A : Set X) where
  ray : X → ℝ → X
  dom : X → Set ℝ
  maxGeo : ∀ u ∈ A, S.IsMaximalSpacetimeGeodesic (ray u) (dom u)
  anchored : ∀ u ∈ A, ray u 0 = u
  future_null_all : ∀ u ∈ A, ∀ t ∈ dom u,
    S.C2ConeAt (ray u t) (vel (E := E) (ray u) t) ∧
      S.gA (ray u) (vel (ray u)) (vel (ray u)) t = 0
  normal_anchor : ∀ u ∈ A, ∃ (σ : (Fin 2 → ℝ) → X)
    (ℓ : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ),
    σ u₀ = u ∧ SG32Spec.IsNullNormalSurfaceAt S σ ℓ u₀ ∧
      vel (E := E) (ray u) 0 = ℓ u₀
  continuousOn : ∀ {τ : ℝ}, ContinuousOn (fun q : X × ℝ => ray q.1 q.2)
    (A ×ˢ Icc 0 τ)

noncomputable def C2NullCongruenceFamilyAllCausal.toFamily
    {A : Set X} (F : C2NullCongruenceFamilyAllCausal (S := S) A)
    (τ : ℝ) (hcomp : S.C2IsCausallyComplete) :
    C2NullCongruenceFamily S A τ where
  ray := F.ray
  dom := F.dom
  maxGeo := F.maxGeo
  complete := by
    intro u hu
    exact hcomp (F.ray u) (F.dom u) (F.maxGeo u hu) (fun t ht =>
      (F.future_null_all u hu t ht).1)
  segment := by
    intro u hu
    rw [hcomp (F.ray u) (F.dom u) (F.maxGeo u hu) (fun t ht =>
      (F.future_null_all u hu t ht).1)]
    exact fun _ _ => mem_univ _
  anchored := F.anchored
  future_null := by
    intro u hu t ht
    have hdom := hcomp (F.ray u) (F.dom u) (F.maxGeo u hu) (fun s hs =>
      (F.future_null_all u hu s hs).1)
    have htD : t ∈ F.dom u := by rw [hdom]; exact mem_univ _
    exact F.future_null_all u hu t htD
  normal_anchor := F.normal_anchor
  continuousOn := F.continuousOn

/-- A Q4 compactness package with whole-domain causal congruence data. -/
structure C2Q4AllCausalData where
  surface : C2CompactSurfaceSupport S
  τ : ℝ
  τ_pos : 0 < τ
  plus : C2NullCongruenceFamilyAllCausal (S := S) surface.carrier
  minus : C2NullCongruenceFamilyAllCausal (S := S) surface.carrier

noncomputable def C2Q4AllCausalData.toQ4Data
    (D : C2Q4AllCausalData (S := S)) (hcomp : S.C2IsCausallyComplete) :
    C2Q4CompactnessData S where
  surface := D.surface
  τ := D.τ
  τ_pos := D.τ_pos
  plus := D.plus.toFamily D.τ hcomp
  minus := D.minus.toFamily D.τ hcomp

theorem c2Q4Compactness_of_allCausal_data
    (D : C2Q4AllCausalData (S := S)) (hcomp : S.C2IsCausallyComplete) :
    C2Q4Compactness (S := S) (D.toQ4Data hcomp) := by
  exact c2Q4Compactness_of_data (S := S) (D.toQ4Data hcomp)

/-- A same-spacetime trapped surface together with supplied whole-domain congruences. -/
structure C2TrappedAllCausalData where
  trapped : C2TrappedSurfaceData S
  τ : ℝ
  τ_pos : 0 < τ
  plus : C2NullCongruenceFamilyAllCausal (S := S) trapped.carrier
  minus : C2NullCongruenceFamilyAllCausal (S := S) trapped.carrier

def C2TrappedAllCausalData.toAllCausalData
    (D : C2TrappedAllCausalData (S := S)) : C2Q4AllCausalData (S := S) where
  surface := D.trapped.toCompactSupport
  τ := D.τ
  τ_pos := D.τ_pos
  plus := D.plus
  minus := D.minus

theorem c2Q4Compactness_of_trapped_allCausal_data
    (D : C2TrappedAllCausalData (S := S)) (hcomp : S.C2IsCausallyComplete) :
    C2Q4Compactness (S := S) (D.toAllCausalData.toQ4Data hcomp) := by
  exact c2Q4Compactness_of_allCausal_data D.toAllCausalData hcomp

theorem c2_trapped_allCausal_focal_input
    (D : C2TrappedAllCausalData (S := S)) :
    ∀ x ∈ D.trapped.carrier,
      ∃ (σ : (Fin 2 → ℝ) → X)
        (ellPlus ellMinus : (Fin 2 → ℝ) → E) (u₀ : Fin 2 → ℝ)
        (u : Fin 2 → Fin 2 → ℝ),
        σ u₀ = x ∧
        SG32Spec.IsNullNormalSurfaceAt S σ ellPlus u₀ ∧
        SG32Spec.IsNullNormalSurfaceAt S σ ellMinus u₀ ∧
        SG32Spec.IsOrthonormalTangent S σ u₀ u ∧
        SG32Spec.nullExpansion S σ ellPlus u₀ u < 0 ∧
        SG32Spec.nullExpansion S σ ellMinus u₀ u < 0 ∧
        SG34Spec.SurfaceFocalScreen S ∧
        SG34Spec.SurfaceFocalIndex S ∧
        SG34Spec.TrappedFocalIndexPackage S := by
  exact c2_trapped_surface_focal_input (S := S) D.trapped

end LorentzSpacetimeC2

end SingularityLab.Geometry
