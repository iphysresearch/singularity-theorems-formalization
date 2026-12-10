import SingularityLab.Geometry.C2RadialGSeg
import SingularityLab.Geometry.C2LengthInside

/-!
Actual reversal of geodesic segment data and original
causal length competitors. The same physical metric and actual reflected domain
are used; no smooth-spacetime cast or reverse-geometry provider is introduced.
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

/-- A revC2 geodesic segment becomes an actual S segment by the genuine affine
reflection s↦1-s. Its actual proper time is preserved. -/
noncomputable def C2GSeg.of_rev {u v : X} {ℓ : ℝ}
    (σ : C2GSeg (revC2 S) u v ℓ) : C2GSeg S v u ℓ where
  γ := fun s => σ.γ (-1 * s + 1)
  J := (fun s => -1 * s + 1) ⁻¹' σ.J
  geo := (revC2_isSpacetimeGeodesic.mp σ.geo).comp_affine'
    (l := (-1 : ℝ)) (by norm_num) 1
  sub := fun s hs => σ.sub ⟨by linarith [hs.2], by linarith [hs.1]⟩
  start := by simpa using σ.stop
  stop := by simpa using σ.start
  len := by
    have heq : (fun s => σ.γ (-1 * s + 1)) =
        fun s => (fun t => σ.γ (t + 1)) (-s) := by
      funext s
      congr 1
      ring
    rw [heq]
    have h1 := S.properTimeC2_comp_neg (fun t => σ.γ (t + 1)) (-1) 0
    have h2 := S.properTimeC2_comp_affine σ.γ one_pos 1 0 1
    norm_num at h1 h2
    rw [h1, h2]
    simpa only [revC2_properTimeC2] using σ.len
  cone := fun s hs => by
    rw [vel_comp_affine_local, neg_one_smul]
    have hc := σ.cone (-1 * s + 1) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrev := revC2_cone_neg (S := revC2 S) hc
    simpa only [revC2_revC2] using hrev

/-- Reflection of an actual prescribed-length connector in the same set. -/
theorem C2CLIn.of_rev {C : Set X} {x y : X} {ℓ : ℝ}
    (h : (revC2 S).C2CLIn C x y ℓ) : S.C2CLIn C y x ℓ := by
  rcases h with ⟨heq, rfl⟩ | ⟨c, a, b, hc, hca, hcb, htrace, hlen⟩
  · exact Or.inl ⟨heq.symm, rfl⟩
  · refine Or.inr ⟨fun t => c (-t), -b, -a, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [revC2_revC2] using hc.reverse_c2
    · simpa only [neg_neg] using hcb
    · simpa only [neg_neg] using hca
    · intro t ht
      exact htrace (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [S.properTimeC2_comp_neg]
      simpa only [revC2_properTimeC2] using hlen

end LorentzSpacetimeC2
end SingularityLab.Geometry
