import SingularityLab.Geometry.C2FixedScaleNormalData

/-!
# Actual C¹ normal extensions and maximal rays for the constructed fixed scale

Pointwise future-null classification constructs constant rescalings of genuine local C¹
normal fields, with their values equal to the actual globally scaled initial vectors. Thus
the continuous global scale is never incorrectly differentiated. Those very initial vectors
generate maximal future null geodesics, with affine parameter fixed at zero initially.
Uniform expansion regularity/focal bounds and post-focal timelike exits remain separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Every actual future null normal value at a selected trapped point has a C¹ local normal
extension with negative expansion. Only a constant rescaling of a proved normal field is used;
the value may have been selected by an arbitrary continuous global normalization. -/
theorem C2SelectedFutureTrappedPoint.exists_negative_normal_extension
    (P : C2SelectedFutureTrappedPoint S) (hdim : Module.finrank ℝ E = 4) {n : E}
    (hnormal : ∀ w : Fin 2 → ℝ,
      gBase S P.σ P.u₀ n (surfTan P.σ P.u₀ w) = 0)
    (hnull : gBase S P.σ P.u₀ n n = 0)
    (hfuture : S.IsFutureVecC2 (P.σ P.u₀) n) :
    ∃ ell : (Fin 2 → ℝ) → E, IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
      ell P.u₀ = n ∧ S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) ∧
      nullExpansion S P.σ ell P.u₀ P.frame < 0 := by
  rcases P.toC2SelectedFutureNullPair.covers_future_null_normals hdim hnormal hnull hfuture with
    ⟨a, ha, hn⟩ | ⟨a, ha, hn⟩
  · let ell : (Fin 2 → ℝ) → E := fun u => a • P.ellPlus u
    have hell : IsNullNormalSurfaceAt S P.σ ell P.u₀ :=
      P.plus_normal.const_smul ha.ne'
    have hvalue : ell P.u₀ = n := hn.symm
    have hf : S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) := hvalue ▸ hfuture
    exact ⟨ell, hell, hvalue, hf, P.all_future_normal_expansion_neg hdim hell hf⟩
  · let ell : (Fin 2 → ℝ) → E := fun u => a • P.ellMinus u
    have hell : IsNullNormalSurfaceAt S P.σ ell P.u₀ :=
      P.minus_normal.const_smul ha.ne'
    have hvalue : ell P.u₀ = n := hn.symm
    have hf : S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) := hvalue ▸ hfuture
    exact ⟨ell, hell, hvalue, hf, P.all_future_normal_expansion_neg hdim hell hf⟩

/-- Every actual initial vector in the constructed global scale is the initial value of a
genuine local C¹ contracting null-normal field on this very embedded surface. -/
theorem C2EmbeddedFutureTrappedSurface.fixedScale_normal_extension
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) :
    ∃ P : C2SelectedFutureTrappedPoint S, P.σ P.u₀ = q.1.proj ∧
      Nonempty (C2EmbeddedCarrierChart D.carrier P.σ P.u₀) ∧
      ∃ ell : (Fin 2 → ℝ) → E, IsNullNormalSurfaceAt S P.σ ell P.u₀ ∧
        ell P.u₀ = ((D.fixedScaleNormalMap q).2 : E) ∧
        S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀) ∧
        nullExpansion S P.σ ell P.u₀ P.frame < 0 := by
  obtain ⟨P, hp, ⟨C⟩⟩ := D.local_trapped q.1.proj q.2.1
  have hunit : (q.1.2 : C2DirectionSphere E).val ∈ P.toC2SelectedFutureNullPair.unitFutureNormalFiber := by
    apply (P.toC2SelectedFutureNullPair.normalDirection_mk_mem_iff C q.1.2.2).mp
    change (⟨P.σ P.u₀, (q.1.2 : C2DirectionSphere E)⟩ :
      C2DirectionSphereTotalSpace (E := E) (X := X)) ∈ S.c2NormalDirectionSet D.carrier
    rw [hp]
    exact q.2
  let a : ℝ := (D.globalDirectionScale.mass (chartAt E q.1.proj)
    ⟨q.1.proj, q.2.1⟩ (q.1.2 : C2DirectionSphere E).val)⁻¹
  have ha : 0 < a := inv_pos.mpr (D.globalDirectionScale.mass_pos
    (x := ⟨q.1.proj, q.2.1⟩) (chart_mem_atlas E _) (mem_chart_source E _)
    (ne_zero_of_norm_ne_zero (by rw [q.1.2.2]; exact one_ne_zero)))
  have hvalue : ((D.fixedScaleNormalMap q).2 : E) = a • (q.1.2 : C2DirectionSphere E).val := rfl
  have hn : ∀ w : Fin 2 → ℝ, gBase S P.σ P.u₀ ((D.fixedScaleNormalMap q).2 : E)
      (surfTan P.σ P.u₀ w) = 0 := by
    intro w
    rw [hvalue, map_smul, _root_.smul_apply, smul_eq_mul, hunit.2.2.1 w, mul_zero]
  have hnull : gBase S P.σ P.u₀ ((D.fixedScaleNormalMap q).2 : E) ((D.fixedScaleNormalMap q).2 : E) = 0 := by
    simp only [hvalue, map_smul, _root_.smul_apply, smul_eq_mul, hunit.2.1, mul_zero]
  have hf : S.IsFutureVecC2 (P.σ P.u₀) ((D.fixedScaleNormalMap q).2 : E) := by
    change (S.met (P.σ P.u₀)).g (chartAt E (P.σ P.u₀) (P.σ P.u₀))
      (S.timeVecC2 (P.σ P.u₀)) ((D.fixedScaleNormalMap q).2 : E) < 0
    rw [hvalue, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ha hunit.2.2.2
  obtain ⟨ell, hell, hval, hfell, hneg⟩ := P.exists_negative_normal_extension hdim hn hnull hf
  exact ⟨P, hp, ⟨C⟩, ell, hell, hval, hfell, hneg⟩

/-- The actual maximal affine normal geodesic with initial parameter 0 and the single
constructed global initial scale. It is never renormalized along the geodesic. -/
noncomputable def C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) : ℝ → X :=
  S.maxGeo q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0

noncomputable def C2EmbeddedFutureTrappedSurface.fixedScaleNormalDom
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) : Set ℝ :=
  S.maxDom q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0

/-- The constructed normal initial vectors really generate maximal future null geodesics in
the same spacetime, with the fixed affine scale on their entire actual maximal domains. -/
theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_maximal_future_null
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) :
    S.IsMaximalSpacetimeGeodesic (D.fixedScaleNormalGeo q) (D.fixedScaleNormalDom q) ∧
      ∀ t ∈ D.fixedScaleNormalDom q,
        S.C2ConeAt (D.fixedScaleNormalGeo q t) (vel (E := E) (D.fixedScaleNormalGeo q) t) ∧
          S.gA (D.fixedScaleNormalGeo q) (vel (D.fixedScaleNormalGeo q))
            (vel (D.fixedScaleNormalGeo q)) t = 0 := by
  obtain ⟨P, hp, _, ell, hell, hvalue, hfuture, _⟩ := D.fixedScale_normal_extension hdim q
  have hgeo : normalGeo S P.σ ell P.u₀ = D.fixedScaleNormalGeo q := by
    simp only [normalGeo, fixedScaleNormalGeo, hp, hvalue]
  have hdom : normalDom S P.σ ell P.u₀ = D.fixedScaleNormalDom q := by
    simp only [normalDom, fixedScaleNormalDom, hp, hvalue]
  obtain ⟨h0, hp0, hv0, hmax⟩ := normalGeo_spec S (σ := P.σ) (ℓ := ell) (u₀ := P.u₀)
  have hprop := hmax.1.future_causal_of_initial h0
    (by rw [hv0]; exact hell.2.2.2.2.2)
    (normalGeo_null S hell h0).le (by rw [hp0, hv0]; exact hfuture)
  have hfull : S.IsMaximalSpacetimeGeodesic (normalGeo S P.σ ell P.u₀)
      (normalDom S P.σ ell P.u₀) ∧
      ∀ t ∈ normalDom S P.σ ell P.u₀,
        S.C2ConeAt (normalGeo S P.σ ell P.u₀ t) (vel (E := E) (normalGeo S P.σ ell P.u₀) t) ∧
          S.gA (normalGeo S P.σ ell P.u₀) (vel (normalGeo S P.σ ell P.u₀))
            (vel (normalGeo S P.σ ell P.u₀)) t = 0 :=
    ⟨hmax, fun t ht => ⟨hprop t ht, normalGeo_null S hell ht⟩⟩
  simpa only [hgeo, hdom] using hfull

end LorentzSpacetimeC2
end SingularityLab.Geometry
