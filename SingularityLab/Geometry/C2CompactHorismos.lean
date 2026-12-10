import SingularityLab.Geometry.C2NormalRayCoverage
import SingularityLab.Geometry.C2TangentMaxGeoContinuity
import SingularityLab.Geometry.C2FixedScaleHorismosExit

/-!
Compactness of the actual EFut of the SAME actual embedded
future trapped surface under the EXPLICIT causal-completeness reductio. Coverage, actual
future-causal reachability, a common focusing bound and compact actual development are all
consumed as checked/constructed geometric theorems, not supplied as providers.
The carrier is NOT assumed or proved achronal. This does NOT assert C2IsFutureTrapped or HPcore.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Every nonnegative ACTUALLY LEGAL point of an actual fixed-scale future null normal ray
is in the causal future of the SAME carrier. The parameter-zero case uses the true reflexive
causal alternative; positive times use an actual original-class C¹ causal piece. -/
theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalGeo_mem_jfut
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (q : S.c2NormalDirectionSet D.carrier) {t : ℝ} (ht0 : 0 ≤ t)
    (htD : t ∈ D.fixedScaleNormalDom q) :
    D.fixedScaleNormalGeo q t ∈ S.C2JFut D.carrier := by
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0
  rcases ht0.eq_or_lt with rfl | htpos
  · change S.maxGeo q.1.proj ((D.fixedScaleNormalMap q).2 : E) 0 0 ∈ S.C2JFut D.carrier
    rw [hp]
    exact S.subset_c2JFut D.carrier q.2.1
  · have hcone0 := (hmax.2 0 h0).1
    have hsub : Icc 0 t ⊆ D.fixedScaleNormalDom q := hmax.1.1.2.1.Icc_subset h0 htD
    have hcc := hmax.1.1.ccPiece_of_initial h0 hcone0.1 hcone0.2.1 hcone0.2.2 htpos hsub
    refine ⟨q.1.proj, q.2.1, Or.inr ⟨D.fixedScaleNormalGeo q, 0, t,
      PWC2.piece _ hcc (fun _ _ => rfl), hp, rfl, fun _ _ => mem_univ _⟩⟩

/-- Under actual causal completeness, the actual horismos of the given compact embedded
future trapped carrier is compact. The compact envelope is carrier ∪ normalDev[0,2/ε].
No closedness of JFut, global hyperbolicity or achronality of the carrier is assumed. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_c2EFut_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete) :
    IsCompact (S.C2EFut D.carrier) := by
  classical
  obtain ⟨ε, hε, hbound⟩ := D.uniform_fixedScale_horismos_parameter_bound hdim hRic
  let B : ℝ := 2 / ε
  let K₀ : Set X :=
    (fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) '' (Icc 0 B ×ˢ Set.range D.fixedScaleNormalMap)
  have hK₀ : IsCompact K₀ :=
    D.isCompact_fixedScaleNormalDevelopment_of_complete hdim hcomplete 0 B
  let K : Set X := D.carrier ∪ K₀
  have hK : IsCompact K := D.compact.union hK₀
  have hKJ : K ⊆ S.C2JFut D.carrier := by
    intro y hyK
    rcases hyK with hyA | hy₀
    · exact S.subset_c2JFut D.carrier hyA
    · obtain ⟨⟨t, z⟩, hmem, heq⟩ := hy₀
      obtain ⟨q, rfl⟩ := hmem.2
      have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
      have hD : D.fixedScaleNormalDom q = univ :=
        hcomplete _ _ hmax.1 (fun r hr => (hmax.2 r hr).1)
      rw [← heq]
      change D.fixedScaleNormalGeo q t ∈ S.C2JFut D.carrier
      exact D.fixedScaleNormalGeo_mem_jfut hdim q hmem.1.1
        (by rw [hD]; exact mem_univ _)
  have hEK : S.C2EFut D.carrier ⊆ K := by
    intro y hy
    by_cases hyA : y ∈ D.carrier
    · exact Or.inl hyA
    · obtain ⟨q, t, ht0, htD, hgeo⟩ := D.exists_fixedScaleNormalGeo_to_efut hy hyA
      have hEt : D.fixedScaleNormalGeo q t ∈ S.C2EFut D.carrier := by rw [hgeo]; exact hy
      have htB : t ≤ B := hbound q t htD hEt
      refine Or.inr ⟨(t, D.fixedScaleNormalMap q),
        ⟨⟨ht0.le, htB⟩, ⟨q, rfl⟩⟩, ?_⟩
      change D.fixedScaleNormalGeo q t = y
      exact hgeo
  have heq : S.C2EFut D.carrier = K \ S.C2IFut D.carrier := by
    ext y
    constructor
    · intro hy
      exact ⟨hEK hy, hy.2⟩
    · rintro ⟨hyK, hyI⟩
      exact ⟨hKJ hyK, hyI⟩
  rw [heq]
  exact hK.diff (S.isOpen_c2IFut D.carrier)

end LorentzSpacetimeC2
end SingularityLab.Geometry
