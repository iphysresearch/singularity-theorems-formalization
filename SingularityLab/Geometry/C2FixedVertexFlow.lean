import SingularityLab.Geometry.C2TangentMaxGeoContinuity

/-!
Actual joint initial-velocity/time continuity at a fixed physical vertex.
The genuine local representation of the actual maximal geodesic proves it
at legal domain points. No global flow or completeness provider is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem famC_fixedVertex (p : X) (k : E) :
    S.famC (chartAt E p) 0 (chartAt E p p, k) = S.maxGeo p k 0 := by
  change S.maxGeo ((chartAt E p).symm (chartAt E p p))
    (trD (chartAt E p) (chartAt E ((chartAt E p).symm (chartAt E p p)))
      ((chartAt E p).symm (chartAt E p p)) k) 0 = _
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  simp only [trD_self (mem_chart_source E p), ContinuousLinearMap.id_apply]

theorem continuousAt_pointMaxGeo {p : X} {k : E} {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) :
    ContinuousAt (fun q : ℝ × E => S.maxGeo p q.2 0 q.1) (t, k) := by
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
  have hsrc : S.maxGeo p k 0 0 ∈ e.source := by rw [hp]; exact mem_chart_source E p
  have hder : deriv (fun s => e (S.maxGeo p k 0 s)) 0 = k := by
    simpa only [vel, hp, e] using hv
  have hrep : S.LocRep e 0 t (e (S.maxGeo p k 0 0),
      deriv (fun s => e (S.maxGeo p k 0 s)) 0) :=
    (S.locRep_along he hm.1 h0 hsrc).2 t ht
  rw [hp, hder] at hrep
  have hin : ContinuousAt (fun q : ℝ × E => (q.1, (e p, q.2))) (t, k) :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  have hc : ContinuousAt (fun q : ℝ × E => S.famC e 0 (e p, q.2) q.1) (t, k) :=
    hrep.continuousAt.comp_of_eq hin rfl
  have heq : (fun q : ℝ × E => S.famC e 0 (e p, q.2) q.1) =
      (fun q : ℝ × E => S.maxGeo p q.2 0 q.1) := by
    funext q
    exact congrFun (famC_fixedVertex (S := S) p q.2) q.1
  rwa [heq] at hc

theorem isCompact_pointMaxGeo_image {p : X} {K : Set E} (hK : IsCompact K)
    {a b : ℝ} (hdom : ∀ k ∈ K, Icc a b ⊆ S.maxDom p k 0) :
    IsCompact ((fun q : ℝ × E => S.maxGeo p q.2 0 q.1) '' (Icc a b ×ˢ K)) := by
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  intro q hq
  exact (continuousAt_pointMaxGeo (hdom q.2 hq.2 hq.1)).continuousWithinAt

end LorentzSpacetimeC2
end SingularityLab.Geometry
