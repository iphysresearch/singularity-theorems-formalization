import SingularityLab.Geometry.C2EmbeddedExpansionCompatibility

/-! Hausdorff topology and a finite actual compact chart cover of normal directions. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual normalized tangent-direction bundle is Hausdorff. Points over different bases
are separated by projection; points over one base are separated in one actual local product. -/
instance c2DirectionSphereTotalSpace_t2Space :
    T2Space (C2DirectionSphereTotalSpace (E := E) (X := X)) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro q r hqr
  by_cases hp : q.proj = r.proj
  · let e : atlas E X := ⟨chartAt E q.proj, chart_mem_atlas E _⟩
    let T := (c2DirectionSphereLocalTriv e).toOpenPartialHomeomorph
    have hq : q ∈ T.source := mem_chart_source E _
    have hr : r ∈ T.source := by change r.proj ∈ (chartAt E q.proj).source; rw [← hp]; exact mem_chart_source E _
    have hne : T q ≠ T r := fun h => hqr (T.injOn hq hr h)
    exact (T.continuousAt hq).tendsto.disjoint (disjoint_nhds_nhds.mpr hne) (T.continuousAt hr)
  · exact ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt).tendsto.disjoint
      (disjoint_nhds_nhds.mpr hp)
      ((c2DirectionSphereCore (E := E) (X := X)).continuous_proj.continuousAt)

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- The finite compact normal-direction cover used in the compactness proof is exposed for
actual consumers, including descent of continuous expansion readings. -/
theorem C2EmbeddedFutureTrappedSurface.exists_finite_regular_normal_cover
    (D : C2EmbeddedFutureTrappedSurface S) :
    ∃ (F : Finset D.carrier) (Q : D.carrier → C2RegularCarrierPatch (E := E) D.carrier),
      ∀ q ∈ S.c2NormalDirectionSet D.carrier,
        ∃ i ∈ F, q ∈ Set.range ((Q i).normalMap S) := by
  classical
  have hlocal : ∀ x : D.carrier, ∃ Q : C2RegularCarrierPatch (E := E) D.carrier,
      Q.σ Q.u₀ = (x : X) ∧ ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
        Q.σ '' Metric.ball Q.u₀ Q.r = D.carrier ∩ O := by
    intro x
    obtain ⟨P, hp, ⟨C⟩⟩ := D.local_trapped x x.2
    obtain ⟨Q, hσ, hu, O, hO, hpO, himage⟩ :=
      P.toC2SelectedFutureNullPair.exists_regular_carrier_patch C
    refine ⟨Q, ?_, O, hO, hp ▸ hpO, himage⟩
    rw [hσ, hu]
    exact hp
  choose Q hQ O hO hxO himage using hlocal
  obtain ⟨F, hcover⟩ := D.compact.elim_nhds_subcover' (fun x hx => O ⟨x, hx⟩)
    (fun x hx => (hO ⟨x, hx⟩).mem_nhds (hxO ⟨x, hx⟩))
  refine ⟨F, Q, ?_⟩
  intro q hq
  have hc := hcover hq.1
  simp only [mem_iUnion] at hc
  obtain ⟨i, hi, hqi⟩ := hc
  obtain ⟨u, hu, hpoint⟩ : q.proj ∈ (Q i).σ '' Metric.ball (Q i).u₀ (Q i).r := by
    rw [himage i]
    exact ⟨hq.1, hqi⟩
  exact ⟨i, hi, (Q i).mem_range_normalMap hq (Metric.ball_subset_closedBall hu) hpoint⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
