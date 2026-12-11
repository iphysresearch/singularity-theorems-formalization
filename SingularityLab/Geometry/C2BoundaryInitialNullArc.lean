import SingularityLab.Geometry.C2BoundaryLocalNull

/-!
Initial one-sided null arc of the ORIGINAL finite PW causal
witness. This closes the endpoint omission of `c2_boundary_local_null_arc`, without assuming
an extension of the finite witness to a past causal ray.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_boundary_initial_null_arc {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b)
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A)) :
    ∃ v : ℝ, a < v ∧ v ≤ b ∧ S.C2BoundaryNullArc A c a v := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let e := chartAt E (c a)
  have he : e ∈ atlas E X := chart_mem_atlas E (c a)
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ :=
    localComparisonAt_exists S e he (mem_chart_source E (c a))
  have hcmp0 := hcmp
  rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hpre : c ⁻¹' chartBallSet e (e (c a)) ri ∈ 𝓝[Icc a b] a :=
    (hc.continuousOn a haI).preimage_mem_nhdsWithin (hUO.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  let v : ℝ := min b (a + δ / 2)
  have hav : a < v := lt_min hab (by linarith)
  have hvb : v ≤ b := min_le_left _ _
  have hsub : Icc a v ⊆ Icc a b := fun s hs => ⟨hs.1, hs.2.trans hvb⟩
  have hinner : ∀ s ∈ Icc a v, c s ∈ chartBallSet e (e (c a)) ri := by
    intro s hs
    apply hball
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hv : v ≤ a + δ / 2 := min_le_right _ _
    constructor <;> linarith [hs.1, hs.2]
  have haa : a ∈ Icc a v := ⟨le_rfl, hav.le⟩
  have hva : v ∈ Icc a v := ⟨hav.le, le_rfl⟩
  have hcu := hc.restrict le_rfl hav hvb
  have houter := fun s (hs : s ∈ Icc a v) => hUR (hinner s hs)
  have hnot := not_c2Chron_of_mem_frontier (hfront a (hsub haa)) (hfront v (hsub hva))
  obtain ⟨θ, hθcont, hθstrict, hθa, hθv, hgraph, hgeo, hcc, hnull⟩ :=
    c2_pw_null_radial_param hcmp0 hcu houter (hinner a haa) (hinner v hva) hnot
  have himage := c2_pw_null_radial_image hcmp0 hcu houter
    (hinner a haa) (hinner v hva) hnot
  refine ⟨v, hav, hvb, κ, S.radialC e Φ (c a) (c v), θ,
    hκ, hav, hθcont, hθstrict, hθa, hθv, hgraph, himage, hgeo, hcc, hnull, ?_⟩
  intro y hy
  rw [← himage] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hfront s (hsub hs)

end LorentzSpacetimeC2
end SingularityLab.Geometry
