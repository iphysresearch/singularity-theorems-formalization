import SingularityLab.Geometry.C2PWNullRadialImage
import SingularityLab.Geometry.C2PastGenerator

/-!
# Actual local null geodesic arcs along a C² boundary causal ray

The original boundary curve supplies all hypotheses. Comparison neighborhoods
and a nondegenerate parameter interval are chosen internally using within-
continuity. Each resulting closed trace is exactly an actual future null
geodesic arc in the same boundary. A single global affine parametrization or
maximal null-geodesic extension is not asserted here.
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

/-- Transparent actual conclusions for one local boundary arc. This contains
only original-curve, actual metric/geodesic and actual frontier predicates. -/
def C2BoundaryNullArc (S : LorentzSpacetimeC2 E X) (A : Set X)
    (c : ℝ → X) (u v : ℝ) : Prop :=
  ∃ (κ : ℝ) (γ : ℝ → X) (θ : ℝ → ℝ), 0 < κ ∧ u < v ∧
    ContinuousOn θ (Icc u v) ∧ StrictMonoOn θ (Icc u v) ∧ θ u = 0 ∧ θ v = 1 ∧
    (∀ s ∈ Icc u v, θ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ (θ s)) ∧
    c '' Icc u v = γ '' Icc (0 : ℝ) 1 ∧
    S.IsSpacetimeGeodesic γ (Ioo (-κ) (1 + κ)) ∧ S.CCPiece γ 0 1 ∧
    (∀ s ∈ Icc (0 : ℝ) 1, S.gA γ (vel γ) (vel γ) s = 0) ∧
    γ '' Icc (0 : ℝ) 1 ⊆ frontier (S.C2IFut A)

/-- Every noninitial point of an original finite boundary causal curve lies
on an internally chosen actual null geodesic arc. At an interior point the
chosen original interval extends on both sides; at the final point it ends there. -/
theorem c2_boundary_local_null_arc {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b)
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A))
    {t : ℝ} (ht : t ∈ Ioc a b) :
    ∃ u v : ℝ, a ≤ u ∧ u < t ∧ t ≤ v ∧ v ≤ b ∧ (t < b → t < v) ∧
      S.C2BoundaryNullArc A c u v := by
  let e := chartAt E (c t)
  have he : e ∈ atlas E X := chart_mem_atlas E (c t)
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ :=
    localComparisonAt_exists S e he (mem_chart_source E (c t))
  have hcmp0 := hcmp
  rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hpre : c ⁻¹' chartBallSet e (e (c t)) ri ∈ 𝓝[Icc a b] t :=
    (hc.continuousOn t (Ioc_subset_Icc_self ht)).preimage_mem_nhdsWithin (hUO.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  let u : ℝ := max a (t - δ / 2)
  let v : ℝ := min b (t + δ / 2)
  have hau : a ≤ u := le_max_left _ _
  have hut : u < t := max_lt ht.1 (by linarith)
  have htv : t ≤ v := le_min ht.2 (by linarith)
  have hvb : v ≤ b := min_le_left _ _
  have huv : u < v := hut.trans_le htv
  have htv' : t < b → t < v := fun h => lt_min h (by linarith)
  have hsub : Icc u v ⊆ Icc a b := fun s hs => ⟨hau.trans hs.1, hs.2.trans hvb⟩
  have hinner : ∀ s ∈ Icc u v, c s ∈ chartBallSet e (e (c t)) ri := by
    intro s hs
    apply hball
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hu : t - δ / 2 ≤ u := le_max_right _ _
    have hv : v ≤ t + δ / 2 := min_le_right _ _
    constructor <;> linarith [hs.1, hs.2]
  have huI : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hvI : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hcu := hc.restrict hau huv hvb
  have houter := fun s (hs : s ∈ Icc u v) => hUR (hinner s hs)
  have hnot := not_c2Chron_of_mem_frontier (hfront u (hsub huI)) (hfront v (hsub hvI))
  obtain ⟨θ, hθcont, hθstrict, hθu, hθv, hgraph, hgeo, hcc, hnull⟩ :=
    c2_pw_null_radial_param hcmp0 hcu houter (hinner u huI) (hinner v hvI) hnot
  have himage := c2_pw_null_radial_image hcmp0 hcu houter (hinner u huI) (hinner v hvI) hnot
  refine ⟨u, v, hau, hut, htv, hvb, htv', κ, S.radialC e Φ (c u) (c v), θ,
    hκ, huv, hθcont, hθstrict, hθu, hθv, hgraph, himage, hgeo, hcc, hnull, ?_⟩
  intro y hy
  rw [← himage] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hfront s (hsub hs)

/-- Every point, including the final point, of an actual past boundary ray
has a local actual null-geodesic boundary arc. Every strictly negative point
is in the interior of its chosen original interval. -/
theorem c2_past_boundary_local_null_arcs {A : Set X} {c : ℝ → X}
    (hray : S.C2PastCausalRay c)
    (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∀ t ≤ 0, ∃ u v : ℝ, u < t ∧ t ≤ v ∧ v ≤ 0 ∧ (t < 0 → t < v) ∧
      S.C2BoundaryNullArc A c u v := by
  intro t ht
  have hc := hray (t - 1) (by linarith)
  obtain ⟨u, v, hau, hut, htv, hv0, htv', harc⟩ := c2_boundary_local_null_arc hc
    (fun s hs => hfront s hs.2) (t := t) ⟨by linarith, ht⟩
  exact ⟨u, v, hut, htv, hv0, htv', harc⟩

/-- The previously constructed actual past boundary causal ray is locally
an actual future null geodesic everywhere. The same ray has no topological
past endpoint. A single global affine geodesic is still a separate conclusion. -/
theorem exists_c2PastBoundaryNullArcs {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ c : ℝ → X, c 0 = z ∧ S.C2PastCausalRay c ∧ C2NoPastEnd c ∧
      (∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) ∧
      ∀ t ≤ 0, ∃ u v : ℝ, u < t ∧ t ≤ v ∧ v ≤ 0 ∧ (t < 0 → t < v) ∧
        S.C2BoundaryNullArc A c u v := by
  obtain ⟨c, hc0, hray, hno, hfront, hcaus⟩ := exists_c2PastGenerator hA hz hzJ
  exact ⟨c, hc0, hray, hno, hfront, c2_past_boundary_local_null_arcs hray hfront⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
