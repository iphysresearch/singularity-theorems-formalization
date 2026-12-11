import SingularityLab.Geometry.C2UniformChartBall

/-!
Inside ANY given open G around the actual comparison
center, construct a smaller real comparison endpoint neighborhood whose ACTUAL
radial segments stay in G. No causally-convex/GH/global-flow provider is assumed.
The original LocalComparisonAt structure and all old APIs stay unchanged.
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

/-- Actual small endpoint neighborhood with whole radial image control in G. -/
theorem C2LocalChart.exists_radial_neighborhood_in {p : X} (L : S.C2LocalChart p)
    {G : Set X} (hG : IsOpen G) (hpG : p ∈ G) :
    ∃ r : ℝ, 0 < r ∧ r ≤ L.ri ∧
      ∀ x ∈ chartBallSet L.e (L.e p) r, ∀ y ∈ chartBallSet L.e (L.e p) r,
        ∀ s ∈ Icc (0 : ℝ) 1, S.radialC L.e L.Φ x y s ∈ G := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hGauss,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hp : p ∈ L.e.source := hpU.1
  have hpre : L.e.symm ⁻¹' G ∈ 𝓝 (L.e p) :=
    (L.e.continuousAt_symm (L.e.map_source hp)).preimage_mem_nhds
      (by rw [L.e.left_inv hp]; exact hG.mem_nhds hpG)
  obtain ⟨δ, hδ, hδG⟩ := Metric.mem_nhds_iff.mp hpre
  let ro' : ℝ := min L.ro δ
  have hro' : 0 < ro' := lt_min (hri.trans_le hriro) hδ
  have hLog' : ExpLogProps S L.e (L.e p) L.ρ ro' L.Φ :=
    expLogProps_mono hLog hro' (min_le_left _ _)
  obtain ⟨r₀, hr₀, hr₀ro, hin⟩ := exists_inner hD hZ hLog'
  let r : ℝ := min r₀ L.ri
  have hr : 0 < r := lt_min hr₀ hri
  have hrri : r ≤ L.ri := min_le_right _ _
  have hrro : r ≤ L.ro := (min_le_left r₀ L.ri).trans
    (hr₀ro.trans (min_le_left L.ro δ))
  refine ⟨r, hr, hrri, fun x hx y hy s hs => ?_⟩
  have hxro : x ∈ chartBallSet L.e (L.e p) L.ro :=
    ⟨hx.1, Metric.ball_subset_ball hrro hx.2⟩
  have hyro : y ∈ chartBallSet L.e (L.e p) L.ro :=
    ⟨hy.1, Metric.ball_subset_ball hrro hy.2⟩
  have hx₀ : L.e x ∈ Metric.ball (L.e p) r₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hx.2
  have hy₀ : L.e y ∈ Metric.ball (L.e p) r₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hy.2
  obtain ⟨hsrc, hcont, hc1, hread, hdom⟩ :=
    radial_basic hD hκ hLog hR hxro hyro hs
  have hreadG : L.e (S.radialC L.e L.Φ x y s) ∈ Metric.ball (L.e p) δ := by
    rw [hread]
    exact Metric.ball_subset_ball (min_le_right L.ro δ) (hin _ hx₀ _ hy₀ s hs)
  have hG' : L.e.symm (L.e (S.radialC L.e L.Φ x y s)) ∈ G := hδG hreadG
  rwa [L.e.left_inv hsrc] at hG'

/-- A true timelike log relation between these close endpoints gives an actual
PW timelike connector contained in G, with its displayed exact endpoints. -/
theorem C2LocalChart.chronIn_of_logRelT_radial_in {p : X} (L : S.C2LocalChart p)
    {r : ℝ} (hrri : r ≤ L.ri) {G : Set X}
    (hrad : ∀ x ∈ chartBallSet L.e (L.e p) r, ∀ y ∈ chartBallSet L.e (L.e p) r,
      ∀ s ∈ Icc (0 : ℝ) 1, S.radialC L.e L.Φ x y s ∈ G)
    {x y : X} (hx : x ∈ chartBallSet L.e (L.e p) r)
    (hy : y ∈ chartBallSet L.e (L.e p) r) (hrel : S.logRelT L.e L.he L.Φ x y) :
    S.ChronIn G x y := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hGauss,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hxU : x ∈ chartBallSet L.e (L.e p) L.ri :=
    ⟨hx.1, Metric.ball_subset_ball hrri hx.2⟩
  have hyU : y ∈ chartBallSet L.e (L.e p) L.ri :=
    ⟨hy.1, Metric.ball_subset_ball hrri hy.2⟩
  obtain ⟨hstart, hstop⟩ := radial_ends hD hLog (hUR hxU) (hUR hyU)
  exact ⟨S.radialC L.e L.Φ x y, 0, 1,
    PWC2.piece _ (radial_tlPiece hD hκ hLog hR hGauss (hUR hxU) (hUR hyU) hrel)
      (fun _ _ => rfl), hstart, hstop, hrad x hx y hy⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
