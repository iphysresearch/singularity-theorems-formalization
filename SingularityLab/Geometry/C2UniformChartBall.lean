import SingularityLab.Geometry.C2CompactChartBall
import Mathlib.Topology.Metrizable.Urysohn

/-!
Locally uniform actual C² chart balls.

The auxiliary compatible metric is used only for an open-cover selection argument.
The chart record stores the already proved LocalComparisonAt data; it carries no
global causal assumption. The chosen chart centre q(y) need not equal y.
The vertex consumer proves absence of a limit for an exit-vertex sequence only.
It does not assert a general Lipschitz limit-curve theorem or geodesic generation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

/-- An open cover of a metrizable space admits a pointwise choice which contains
a common neighbourhood of each point for all nearby choices. -/
theorem exists_locally_uniform_open_cover
    {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {I : Type*} (O : I → Set Y) (hO : ∀ i, IsOpen (O i))
    (hcover : ∀ y, ∃ i, y ∈ O i) :
    ∃ select : Y → I, (∀ y, y ∈ O (select y)) ∧
      ∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ O (select y) := by
  classical
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  set G : Y → Set ℝ := fun y =>
    {a | 0 < a ∧ a ≤ 1 ∧ ∃ i, Metric.closedBall y a ⊆ O i}
  have hGne : ∀ y, ∃ a, a ∈ G y := by
    intro y
    obtain ⟨i, hy⟩ := hcover y
    obtain ⟨a, ha, hsub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 ((hO i).mem_nhds hy)
    exact ⟨min a 1, lt_min ha one_pos, min_le_right _ _, i,
      (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩
  have hGbdd : ∀ y, BddAbove (G y) := fun y => ⟨1, fun a ha => ha.2.1⟩
  have hRpos : ∀ y, 0 < sSup (G y) := fun y => by
    obtain ⟨a, ha⟩ := hGne y
    exact lt_of_lt_of_le ha.1 (le_csSup (hGbdd y) ha)
  have hchoice : ∀ y, ∃ a ∈ G y, sSup (G y) / 2 < a := fun y =>
    exists_lt_of_lt_csSup (hGne y) (half_lt_self (hRpos y))
  choose a haG halt using hchoice
  choose select hsub using fun y => (haG y).2.2
  refine ⟨select, fun y => hsub y (Metric.mem_closedBall_self (haG y).1.le),
    fun p => ?_⟩
  have hap := (haG p).1
  have hlow : ∀ y ∈ Metric.ball p (a p / 2), a p / 2 ≤ sSup (G y) := by
    intro y hy
    refine le_csSup (hGbdd y) ⟨half_pos hap,
      (half_le_self hap.le).trans (haG p).2.1, select p, fun z hz => hsub p ?_⟩
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy
    calc dist z p ≤ dist z y + dist y p := dist_triangle _ _ _
      _ ≤ a p := by linarith
  refine ⟨Metric.ball p (a p / 8), Metric.ball_mem_nhds _ (by positivity),
    fun y hy z hz => ?_⟩
  have hy' : y ∈ Metric.ball p (a p / 2) :=
    Metric.ball_subset_ball (by linarith) hy
  have h1 := hlow y hy'
  have h2 := halt y
  refine hsub y ?_
  rw [Metric.mem_closedBall]
  rw [Metric.mem_ball] at hy hz
  calc dist z y ≤ dist z p + dist p y := dist_triangle _ _ _
    _ = dist z p + dist y p := by rw [dist_comm p y]
    _ ≤ a y := by linarith

/-- An exit-vertex sequence for locally uniform neighbourhoods cannot converge. -/
theorem not_tendsto_of_locally_uniform_exits
    {Y : Type*} [TopologicalSpace Y] {O : Y → Set Y}
    (huniform : ∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ O y)
    {v : ℕ → Y} (hexit : ∀ n, v (n + 1) ∉ O (v n)) :
    ¬ ∃ p, Tendsto v atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  obtain ⟨W, hW, hWsub⟩ := huniform p
  have h1 : ∀ᶠ n in atTop, v n ∈ W := hp hW
  have h2 : ∀ᶠ n in atTop, v (n + 1) ∈ W :=
    (tendsto_add_atTop_iff_nat 1).2 hp hW
  obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
  exact hexit n (hWsub _ hn hn')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- A record of source-backed local comparison data at one actual C² point.
Every field is constructed by localComparisonAt_exists; no global field is stored. -/
structure C2LocalChart (S : LorentzSpacetimeC2 E X) (p : X) where
  e : OpenPartialHomeomorph X E
  he : e ∈ atlas E X
  ρ : ℝ
  κ : ℝ
  ro : ℝ
  ri : ℝ
  Φ : E → E → E
  hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ

variable {S : LorentzSpacetimeC2 E X}

/-- Actual local comparison charts exist for every point of every actual C² metric. -/
theorem exists_c2LocalChart (S : LorentzSpacetimeC2 E X) (p : X) :
    Nonempty (S.C2LocalChart p) := by
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ :=
    localComparisonAt_exists S e he (mem_chart_source E p)
  exact ⟨⟨e, he, ρ, κ, ro, ri, Φ, hcmp⟩⟩

namespace C2LocalChart
variable {p : X} (L : S.C2LocalChart p)

/-- These are the existing actual inverse-chart sets, not new causal predicates. -/
abbrev OB (r : ℝ) : Set X := C2ChartBall.OB L.e p r
abbrev CB (r : ℝ) : Set X := C2ChartBall.CB L.e p r
abbrev SB (r : ℝ) : Set X := C2ChartBall.SB L.e p r

theorem ri_pos : 0 < L.ri := by
  rcases L.hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  exact hri

theorem isOpen_OB (r : ℝ) : IsOpen (L.OB r) :=
  C2ChartBall.isOpen_OB L.e p r

theorem OB_mem_nhds {r : ℝ} (hr : 0 < r) : L.OB r ∈ 𝓝 p :=
  C2ChartBall.OB_mem_nhds L.hcmp hr

theorem not_mem_OB_of_SB {r : ℝ} (hr : r < L.ri) {x : X}
    (hx : x ∈ L.SB r) : x ∉ L.OB r :=
  C2ChartBall.not_mem_OB_of_SB L.hcmp hr hx

end C2LocalChart

/-- Locally uniform actual C² chart balls. Their centres may differ from the
points indexing the choices, and their radii are strictly below the inner radius. -/
theorem exists_uniform_charts (S : LorentzSpacetimeC2 E X) :
    ∃ (q : X → X) (L : ∀ y, S.C2LocalChart (q y)) (r : X → ℝ),
      (∀ y, 0 < r y ∧ r y < (L y).ri ∧ y ∈ (L y).OB (r y)) ∧
      ∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ (L y).OB (r y) := by
  classical
  -- Local compactness and metrizability follow from the existing manifold
  -- hypotheses. The compatible metric is confined to the topological helper.
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let L₀ : ∀ p : X, S.C2LocalChart p :=
    fun p => Classical.choice (S.exists_c2LocalChart p)
  let I := Σ p : X, {r : ℝ // 0 < r ∧ r < (L₀ p).ri}
  let O : I → Set X := fun i => (L₀ i.1).OB i.2.1
  have hO : ∀ i, IsOpen (O i) := fun i => (L₀ i.1).isOpen_OB i.2.1
  have hcover : ∀ y, ∃ i, y ∈ O i := by
    intro y
    let i : I := ⟨y, (L₀ y).ri / 2, half_pos (L₀ y).ri_pos,
      half_lt_self (L₀ y).ri_pos⟩
    refine ⟨i, ?_⟩
    change y ∈ (L₀ y).OB ((L₀ y).ri / 2)
    exact mem_of_mem_nhds ((L₀ y).OB_mem_nhds (half_pos (L₀ y).ri_pos))
  obtain ⟨select, hsel, huniform⟩ := exists_locally_uniform_open_cover O hO hcover
  refine ⟨fun y => (select y).1, fun y => L₀ (select y).1,
    fun y => (select y).2.1, ?_, ?_⟩
  · intro y
    exact ⟨(select y).2.2.1, (select y).2.2.2, hsel y⟩
  · exact huniform

/-- The sphere-exit vertices associated with a locally uniform actual chart
choice have no limit. This is only a vertex-sequence statement. -/
theorem sphere_vertices_not_tendsto
    {q : X → X} {L : ∀ y, S.C2LocalChart (q y)} {r : X → ℝ}
    (hr : ∀ y, r y < (L y).ri)
    (huniform : ∀ p, ∃ W ∈ 𝓝 p, ∀ y ∈ W, W ⊆ (L y).OB (r y))
    {v : ℕ → X} (hexit : ∀ n, v (n + 1) ∈ (L (v n)).SB (r (v n))) :
    ¬ ∃ p, Tendsto v atTop (𝓝 p) := by
  apply not_tendsto_of_locally_uniform_exits huniform
  intro n
  exact (L (v n)).not_mem_OB_of_SB (hr (v n)) (hexit n)

end LorentzSpacetimeC2
end SingularityLab.Geometry
