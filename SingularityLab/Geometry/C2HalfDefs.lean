import SingularityLab.Geometry.C2SpacetimeDefs
import SingularityLab.Geometry.C2ExampleDefs
import SingularityLab.Geometry.Minkowski

/-!
# SG-22 (input construction): the flat open half-space `X = {x : ℝ⁴ | x₁ < 1}`

Transparent input data only (nothing about geodesics, families or flows is proved here).

* `HalfSpace.U = {y : E4 | y 1 < 1}` is a true open half-space of `E4 = ℝ⁴`; the carrier `HX` is
  the subtype `U` with the induced topology (Hausdorff, second countable).
* One chart `chart : OpenPartialHomeomorph HX E4`, the open embedding `Subtype.val`
  (Mathlib `IsOpenEmbedding.toOpenPartialHomeomorph`): source `univ`, target `U` (not all of
  `E4`).  The atlas is `{chart}`, `chartAt _ = chart`; the only transition is the identity of
  `U`, so the atlas is smooth.
* `SH : LorentzSpacetimeC2 E4 HX` with the original seven fields: in every atlas chart `e` the
  constant Minkowski form `η = diag(−1,1,1,1)` (frozen pointwise `Minkowski.eta`,
  `Minkowski.eta_isLorentzian`) on `e.target`; overlap compatibility with the actual transition
  derivative; time orientation `e₀`.
* `gammaH t = t e₀` (a point of `HX`: its `x₁`-coordinate is `0`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace HalfSpace

open ContinuousLinearMap Filter Topology Set Manifold

abbrev E4 := StrictC2.E4

/-- The open half-space `U = {y | y₁ < 1}`. -/
def U : Set E4 := {y | y 1 < 1}

theorem isOpen_U : IsOpen U := isOpen_lt (continuous_apply 1) continuous_const

theorem mem_U {y : E4} : y ∈ U ↔ y 1 < 1 := Iff.rfl

/-- The carrier `X = {x : ℝ⁴ | x₁ < 1}` with the induced topology. -/
def HX : Type := U

instance : TopologicalSpace HX := inferInstanceAs (TopologicalSpace U)

instance : T2Space HX := inferInstanceAs (T2Space U)

instance : SecondCountableTopology HX := inferInstanceAs (SecondCountableTopology U)

/-- Coordinates of a point of `HX`. -/
def coord (x : HX) : E4 := Subtype.val (x : U)

theorem coord_mem (x : HX) : coord x ∈ U := (x : U).2

/-- The point of `HX` with coordinates `y ∈ U`. -/
def mk (y : E4) (hy : y ∈ U) : HX := (⟨y, hy⟩ : U)

theorem coord_mk (y : E4) (hy : y ∈ U) : coord (mk y hy) = y := rfl

theorem mk_coord (x : HX) : mk (coord x) (coord_mem x) = x := rfl

theorem coord_injective : Function.Injective coord := fun _ _ h => Subtype.ext h

instance : Nonempty HX := ⟨mk 0 (by simp [mem_U])⟩

theorem isOpenEmbedding_coord : IsOpenEmbedding coord := isOpen_U.isOpenEmbedding_subtypeVal

/-- The single chart: the open embedding `coord : HX → E4`, source `univ`, target `U`. -/
noncomputable def chart : OpenPartialHomeomorph HX E4 :=
  IsOpenEmbedding.toOpenPartialHomeomorph coord isOpenEmbedding_coord

theorem chart_apply (x : HX) : chart x = coord x := rfl

theorem chart_source : chart.source = univ := rfl

theorem chart_target : chart.target = U := by
  rw [chart, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  ext y

  exact ⟨fun ⟨x, hx⟩ => hx ▸ coord_mem x, fun hy => ⟨mk y hy, rfl⟩⟩

theorem chart_symm_apply {y : E4} (hy : y ∈ U) : chart.symm y = mk y hy :=
  coord_injective (by
    rw [← chart_apply, chart.right_inv (by rw [chart_target]; exact hy), coord_mk])

/-- The charted-space structure: atlas `{chart}`, `chartAt _ = chart`. -/
noncomputable instance : ChartedSpace E4 HX where
  atlas := {chart}
  chartAt _ := chart
  mem_chart_source x := by rw [chart_source]; exact mem_univ x
  chart_mem_atlas _ := mem_singleton _

theorem atlas_eq : atlas E4 HX = {chart} := rfl

theorem chartAt_eq (x : HX) : chartAt E4 x = chart := rfl

theorem chart_mem : chart ∈ atlas E4 HX := mem_singleton _

theorem mem_atlas_iff {e : OpenPartialHomeomorph HX E4} : e ∈ atlas E4 HX ↔ e = chart :=
  Iff.rfl

theorem transition_eq_self {y : E4} (hy : y ∈ (chart.symm ≫ₕ chart).source) :
    (chart.symm ≫ₕ chart) y = y := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact chart.right_inv hy.1

/-- The only transition is the identity of `U`: the atlas is smooth. -/
instance : HasGroupoid HX (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) := by
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) ?_
  intro e e' he he'
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id]
  rw [mem_atlas_iff.1 he, mem_atlas_iff.1 he']
  exact contDiffOn_id.congr fun y hy => transition_eq_self hy

/-- The constant Minkowski metric `η` on the target of a chart. -/
noncomputable def flat (e : OpenPartialHomeomorph HX E4) : LorentzMetricC2 E4 where
  U := e.target
  isOpen_U := e.open_target
  g := fun _ => Minkowski.eta
  c2 := contDiffOn_const
  lorentz := fun _ _ => Minkowski.eta_isLorentzian

theorem fderiv_transition_self {y : E4} (hy : y ∈ (transition chart chart).source) :
    fderiv ℝ (transition chart chart) y = ContinuousLinearMap.id ℝ E4 := by
  have hy1 : y ∈ chart.target := by
    simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff] at hy
    exact hy.1
  have h := trD_self (e := chart) (x := chart.symm y) (chart.map_target hy1)
  rwa [trD, chart.right_inv hy1] at h

theorem eta_e0 : Minkowski.eta (StrictC2.ev 0) (StrictC2.ev 0) = -1 := by
  rw [Minkowski.eta_apply]; simp [StrictC2.ev]

/-- **The flat open half-space space-time** (original seven fields). -/
noncomputable def SH : LorentzSpacetimeC2 E4 HX where
  metric e _ := flat e
  domain _ _ := rfl
  compat e he e' he' y hy := by
    obtain rfl := mem_atlas_iff.1 he
    obtain rfl := mem_atlas_iff.1 he'
    show Minkowski.eta = LorentzMetricC2.ChartMapC3.pullForm Minkowski.eta
      (fderiv ℝ (transition chart chart) y)
    rw [fderiv_transition_self hy]
    ext u v
    rfl
  timeField _ _ := fun _ => StrictC2.ev 0
  timeField_timelike _ _ _ _ := by
    show Minkowski.eta (StrictC2.ev 0) (StrictC2.ev 0) < 0
    rw [eta_e0]; norm_num
  timeField_cont _ _ := continuousOn_const
  timeField_compat e he e' he' y hy := by
    obtain rfl := mem_atlas_iff.1 he
    obtain rfl := mem_atlas_iff.1 he'
    show Minkowski.eta (StrictC2.ev 0)
      (fderiv ℝ (transition chart chart) y (StrictC2.ev 0)) < 0
    rw [fderiv_transition_self hy, ContinuousLinearMap.id_apply, eta_e0]; norm_num

/-- The central curve `γ(t) = t e₀` in `HX`. -/
noncomputable def gammaH (t : ℝ) : HX :=
  mk (t • StrictC2.ev 0) (by rw [mem_U]; simp [StrictC2.ev])

end HalfSpace

end SingularityLab.Geometry
