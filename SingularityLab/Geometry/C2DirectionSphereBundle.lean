import SingularityLab.Geometry.C2NullDirectionTransition
import Mathlib.Topology.FiberBundle.Basic

/-!
# Actual normalized tangent-direction sphere bundle

The transition maps are actual tangent-chart derivatives followed by
positive norm normalization.  The norm is used continuously, never differentiated.
This module is independent of any Lorentz metric and does not select an affine scale globally.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

abbrev C2DirectionSphere (E : Type*) [NormedAddCommGroup E] := {v : E // ‖v‖ = 1}

/-- Off the actual chart overlap the unused coordinate-change function is extended by the
identity.  No continuity there is required by `FiberBundleCore`. -/
noncomputable def c2DirectionSphereCoordChange
    (e e' : atlas E X) (x : X) (v : C2DirectionSphere E) : C2DirectionSphere E := by
  classical
  exact if hx : x ∈ e.1.source ∧ x ∈ e'.1.source then
    c2UnitSphereChartHomeomorph e.2 e'.2 hx.1 hx.2 v
  else v

theorem c2DirectionSphereCoordChange_val
    (e e' : atlas E X) {x : X} (hx : x ∈ e.1.source) (hx' : x ∈ e'.1.source)
    (v : C2DirectionSphere E) :
    (c2DirectionSphereCoordChange e e' x v : E) =
      c2UnitChartTransport e.1 e'.1 x v := by
  classical
  unfold c2DirectionSphereCoordChange
  rw [dif_pos ⟨hx, hx'⟩]
  rfl

theorem continuousOn_c2DirectionSphereCoordChange (e e' : atlas E X) :
    ContinuousOn (fun p : X × C2DirectionSphere E =>
      c2DirectionSphereCoordChange e e' p.1 p.2)
      ((e.1.source ∩ e'.1.source) ×ˢ univ) := by
  let D : Set (X × C2DirectionSphere E) := (e.1.source ∩ e'.1.source) ×ˢ univ
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Continuous.subtype_mk
  change Continuous (fun p : D =>
    (c2DirectionSphereCoordChange e e' p.1.1 p.1.2 : E))
  have heq : (fun p : D => (c2DirectionSphereCoordChange e e' p.1.1 p.1.2 : E)) =
      (fun p : D => c2UnitChartTransport e.1 e'.1 p.1.1 p.1.2) := by
    funext p
    exact c2DirectionSphereCoordChange_val e e' p.2.1.1 p.2.1.2 p.1.2
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : (p.1.2 : E) ≠ 0 :=
    ne_zero_of_norm_ne_zero (by rw [p.1.2.2]; exact one_ne_zero)
  have hpair : ContinuousAt (fun q : D => (q.1.1, (q.1.2 : E))) p :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
  exact (continuousAt_c2UnitChartTransport e.2 e'.2 p.2.1.1 p.2.1.2 hv).comp_of_eq hpair rfl

/-- The genuine positive-ray direction bundle, with actual atlas transport. -/
noncomputable def c2DirectionSphereCore :
    FiberBundleCore (atlas E X) X (C2DirectionSphere E) where
  baseSet e := e.1.source
  isOpen_baseSet e := e.1.open_source
  indexAt x := ⟨chartAt E x, chart_mem_atlas E x⟩
  mem_baseSet_at x := mem_chart_source E x
  coordChange := c2DirectionSphereCoordChange
  coordChange_self e x hx v := by
    apply Subtype.ext
    rw [c2DirectionSphereCoordChange_val e e hx hx]
    exact c2UnitChartTransport_self hx v.2
  continuousOn_coordChange := continuousOn_c2DirectionSphereCoordChange
  coordChange_comp e e' e'' x hx v := by
    apply Subtype.ext
    rw [c2DirectionSphereCoordChange_val e' e'' hx.1.2 hx.2,
      c2DirectionSphereCoordChange_val e e'' hx.1.1 hx.2,
      c2DirectionSphereCoordChange_val e e' hx.1.1 hx.1.2]
    exact c2UnitChartTransport_cocycle e.2 e'.2 e''.2 hx.1.1 hx.1.2 hx.2 v

abbrev C2DirectionSphereTotalSpace :=
  (c2DirectionSphereCore (E := E) (X := X)).TotalSpace

/-- Actual local trivializations supplied by the proved bundle core, rather than a provider. -/
noncomputable def c2DirectionSphereLocalTriv (e : atlas E X) :
    Trivialization (C2DirectionSphere E)
      (c2DirectionSphereCore (E := E) (X := X)).proj :=
  (c2DirectionSphereCore (E := E) (X := X)).localTriv e

theorem c2DirectionSphereLocalTriv_baseSet (e : atlas E X) :
    (c2DirectionSphereLocalTriv e).baseSet = e.1.source := rfl

theorem c2DirectionSphereLocalTriv_source (e : atlas E X) :
    (c2DirectionSphereLocalTriv e).source =
      (c2DirectionSphereCore (E := E) (X := X)).proj ⁻¹' e.1.source := rfl

theorem c2DirectionSphereLocalTriv_target (e : atlas E X) :
    (c2DirectionSphereLocalTriv e).target = e.1.source ×ˢ univ := rfl

/-- The actual local readings of one global direction obey the normalized tangent transition.
This is an equality of vectors, independent of either normal-branch label. -/
theorem c2DirectionSphereLocalTriv_change (e e' : atlas E X)
    (q : C2DirectionSphereTotalSpace (E := E) (X := X))
    (hx : q.proj ∈ e.1.source) (hx' : q.proj ∈ e'.1.source) :
    c2UnitChartTransport e.1 e'.1 q.proj ((c2DirectionSphereLocalTriv e q).2 : E) =
      ((c2DirectionSphereLocalTriv e' q).2 : E) := by
  let Z := c2DirectionSphereCore (E := E) (X := X)
  have h := Z.coordChange_comp (Z.indexAt q.proj) e e' q.proj
    ⟨⟨Z.mem_baseSet_at q.proj, hx⟩, hx'⟩ q.2
  have hval := congrArg (fun v : C2DirectionSphere E => (v : E)) h
  change (c2DirectionSphereCoordChange e e' q.proj
    (Z.coordChange (Z.indexAt q.proj) e q.proj q.2) : E) = _ at hval
  rw [c2DirectionSphereCoordChange_val e e' hx hx'] at hval
  exact hval

end SingularityLab.Geometry
