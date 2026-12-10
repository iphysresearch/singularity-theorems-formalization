import SingularityLab.Geometry.C2GlobalDirectionScale

/-!
# Compact actual normal initial vectors in one constructed global scale

The tangent-vector topology uses actual linear atlas derivatives. The continuous lift of the
positive direction sphere bundle removes the intermediate chart-norm rescaling, has mass one,
and preserves the base point. Restricting to the proved compact same-carrier normal directions
gives compact, nonempty, nonzero actual normal initial data. No C¹ global scale, common focal
time, expansion continuity or causal exit is asserted.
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

/-- The actual tangent vector bundle, with its atlas topology constructed from trD. The fiber
at x is read in chartAt x, just as maxGeo's initial vector. -/
noncomputable def c2TangentVectorCore : FiberBundleCore (atlas E X) X E where
  baseSet e := e.1.source
  isOpen_baseSet e := e.1.open_source
  indexAt x := ⟨chartAt E x, chart_mem_atlas E x⟩
  mem_baseSet_at x := mem_chart_source E x
  coordChange e e' x v := trD e.1 e'.1 x v
  coordChange_self e x hx v := by rw [trD_self hx]; rfl
  continuousOn_coordChange e e' := by
    intro p hp
    exact (continuousAt_c2ChartVectorTransport e.2 e'.2 hp.1.1 hp.1.2 p.2).continuousWithinAt
  coordChange_comp e e' e'' x hx v := by
    have h := congrArg (fun L : E →L[ℝ] E => L v)
      (trD_comp e.2 e'.2 e''.2 hx.1.1 hx.1.2 hx.2)
    exact h

abbrev C2TangentVectorTotalSpace := (c2TangentVectorCore (E := E) (X := X)).TotalSpace

noncomputable def c2TangentVectorLocalTriv (e : atlas E X) :
    Trivialization E (c2TangentVectorCore (E := E) (X := X)).proj :=
  (c2TangentVectorCore (E := E) (X := X)).localTriv e

namespace C2AtlasScaleCover

variable {Z : Set X} (C : C2AtlasScaleCover (E := E) Z)

/-- Lift each positive tangent direction over Z to the unique actual vector in the proved
global scale. The preferred chart is only the storage convention for the vector fiber. -/
noncomputable def lift (q : {q : C2DirectionSphereTotalSpace (E := E) (X := X) // q.proj ∈ Z}) :
    C2TangentVectorTotalSpace (E := E) (X := X) :=
  ⟨q.1.proj, C.normalize (chartAt E q.1.proj) ⟨q.1.proj, q.2⟩
    (q.1.2 : C2DirectionSphere E).val⟩

theorem lift_proj (q : {q : C2DirectionSphereTotalSpace (E := E) (X := X) // q.proj ∈ Z}) :
    (C.lift q).proj = q.1.proj := rfl

/-- In every actual chart, the lifted vector is the normalized local reading. This supplies
actual tangent-map compatibility and removes the chartwise unit-sphere renormalization. -/
theorem lift_read (e : atlas E X)
    (q : {q : C2DirectionSphereTotalSpace (E := E) (X := X) // q.proj ∈ Z})
    (hx : q.1.proj ∈ e.1.source) :
    (c2TangentVectorLocalTriv e (C.lift q)).2 =
      C.normalize e.1 ⟨q.1.proj, q.2⟩ ((c2DirectionSphereLocalTriv e q.1).2 : E) := by
  let c : atlas E X := ⟨chartAt E q.1.proj, chart_mem_atlas E _⟩
  have hnorm : ‖(q.1.2 : C2DirectionSphere E).val‖ = 1 := q.1.2.2
  have hv0 : (q.1.2 : C2DirectionSphere E).val ≠ 0 :=
    ne_zero_of_norm_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have h := C.normalize_unitChartTransport (x := ⟨q.1.proj, q.2⟩)
    c.2 e.2 (mem_chart_source E _) hx hv0
  change C.normalize e.1 ⟨q.1.proj, q.2⟩
    (c2UnitChartTransport c.1 e.1 q.1.proj (q.1.2 : C2DirectionSphere E).val) = _ at h
  change trD c.1 e.1 q.1.proj
    (C.normalize c.1 ⟨q.1.proj, q.2⟩ (q.1.2 : C2DirectionSphere E).val) = _
  rw [← h]
  congr 1
  exact (c2DirectionSphereCoordChange_val c e (mem_chart_source E _) hx q.1.2).symm

theorem continuous_lift : Continuous C.lift := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let e : atlas E X := ⟨chartAt E q.1.proj, chart_mem_atlas E _⟩
  have hx : q.1.proj ∈ e.1.source := mem_chart_source E _
  have hbase : Continuous (fun r : {q : C2DirectionSphereTotalSpace (E := E) (X := X) //
      q.proj ∈ Z} => r.1.proj) :=
    (c2DirectionSphereCore (E := E) (X := X)).continuous_proj.comp continuous_subtype_val
  have hZ : Continuous (fun r : {q : C2DirectionSphereTotalSpace (E := E) (X := X) //
      q.proj ∈ Z} => (⟨r.1.proj, r.2⟩ : Z)) := hbase.subtype_mk _
  have hread : ContinuousAt (fun r : {q : C2DirectionSphereTotalSpace (E := E) (X := X) //
      q.proj ∈ Z} => ((c2DirectionSphereLocalTriv e r.1).2 : E)) q := by
    have h := ((c2DirectionSphereLocalTriv e).toOpenPartialHomeomorph.continuousAt hx).comp_of_eq
      continuous_subtype_val.continuousAt rfl
    exact continuous_subtype_val.continuousAt.comp_of_eq
      (continuous_snd.continuousAt.comp_of_eq h rfl) rfl
  have hv0 : (((c2DirectionSphereLocalTriv e q.1).2 : C2DirectionSphere E) : E) ≠ 0 :=
    ne_zero_of_norm_ne_zero (by rw [((c2DirectionSphereLocalTriv e q.1).2).2]; exact one_ne_zero)
  have hnorm := (C.continuousAt_normalize (x := ⟨q.1.proj, q.2⟩) e.2 hx hv0).comp_of_eq
    (hZ.continuousAt.prodMk hread) rfl
  have hp : ContinuousAt (fun r : {q : C2DirectionSphereTotalSpace (E := E) (X := X) //
      q.proj ∈ Z} => (r.1.proj, C.normalize e.1 ⟨r.1.proj, r.2⟩
        ((c2DirectionSphereLocalTriv e r.1).2 : E))) q := hbase.continuousAt.prodMk hnorm
  apply ((c2TangentVectorLocalTriv e).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left
    (show C.lift ⁻¹' (c2TangentVectorLocalTriv e).source ∈ 𝓝 q from
      hbase.continuousAt.preimage_mem_nhds (e.1.open_source.mem_nhds hx))).mpr
  apply hp.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.preimage_mem_nhds (e.1.open_source.mem_nhds hx)] with r hr
  apply Prod.ext
  · rfl
  · exact C.lift_read e r hr

end C2AtlasScaleCover

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A global scale constructed from the actual compact carrier, rather than supplied as a
control hypothesis. Only continuous norm operations are used. -/
noncomputable def C2EmbeddedFutureTrappedSurface.globalDirectionScale
    (D : C2EmbeddedFutureTrappedSurface S) : C2AtlasScaleCover (E := E) D.carrier :=
  Classical.choice (exists_c2AtlasScaleCover D.compact)

noncomputable def C2EmbeddedFutureTrappedSurface.fixedScaleNormalMap
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) :
    C2TangentVectorTotalSpace (E := E) (X := X) :=
  D.globalDirectionScale.lift ⟨q.1, q.2.1⟩

theorem C2EmbeddedFutureTrappedSurface.continuous_fixedScaleNormalMap
    (D : C2EmbeddedFutureTrappedSurface S) : Continuous D.fixedScaleNormalMap := by
  exact D.globalDirectionScale.continuous_lift.comp
    (continuous_subtype_val.subtype_mk fun q => q.2.1)

/-- All actual fixed-scale normal initial data are compact in the actual tangent-vector bundle.
This is the compact image of the already proved same-carrier normal-direction total space. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalData
    (D : C2EmbeddedFutureTrappedSurface S) : IsCompact (Set.range D.fixedScaleNormalMap) := by
  exact D.normalDirections_image_isCompact _ D.continuous_fixedScaleNormalMap

theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalData_nonempty
    (D : C2EmbeddedFutureTrappedSurface S) : (Set.range D.fixedScaleNormalMap).Nonempty := by
  obtain ⟨q, hq⟩ := D.normalDirections_nonempty
  exact ⟨D.fixedScaleNormalMap ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩⟩

theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalMap_proj
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) :
    (D.fixedScaleNormalMap q).proj = q.1.proj := rfl

theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalMap_ne_zero
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) :
    ((D.fixedScaleNormalMap q).2 : E) ≠ (0 : E) := by
  exact D.globalDirectionScale.normalize_ne_zero (chart_mem_atlas E _)
    (mem_chart_source E _) (ne_zero_of_norm_ne_zero (by rw [q.1.2.2]; exact one_ne_zero))

theorem C2EmbeddedFutureTrappedSurface.fixedScaleNormalMap_mass_one
    (D : C2EmbeddedFutureTrappedSurface S) (q : S.c2NormalDirectionSet D.carrier) :
    D.globalDirectionScale.mass (chartAt E q.1.proj) ⟨q.1.proj, q.2.1⟩
      ((D.fixedScaleNormalMap q).2 : E) = 1 := by
  exact D.globalDirectionScale.mass_normalize (chart_mem_atlas E _)
    (mem_chart_source E _) (ne_zero_of_norm_ne_zero (by rw [q.1.2.2]; exact one_ne_zero))

end LorentzSpacetimeC2
end SingularityLab.Geometry
