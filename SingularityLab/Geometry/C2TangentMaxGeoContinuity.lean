import SingularityLab.Geometry.C2CompactProp
import SingularityLab.Geometry.C2FixedScaleFocalInput

/-!
Actual maximal-geodesic evaluation on the already constructed
actual tangent bundle. Joint continuity is derived from the genuine C¹ local-flow propagation
`locRep_along`; no global-flow, continuity or completeness provider is introduced.
The compact-image theorem is conditional only on actual domain membership on the stated box.
It does not prove that an arbitrary horismos point belongs to that image.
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

/-- Actual chart coordinates of an actual tangent vector; preferred-chart storage is converted
by the already proved tangent-bundle trivialization. -/
noncomputable def c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) : E × E :=
  (e.1 z.proj, (c2TangentVectorLocalTriv e z).2)

namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

noncomputable def tangentMaxGeo
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) (t : ℝ) : X :=
  S.maxGeo z.proj (z.2 : E) 0 t

def tangentMaxGeoDomain : Set (ℝ × C2TangentVectorTotalSpace (E := E) (X := X)) :=
  {q | q.1 ∈ S.maxDom q.2.proj (q.2.2 : E) 0}

variable {S}

/-- This is equality of the actual chosen maximal curves, not merely equality on a local
segment: the two initial data are definitionally the same after actual inverse trD. -/
theorem famC_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) (hz : z.proj ∈ e.1.source) :
    S.famC e.1 0 (c2TangentChartData e z) = S.tangentMaxGeo z := by
  let v : E := z.2
  change S.maxGeo (e.1.symm (e.1 z.proj))
    (trD e.1 (chartAt E (e.1.symm (e.1 z.proj))) (e.1.symm (e.1 z.proj))
      (trD (chartAt E z.proj) e.1 z.proj v)) 0 = S.maxGeo z.proj v 0
  rw [e.1.left_inv hz, trD_inv (chart_mem_atlas E _) e.2 (mem_chart_source E _) hz v]

theorem domC_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) (hz : z.proj ∈ e.1.source) :
    S.domC e.1 0 (c2TangentChartData e z) = S.maxDom z.proj (z.2 : E) 0 := by
  let v : E := z.2
  change S.maxDom (e.1.symm (e.1 z.proj))
    (trD e.1 (chartAt E (e.1.symm (e.1 z.proj))) (e.1.symm (e.1 z.proj))
      (trD (chartAt E z.proj) e.1 z.proj v)) 0 = S.maxDom z.proj v 0
  rw [e.1.left_inv hz, trD_inv (chart_mem_atlas E _) e.2 (mem_chart_source E _) hz v]

theorem continuousAt_c2TangentChartData (e : atlas E X)
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) (hz : z.proj ∈ e.1.source) :
    ContinuousAt (c2TangentChartData e) z := by
  have hp : ContinuousAt (fun w : C2TangentVectorTotalSpace (E := E) (X := X) => w.proj) z :=
    (c2TangentVectorCore (E := E) (X := X)).continuous_proj.continuousAt
  have hx : ContinuousAt (fun w : C2TangentVectorTotalSpace (E := E) (X := X) => e.1 w.proj) z :=
    ContinuousAt.comp (g := e.1) (f := fun w : C2TangentVectorTotalSpace (E := E) (X := X) => w.proj)
      (e.1.continuousAt hz) hp
  have htriv : ContinuousAt (c2TangentVectorLocalTriv e) z :=
    (c2TangentVectorLocalTriv e).toOpenPartialHomeomorph.continuousAt hz
  have hv : ContinuousAt (fun w => (c2TangentVectorLocalTriv e w).2) z :=
    ContinuousAt.comp (g := Prod.snd) (f := c2TangentVectorLocalTriv e) continuousAt_snd htriv
  exact hx.prodMk hv

/-- Every actual tangent initial datum and every time in ITS ACTUAL maximal domain is a
LocRep point. The preferred chart only simplifies the initial chart reading. -/
theorem locRep_tangentMaxGeo
    (z : C2TangentVectorTotalSpace (E := E) (X := X)) {t : ℝ}
    (ht : t ∈ S.maxDom z.proj (z.2 : E) 0) :
    S.LocRep (chartAt E z.proj) 0 t
      (c2TangentChartData ⟨chartAt E z.proj, chart_mem_atlas E _⟩ z) := by
  let v : E := z.2
  let e : atlas E X := ⟨chartAt E z.proj, chart_mem_atlas E _⟩
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec z.proj v 0
  have hsrc : S.maxGeo z.proj v 0 0 ∈ e.1.source := by
    rw [hp]
    exact mem_chart_source E _
  have hder : deriv (fun s => e.1 (S.maxGeo z.proj v 0 s)) 0 = v := by
    change deriv (fun s => chartAt E z.proj (S.maxGeo z.proj v 0 s)) 0 = _
    simpa only [vel, hp] using hv
  have h : S.LocRep e.1 0 t (e.1 (S.maxGeo z.proj v 0 0),
      deriv (fun s => e.1 (S.maxGeo z.proj v 0 s)) 0) :=
    (S.locRep_along e.2 hm.1 h0 hsrc).2 t ht
  rw [hp, hder] at h
  change S.LocRep e.1 0 t
    (e.1 z.proj, trD (chartAt E z.proj) e.1 z.proj v)
  have hD : trD (chartAt E z.proj) e.1 z.proj v = v := by
    change trD (chartAt E z.proj) (chartAt E z.proj) z.proj v = v
    simp only [trD_self (mem_chart_source E z.proj), ContinuousLinearMap.id_apply]
  rw [hD]
  exact h

/-- Actual maximal-geodesic evaluation is jointly continuous at every actual domain point.
No statement is made about the arbitrary values of the total chosen maxGeo outside its domain. -/
theorem continuousAt_tangentMaxGeo {t : ℝ}
    {z : C2TangentVectorTotalSpace (E := E) (X := X)}
    (ht : t ∈ S.maxDom z.proj (z.2 : E) 0) :
    ContinuousAt (fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) (t, z) := by
  let e : atlas E X := ⟨chartAt E z.proj, chart_mem_atlas E _⟩
  have hz : z.proj ∈ e.1.source := mem_chart_source E _
  have hdata : ContinuousAt (c2TangentChartData e) z := continuousAt_c2TangentChartData e z hz
  have hinput : ContinuousAt
      (fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
        (q.1, c2TangentChartData e q.2)) (t, z) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp (g := c2TangentChartData e) (f := Prod.snd) hdata continuousAt_snd)
  have hrep : S.LocRep e.1 0 t (c2TangentChartData e z) := S.locRep_tangentMaxGeo z ht
  have hc := hrep.continuousAt.comp_of_eq hinput rfl
  have hbase : ContinuousAt
      (fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) => q.2.proj) (t, z) :=
    (c2TangentVectorCore (E := E) (X := X)).continuous_proj.continuousAt.comp continuousAt_snd
  apply hc.congr
  filter_upwards [hbase.preimage_mem_nhds (e.1.open_source.mem_nhds hz)] with q hq
  exact congrFun (S.famC_c2TangentChartData e q.2 hq) q.1

theorem continuousOn_tangentMaxGeo :
    ContinuousOn (fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) S.tangentMaxGeoDomain := by
  intro q hq
  exact (S.continuousAt_tangentMaxGeo hq).continuousWithinAt

/-- Compact initial data and a compact parameter interval have a compact ACTUAL development
provided each interval time lies in the corresponding ACTUAL maximal domain. This is not a
horismos coverage theorem. -/
theorem isCompact_tangentMaxGeo_image
    {K : Set (C2TangentVectorTotalSpace (E := E) (X := X))} (hK : IsCompact K)
    {a b : ℝ}
    (hdom : ∀ z ∈ K, Icc a b ⊆ S.maxDom z.proj (z.2 : E) 0) :
    IsCompact ((fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) '' (Icc a b ×ˢ K)) := by
  apply (isCompact_Icc.prod hK).image_of_continuousOn
  exact S.continuousOn_tangentMaxGeo.mono (fun q hq => hdom q.2 hq.2 hq.1)

/-- The actual fixed-scale normal initial-data set is the compact set proved in
`C2FixedScaleNormalData`. Only actual fixed-scale domain membership is requested here. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment
    (D : C2EmbeddedFutureTrappedSurface S) {a b : ℝ}
    (hdom : ∀ q : S.c2NormalDirectionSet D.carrier, Icc a b ⊆ D.fixedScaleNormalDom q) :
    IsCompact ((fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) '' (Icc a b ×ˢ Set.range D.fixedScaleNormalMap)) := by
  apply S.isCompact_tangentMaxGeo_image D.isCompact_fixedScaleNormalData
  rintro z ⟨q, rfl⟩
  exact hdom q

/-- In the actual causal-completeness reductio, every finite interval lies in every
constructed normal ray's actual maximal domain. The resulting ACTUAL compact development
uses the intrinsic compact normal-data set, without a supplied global-flow condition. -/
theorem C2EmbeddedFutureTrappedSurface.isCompact_fixedScaleNormalDevelopment_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hcomplete : S.C2IsCausallyComplete) (a b : ℝ) :
    IsCompact ((fun q : ℝ × C2TangentVectorTotalSpace (E := E) (X := X) =>
      S.tangentMaxGeo q.2 q.1) '' (Icc a b ×ˢ Set.range D.fixedScaleNormalMap)) := by
  apply D.isCompact_fixedScaleNormalDevelopment
  intro q
  have hmax := D.fixedScaleNormalGeo_maximal_future_null hdim q
  have hD : D.fixedScaleNormalDom q = univ :=
    hcomplete _ _ hmax.1 (fun t ht => (hmax.2 t ht).1)
  intro t _
  rw [hD]
  exact mem_univ _

end LorentzSpacetimeC2
end SingularityLab.Geometry
