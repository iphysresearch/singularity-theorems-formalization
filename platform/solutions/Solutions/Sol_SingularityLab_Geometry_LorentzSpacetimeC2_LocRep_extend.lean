import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.Thm_SingularityLab_Geometry_LorentzMetricC2_IsC1PhaseFlow_shift
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_continuousAt
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_read
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_of_flow

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



namespace LorentzMetricC2

















end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)























/-- **Actual velocity in any chart**: `(e ∘ γ)'(t) = D(transition)(vel γ t)`. -/
private theorem IsSpacetimeGeodesic.hasDerivAt_chart {γ : ℝ → X} {I : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s))
      (fderiv ℝ (transition (chartAt E (γ t)) e) (chartAt E (γ t) (γ t)) (vel γ t)) t :=
  SingularityLab.Geometry.hasDerivAt_chart (h.curveDiffAt S ht) he hte































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The actual velocity from the derivative of the reading in any atlas chart. -/
private theorem vel_eq_trD_deriv {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hte : γ t ∈ e.source) :
    vel (E := E) γ t = trD e (chartAt E (γ t)) (γ t) (deriv (fun s => e (γ s)) t) := by
  rw [(hγ.hasDerivAt_chart S ht he hte).deriv]
  exact (trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) hte (vel γ t)).symm







private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem contDiffAt_comp_of_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f x) (hy : f x = y) :
    ContDiffAt ℝ 1 (g ∘ f) x := by
  subst hy
  exact hg.comp x hf

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)







variable {S e₀ t₀}

private theorem famC_spec (z : E × E) :
    t₀ ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z t₀ = e₀.symm z.1 ∧
    vel (E := E) (S.famC e₀ t₀ z) t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 ∧
    S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (S.domC e₀ t₀ z) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = e₀.symm z.1 →
      vel (E := E) γ' t₀ = trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2 →
      J ⊆ S.domC e₀ t₀ z ∧ EqOn γ' (S.famC e₀ t₀ z) J := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    S.maxGeo_spec (e₀.symm z.1) (trD e₀ (chartAt E (e₀.symm z.1)) (e₀.symm z.1) z.2) t₀
  exact ⟨h1, h2, h3, h4.1, h5⟩

private theorem LocRep.box {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ∃ (a b : ℝ) (U : Set (E × E)), t₁ ∈ Ioo a b ∧ IsOpen U ∧ z₁ ∈ U ∧
      ∀ t ∈ Ioo a b, ∀ z ∈ U, S.LocRep e₀ t₀ t z := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact ⟨t₂ - ε, t₂ + ε, U, ht₁, hU, hz₁, fun t ht z hz =>
    ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht, hU, hz, hw, hwW, hrep⟩⟩



private theorem LocRep.mem_dom {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    t₁ ∈ S.domC e₀ t₀ z₁ := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact (hrep z₁ hz₁).1 ht₁





/-- The time slice of the family is continuous on the `z`-set of a `LocRep` box. -/
private theorem LocRep.continuousAt_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    ContinuousAt (fun z => S.famC e₀ t₀ z t₁) z₁ :=
  h.continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

/-- The time slice of an output-chart reading is `C¹` at a `LocRep` point. -/
private theorem LocRep.read_slice {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X)
    (hs : S.famC e₀ t₀ z₁ t₁ ∈ e'.source) :
    ContDiffAt ℝ 1 (fun z => phaseRead e' (S.famC e₀ t₀) z t₁) z₁ :=
  contDiffAt_comp_of_eq (h.read he' hs) (contDiffAt_const.prodMk contDiffAt_id) rfl



private theorem LocRep.of_flow {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ}
    {W : Set (E × E)} {Ψ : ℝ × (E × E) → E × E} (hΨ : (S.metric e he).IsC1PhaseFlow T' ε W Ψ)
    {U : Set (E × E)} (hU : IsOpen U) {w : E × E → E × E} (hw : ContDiffOn ℝ 1 w U)
    (hwW : MapsTo w U W)
    (hdat : ∀ z ∈ U, T' ∈ S.domC e₀ t₀ z ∧ S.famC e₀ t₀ z T' = e.symm (w z).1 ∧
      vel (E := E) (S.famC e₀ t₀ z) T' =
        trD e (chartAt E (e.symm (w z).1)) (e.symm (w z).1) (w z).2)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (T' - ε) (T' + ε)) {z₁ : E × E} (hz₁ : z₁ ∈ U) :
    S.LocRep e₀ t₀ t₁ z₁ :=
  ⟨e, he, T', ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, rep_of_flow he hΨ hwW hdat⟩



/-- **Propagation step**: a `LocRep` point `(T', z₁)` and an SG-21 flow of an atlas chart `e`
anchored at `T` with `|T − T'| < ε`, whose data set contains the actual `e`-data of `C z₁` at
`T'`, give a `LocRep` point `(T, z₁)` (variable-anchor time translation). -/
private theorem LocRep.__p2m_sourceProof_669e2ae95a5f869a {T' : ℝ} {z₁ : E × E} (hL : S.LocRep e₀ t₀ T' z₁)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T ε : ℝ} {W : Set (E × E)}
    {Φ : ℝ × (E × E) → E × E} (hΦ : (S.metric e he).IsC1PhaseFlow T ε W Φ)
    (hT : T ∈ Ioo (T' - ε) (T' + ε)) (hsrc : S.famC e₀ t₀ z₁ T' ∈ e.source)
    (hW : phaseRead e (S.famC e₀ t₀) z₁ T' ∈ W) : S.LocRep e₀ t₀ T z₁ := by
  obtain ⟨a, b, U₁, hT'ab, hU₁, hz₁U₁, hall⟩ := hL.box
  have hLz : ∀ z ∈ U₁, S.LocRep e₀ t₀ T' z := fun z hz => hall T' hT'ab z hz
  have hfc : ContinuousOn (fun z => S.famC e₀ t₀ z T') U₁ := fun z hz =>
    (hLz z hz).continuousAt_slice.continuousWithinAt
  set U₂ := U₁ ∩ (fun z => S.famC e₀ t₀ z T') ⁻¹' e.source with hU₂_def
  have hU₂ : IsOpen U₂ := hfc.isOpen_inter_preimage hU₁ e.open_source
  have hwC : ContDiffOn ℝ 1 (fun z => phaseRead e (S.famC e₀ t₀) z T') U₂ := fun z hz =>
    ((hLz z hz.1).read_slice he hz.2).contDiffWithinAt
  set U := U₂ ∩ (fun z => phaseRead e (S.famC e₀ t₀) z T') ⁻¹' W with hU_def
  have hU : IsOpen U := hwC.continuousOn.isOpen_inter_preimage hU₂ hΦ.isOpen
  have hΨ := hΦ.shift T'
  refine LocRep.of_flow he hΨ hU (hwC.mono inter_subset_left) (fun z hz => hz.2) ?_ hT
    ⟨⟨hz₁U₁, hsrc⟩, hW⟩
  intro z hz
  have hTd : T' ∈ S.domC e₀ t₀ z := (hLz z hz.1.1).mem_dom
  have hs : S.famC e₀ t₀ z T' ∈ e.source := hz.1.2
  have hx : e.symm (phaseRead e (S.famC e₀ t₀) z T').1 = S.famC e₀ t₀ z T' := e.left_inv hs
  refine ⟨hTd, hx.symm, ?_⟩
  rw [hx]
  exact S.vel_eq_trD_deriv (famC_spec z).2.2.2.1 hTd he hs



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_669e2ae95a5f869a) := @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.__p2m_sourceProof_669e2ae95a5f869a
