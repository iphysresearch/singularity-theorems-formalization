import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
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
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_IsJacobiAlong_eqOn_two
import Theorems.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_jacobi_local_solvable
import Theorems.Thm_SingularityLab_Geometry_glue_exists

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
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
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
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)
























































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)

private theorem covDA_eventuallyEq {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V =ᶠ[𝓝 t] S.covDA γ W :=
  h.eventuallyEq_nhds.mono fun _ hs => S.covDA_congr hs

private theorem alongDiffAt_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W)
    (hV : AlongDiffAt γ V t) : AlongDiffAt γ W t :=
  hV.congr_of_eventuallyEq (rep_congr h).symm





































private theorem JacobiAt.congr {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ} (h : J =ᶠ[𝓝 t] J')
    (hJ : S.JacobiAt γ J t) : S.JacobiAt γ J' t := by
  have hc := S.covDA_eventuallyEq (γ := γ) h
  refine ⟨⟨alongDiffAt_congr h hJ.1.1, alongDiffAt_congr hc hJ.1.2⟩, ?_⟩
  rw [← S.covDA_congr hc, show S.riemA γ J' (vel γ) (vel γ) t = S.riemA γ J (vel γ) (vel γ) t by
    simp only [riemA, h.self_of_nhds]]
  exact hJ.2







private theorem IsJacobiAlong.eqOn {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) : EqOn J₁ J₂ K :=
  fun _ hr => (SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ hKo hKc hKI h₁ h₂ hs hJ hP hr).1



/-- **Jacobi fields along a space-time geodesic on its whole interval** with arbitrary initial data
`(J(t₀), D_tJ(t₀))`. -/
private theorem exists_jacobiAlong {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (j p : E) : ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p := by
  obtain ⟨J, hJ, h0⟩ := glue_exists hγ.2.1 (S.JacobiAt γ) (fun J t => (J t, S.covDA γ J t))
    (fun h hJ => JacobiAt.congr S h hJ)
    (fun h => by simp only [h.self_of_nhds, S.covDA_congr h])
    (fun t ht => S.jacobi_local_solvable hγ t ht)
    (fun hKo hKc hKI hJ₁ hJ₂ s hs h0 => IsJacobiAlong.eqOn S hγ hKo hKc hKI hJ₁ hJ₂ hs
      (congrArg Prod.fst h0) (congrArg Prod.snd h0)) ht₀ (j, p)
  exact ⟨J, hJ, congrArg Prod.fst h0, congrArg Prod.snd h0⟩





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



























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}













private theorem __p2m_sourceProof_301bebdcfb636ec3 {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)}
    (hγ : S.IsSpacetimeGeodesic γ I) (ht₀I : t₀ ∈ I) (hab : a ≤ b)
    (hF : SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀))
    (hVP : SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)) :
    SG22Spec.EndpointProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) := by
  obtain ⟨hLa, hbR, hJI, hVo, -, hz₀V, -, ⟨η, hη, hηJ, -⟩, hcent, hcont, hread, -, -⟩ := hF
  refine ⟨fun h => S.exists_jacobiAlong hγ ht₀I h.1 _, fun ea hea eb heb ha hb => ?_⟩
  set C := S.famC (chartAt E (γ t₀)) t₀ with hC_def
  set z₀ := SG22Spec.z0 (E := E) γ t₀ with hz₀_def
  have ht₀J : t₀ ∈ Ioo L R := hηJ ⟨by linarith, by linarith⟩
  have haJ : a ∈ Ioo L R := ⟨hLa, by linarith⟩
  have hbJ : b ∈ Ioo L R := ⟨by linarith, hbR⟩
  have hslc : ∀ r ∈ Ioo L R, ContinuousOn (fun z => C z r) V := fun r hr =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hr, hz⟩
  set V₁ := V ∩ (fun z => C z a) ⁻¹' ea.source with hV₁_def
  have hV₁ : IsOpen V₁ := (hslc a haJ).isOpen_inter_preimage hVo ea.open_source
  set V' := V₁ ∩ (fun z => C z b) ⁻¹' eb.source with hV'_def
  have hV' : IsOpen V' :=
    ((hslc b hbJ).mono inter_subset_left).isOpen_inter_preimage hV₁ eb.open_source
  have hz₀V' : z₀ ∈ V' := ⟨⟨hz₀V, by show C z₀ a ∈ ea.source; rw [(hcent a haJ).1]; exact ha⟩,
    by show C z₀ b ∈ eb.source; rw [(hcent b hbJ).1]; exact hb⟩
  have hra : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => phaseRead ea C z a) z := fun z hz =>
    contDiffAt_comp_of_eq (hread ea hea (a, z) ⟨haJ, hz.1.1⟩ hz.1.2)
      (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hrb : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => phaseRead eb C z b) z := fun z hz =>
    contDiffAt_comp_of_eq (hread eb heb (b, z) ⟨hbJ, hz.1.1⟩ hz.2)
      (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hEP : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => (phaseRead ea C z a, phaseRead eb C z b)) z :=
    fun z hz => (hra z hz).prodMk (hrb z hz)
  have hEn : ∀ z ∈ V', ContDiffAt ℝ 1 (fun z => (ea (C z a), eb (C z b))) z :=
    fun z hz => (hra z hz).fst.prodMk (hrb z hz).fst
  have hda : HasFDerivAt (fun z => phaseRead ea C z a) (fderiv ℝ (fun z => phaseRead ea C z a) z₀)
      z₀ := ((hra z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt
  have hdb : HasFDerivAt (fun z => phaseRead eb C z b) (fderiv ℝ (fun z => phaseRead eb C z b) z₀)
      z₀ := ((hrb z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt
  have hdEP := hda.prodMk hdb
  have hdEn : HasFDerivAt (fun z => (ea (C z a), eb (C z b)))
      (((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (fun z => phaseRead ea C z a) z₀)).prod
        ((ContinuousLinearMap.fst ℝ E E).comp (fderiv ℝ (fun z => phaseRead eb C z b) z₀))) z₀ :=
    hda.fst.prodMk hdb.fst

  -- the derivative formulas through the actual variation of `s ↦ z₀ + s h`
  have key : ∀ (h : E × E) (Jh : ℝ → E), S.IsJacobiAlong γ Jh (Ioo L R) → Jh t₀ = h.1 →
      S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ z₀.1 z₀.2 h.1 →
      fderiv ℝ (fun z => phaseRead ea C z a) z₀ h = (rep ea γ Jh a, rep ea γ (S.covDA γ Jh) a -
          (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ Jh a)) ∧
      fderiv ℝ (fun z => phaseRead eb C z b) z₀ h = (rep eb γ Jh b, rep eb γ (S.covDA γ Jh) b -
          (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ Jh b)) := by
    intro h Jh hJh hJh0 hJhc
    set zc : ℝ → E × E := fun s => z₀ + s • h with hzc_def
    have hzcd : ∀ s, HasDerivAt zc h s := fun s =>
      ((hasDerivAt_id s).smul_const h).const_add z₀ |>.congr_deriv (by simp)
    have hzc0 : zc 0 = z₀ := by simp [hzc_def]
    obtain ⟨δ, hδ, hδV⟩ : ∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zc s ∈ V := by
      have hN : zc ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
        (hzcd 0).continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rw [hzc0]; exact hz₀V))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨δ, hδ, fun s hs => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hs
    have hzcC : ContDiffOn ℝ 1 zc (Ioo (-δ) δ) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    obtain ⟨-, -, -, hjac, hv0, hc0, hout⟩ := hVP zc δ hδ hδV hzcC hzc0
    rw [(hzcd 0).deriv] at hv0 hc0 hout
    have heq := SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two S hγ isOpen_Ioo isPreconnected_Ioo hJI hjac hJh ht₀J
      (hv0.trans hJh0.symm) (hc0.trans hJhc.symm)
    have side : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (r : ℝ), r ∈ Ioo L R →
        γ r ∈ e.source → fderiv ℝ (fun z => phaseRead e C z r) z₀ h =
          (rep e γ Jh r, rep e γ (S.covDA γ Jh) r -
            (S.metric e he).Γ (e (γ r)) (deriv (fun τ => e (γ τ)) r) (rep e γ Jh r)) := by
      intro e he r hr hre
      obtain ⟨-, hW, hZ⟩ := hout e he r hr hre
      have hJr : rep e γ Jh r = rep e γ (varField fun s => C (zc s)) r := by
        simp only [rep, (heq hr).1]
      have hPr : rep e γ (S.covDA γ Jh) r =
          rep e γ (S.covDA γ (varField fun s => C (zc s))) r := by
        simp only [rep, (heq hr).2]
      rw [hJr, hPr, hW, hZ]
      exact Prod.ext rfl (add_sub_cancel_right _ _).symm

    exact ⟨side ea hea a haJ ha, side eb heb b hbJ hb⟩
  refine ⟨V', hV', hz₀V', inter_subset_left.trans inter_subset_left,
    fun z hz => ⟨hz.1.2, hz.2⟩, fun z hz => (hEn z hz).contDiffWithinAt,
    fun z hz => (hEP z hz).contDiffWithinAt,
    ((hEn z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt,
    ((hEP z₀ hz₀V').differentiableAt (by norm_num)).hasFDerivAt, ?_, ?_⟩
  · intro h Jh hJh hJh0 hJhc
    obtain ⟨ka, kb⟩ := key h Jh hJh hJh0 hJhc
    rw [hdEn.fderiv, hdEP.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ka, kb, and_self]
  · intro J₀ hJ₀
    obtain ⟨ka, kb⟩ := key (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ z₀.1 z₀.2 (J₀ t₀)) J₀
      (fun t ht => hJ₀ t (hJI ht)) rfl (by simp only [sub_add_cancel])
    rw [hdEn.fderiv, hdEP.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ka, kb, and_self]



end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_301bebdcfb636ec3) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_301bebdcfb636ec3
