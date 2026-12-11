import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_Along




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold



section Glue

theorem isPreconnected_inter_real {K L : Set ℝ} (hK : IsPreconnected K) (hL : IsPreconnected L) :
    IsPreconnected (K ∩ L) :=
  isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hK).inter (isPreconnected_iff_ordConnected.1 hL))

/-- **Open–closed propagation.**  On a preconnected set, a property that propagates to
neighbourhoods and is closed under accumulation holds everywhere once it holds at one point. -/
theorem subset_of_open_closed {K A : Set ℝ} (hKc : IsPreconnected K)
    (hopen : ∀ s ∈ K, s ∈ A → ∀ᶠ r in 𝓝 s, r ∈ A)
    (hclosed : ∀ s ∈ K, (∃ᶠ r in 𝓝 s, r ∈ A) → s ∈ A) {s₀ : ℝ} (h₀ : s₀ ∈ K)
    (hA₀ : s₀ ∈ A) : K ⊆ A := by
  set u : Set ℝ := {s | ∀ᶠ r in 𝓝 s, r ∈ A}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have huA : u ⊆ A := fun s hs => hs.self_of_nhds
  have hsub : K ⊆ u := hKc.subset_of_closure_inter_subset hu ⟨s₀, h₀, hopen s₀ h₀ hA₀⟩
    fun s ⟨hs, hsK⟩ => hopen s hsK (hclosed s hsK
      ((mem_closure_iff_frequently.1 hs).mono fun r hr => huA hr))
  exact hsub.trans huA

variable {α β : Type*}



end Glue





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric















end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric





end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



theorem vel_congr {γ γ' : ℝ → X} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') : vel (E := E) γ t = vel γ' t := by
  simp only [vel, h.self_of_nhds]
  exact (h.fun_comp (chartAt E (γ' t))).deriv_eq

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

























































end LorentzSpacetime

end SingularityLab.Geometry
