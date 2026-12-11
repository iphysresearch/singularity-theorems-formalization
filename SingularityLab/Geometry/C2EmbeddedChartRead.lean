import SingularityLab.Geometry.C2ChartNormalCompatibility

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Recenter the very same exact embedded chart at any point in its parameter domain. -/
def C2EmbeddedCarrierChart.recenter {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) {u : Fin d → ℝ}
    (hu : u ∈ C.parameterDomain) : C2EmbeddedCarrierChart Z σ u where
  parameterDomain := C.parameterDomain
  parameterOpen := C.parameterOpen
  base_mem := hu
  ambientDomain := C.ambientDomain
  ambientOpen := C.ambientOpen
  point_mem := by
    have h : σ u ∈ Z ∩ C.ambientDomain := by rw [← C.image_eq]; exact ⟨u, hu, rfl⟩
    exact h.2
  embedding := C.embedding
  image_eq := C.image_eq

/-- C² coordinate transfer for an actual surface (or another parameterized map), using
continuity into the manifold and the actual atlas transition. -/
theorem c2_contDiffAt_chart_read_change {σ : F → X} {u : F}
    (hc : ContinuousAt σ u) {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (hx : σ u ∈ e.source) (hx' : σ u ∈ e'.source)
    (hσ : ContDiffAt ℝ 2 (fun v => e (σ v)) u) :
    ContDiffAt ℝ 2 (fun v => e' (σ v)) u ∧
      fderiv ℝ (fun v => e' (σ v)) u =
        (trD e e' (σ u)).comp (fderiv ℝ (fun v => e (σ v)) u) := by
  have hτ : ContDiffAt ℝ 2 (transition e e') (e (σ u)) :=
    (transition_contDiffAt he he' (mem_transition_source hx hx')).of_le (by
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hevent : (fun v => transition e e' (e (σ v))) =ᶠ[𝓝 u]
      (fun v => e' (σ v)) := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hx)] with v hv
    exact transition_apply_chart hv
  refine ⟨(hτ.comp u hσ).congr_of_eventuallyEq hevent.symm, ?_⟩
  rw [← hevent.fderiv_eq]
  exact ((hτ.differentiableAt (by norm_num)).hasFDerivAt.comp u
    (hσ.differentiableAt (by norm_num)).hasFDerivAt).fderiv

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Actual normalized normal fibers of two regular parameterizations of one embedded carrier
agree in any one fixed atlas chart. Both tangent inclusions are proved from local inverses. -/
theorem c2ChartNormalFiber_eq_of_same_carrier {Z : Set X}
    {σ τ : (Fin 2 → ℝ) → X} {u v : Fin 2 → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u) (D : C2EmbeddedCarrierChart Z τ v)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hσ : ContDiffAt ℝ 2 (fun a => e (σ a)) u)
    (hτ : ContDiffAt ℝ 2 (fun a => e (τ a)) v)
    (hinjσ : Function.Injective (fderiv ℝ (fun a => e (σ a)) u))
    (hinjτ : Function.Injective (fderiv ℝ (fun a => e (τ a)) v))
    (hpoint : σ u = τ v) :
    S.c2ChartNormalFiber e he (σ u) (fderiv ℝ (fun a => e (σ a)) u) =
      S.c2ChartNormalFiber e he (τ v) (fderiv ℝ (fun a => e (τ a)) v) := by
  have h₁ := C.tangent_range_subset D e hσ hτ hinjσ hpoint
  have h₂ := D.tangent_range_subset C e hτ hσ hinjτ hpoint.symm
  ext n
  constructor
  · rintro ⟨hn, hnull, hnormal, hfuture⟩
    refine ⟨hn, hpoint ▸ hnull, ?_, hpoint ▸ hfuture⟩
    intro w
    obtain ⟨a, ha⟩ := h₁ w
    rw [ha, ← hpoint]
    exact hnormal a
  · rintro ⟨hn, hnull, hnormal, hfuture⟩
    refine ⟨hn, hpoint.symm ▸ hnull, ?_, hpoint.symm ▸ hfuture⟩
    intro w
    obtain ⟨a, ha⟩ := h₂ w
    rw [ha, hpoint]
    exact hnormal a

/-- Simultaneous change of actual embedded surface parameters and ambient atlas chart.
This transports the full unordered unit normal fiber, allowing the two rays to interchange. -/
theorem c2ChartNormalFiber_transport_of_same_carrier {Z : Set X}
    {σ τ : (Fin 2 → ℝ) → X} {u v : Fin 2 → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u) (D : C2EmbeddedCarrierChart Z τ v)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (hx : σ u ∈ e.source) (hx' : σ u ∈ e'.source)
    (hσ : ContDiffAt ℝ 2 (fun a => e (σ a)) u)
    (hτ : ContDiffAt ℝ 2 (fun a => e' (τ a)) v)
    (hinjσ : Function.Injective (fderiv ℝ (fun a => e (σ a)) u))
    (hinjτ : Function.Injective (fderiv ℝ (fun a => e' (τ a)) v))
    (hpoint : σ u = τ v) :
    (c2UnitChartTransport e e' (σ u)) ''
        S.c2ChartNormalFiber e he (σ u) (fderiv ℝ (fun a => e (σ a)) u) =
      S.c2ChartNormalFiber e' he' (τ v) (fderiv ℝ (fun a => e' (τ a)) v) := by
  obtain ⟨hσ', hDσ⟩ := c2_contDiffAt_chart_read_change C.continuousAt_base
    he he' hx hx' hσ
  have hinjσ' : Function.Injective (fderiv ℝ (fun a => e' (σ a)) u) := by
    rw [hDσ]
    exact (trD_injective he he' hx hx').comp hinjσ
  rw [c2UnitChartTransport_image_normalFiber he he' hx hx', ← hDσ]
  exact c2ChartNormalFiber_eq_of_same_carrier C D he' hσ' hτ hinjσ' hinjτ hpoint

end LorentzSpacetimeC2
end SingularityLab.Geometry
