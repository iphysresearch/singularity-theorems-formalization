import SingularityLab.Geometry.C2ExpansionFrameInvariant

/-! Actual expansion readings on overlapping regular charts of the same embedded carrier. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology Matrix ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Expansion is independent of the actual regular parameterization of the same carrier,
in a fixed genuine ambient chart. The transition and its invertible derivative are proved. -/
theorem surfaceExpansionRead_same_carrier {Z : Set X}
    {σ τ : (Fin 2 → ℝ) → X} {u v : Fin 2 → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u) (D : C2EmbeddedCarrierChart Z τ v)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hσ : ContDiffAt ℝ 2 (fun a => e (σ a)) u)
    (hτ : ContDiffAt ℝ 2 (fun a => e (τ a)) v)
    (hinjσ : Function.Injective (fderiv ℝ (fun a => e (σ a)) u))
    (hinjτ : Function.Injective (fderiv ℝ (fun a => e (τ a)) v))
    (hpoint : σ u = τ v) (n : E)
    (hn : ∀ w, (S.metric e he).g (e (σ u)) n (fderiv ℝ (fun a => e (σ a)) u w) = 0) :
    (S.metric e he).surfaceExpansionRead (fun a => e (σ a)) c2StandardFrame u n =
      (S.metric e he).surfaceExpansionRead (fun a => e (τ a)) c2StandardFrame v n := by
  obtain ⟨f, hf, hbase, heq⟩ := C.exists_contDiff_transition D e hσ hτ hinjσ hpoint
  have hσf : ContDiffAt ℝ 2 (fun a => e (σ a)) (f v) := by rwa [hbase]
  have hread : ((fun a => e (σ a)) ∘ f) =ᶠ[𝓝 v] (fun a => e (τ a)) :=
    heq.mono fun a ha => congrArg e ha
  have hder : fderiv ℝ (fun a => e (τ a)) v =
      (fderiv ℝ (fun a => e (σ a)) u).comp (fderiv ℝ f v) := by
    rw [← hread.fderiv_eq,
      _root_.fderiv_comp v (hσf.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)), hbase]
  have hinjf : Function.Injective (fderiv ℝ f v) := by
    intro a b hab
    apply hinjτ
    rw [hder]
    exact congrArg (fderiv ℝ (fun a => e (σ a)) u) hab
  have hnf : ∀ w, (S.metric e he).g (e (σ (f v))) n
      (fderiv ℝ (fun a => e (σ a)) (f v) w) = 0 := by rwa [hbase]
  calc
    (S.metric e he).surfaceExpansionRead (fun a => e (σ a)) c2StandardFrame u n =
        (S.metric e he).surfaceExpansionRead ((fun a => e (σ a)) ∘ f) c2StandardFrame v n := by
      rw [(S.metric e he).surfaceExpansionRead_reparam hσf hf hinjf n hnf, hbase]
    _ = _ := (S.metric e he).surfaceExpansionRead_congr hread c2StandardFrame n

/-- Read an actual parameterization directly in a second ambient chart. This incorporates
the genuine chart-read germ as well as the actual Γ-transition cancellation. -/
theorem surfaceExpansionRead_chart_read {σ : (Fin 2 → ℝ) → X} {u : Fin 2 → ℝ}
    (hc : ContinuousAt σ u) {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (hx : σ u ∈ e.source) (hx' : σ u ∈ e'.source)
    (hσ : ContDiffAt ℝ 2 (fun a => e (σ a)) u) (n : E) :
    (S.metric e' he').surfaceExpansionRead (fun a => e' (σ a)) c2StandardFrame u
        (trD e e' (σ u) n) =
      (S.metric e he).surfaceExpansionRead (fun a => e (σ a)) c2StandardFrame u n := by
  have hread : (transition e e') ∘ (fun a => e (σ a)) =ᶠ[𝓝 u]
      (fun a => e' (σ a)) := by
    filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds hx)] with a ha
    exact transition_apply_chart ha
  rw [← (S.metric e' he').surfaceExpansionRead_congr hread c2StandardFrame _]
  exact S.surfaceExpansionRead_chart he he' hσ (mem_transition_source hx hx') c2StandardFrame n

/-- Full ambient-chart and embedded-parameter compatibility of actual expansion. The normal
is transported by the actual tangent derivative, with the global affine scale preserved. -/
theorem surfaceExpansionRead_transport_same_carrier {Z : Set X}
    {σ τ : (Fin 2 → ℝ) → X} {u v : Fin 2 → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u) (D : C2EmbeddedCarrierChart Z τ v)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (hx : σ u ∈ e.source) (hx' : σ u ∈ e'.source)
    (hσ : ContDiffAt ℝ 2 (fun a => e (σ a)) u)
    (hτ : ContDiffAt ℝ 2 (fun a => e' (τ a)) v)
    (hinjσ : Function.Injective (fderiv ℝ (fun a => e (σ a)) u))
    (hinjτ : Function.Injective (fderiv ℝ (fun a => e' (τ a)) v))
    (hpoint : σ u = τ v) (n : E)
    (hn : ∀ w, (S.metric e he).g (e (σ u)) n (fderiv ℝ (fun a => e (σ a)) u w) = 0) :
    (S.metric e' he').surfaceExpansionRead (fun a => e' (τ a)) c2StandardFrame v
        (trD e e' (σ u) n) =
      (S.metric e he).surfaceExpansionRead (fun a => e (σ a)) c2StandardFrame u n := by
  obtain ⟨hσ', hDσ⟩ := c2_contDiffAt_chart_read_change C.continuousAt_base he he' hx hx' hσ
  have hinjσ' : Function.Injective (fderiv ℝ (fun a => e' (σ a)) u) := by
    rw [hDσ]
    exact (trD_injective he he' hx hx').comp hinjσ
  have hn' : ∀ w, (S.metric e' he').g (e' (σ u)) (trD e e' (σ u) n)
      (fderiv ℝ (fun a => e' (σ a)) u w) = 0 := by
    intro w
    rw [hDσ]
    change (S.metric e' he').g (e' (σ u)) (trD e e' (σ u) n)
      (trD e e' (σ u) (fderiv ℝ (fun a => e (σ a)) u w)) = 0
    rw [← S.g_trD he he' hx hx', hn w]
  rw [← S.surfaceExpansionRead_same_carrier C D he' hσ' hτ hinjσ' hinjτ hpoint _ hn']
  exact S.surfaceExpansionRead_chart_read C.continuousAt_base he he' hx hx' hσ n

end LorentzSpacetimeC2
end SingularityLab.Geometry
