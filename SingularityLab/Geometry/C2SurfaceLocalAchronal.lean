import SingularityLab.Geometry.C2SpacelikeLog
import SingularityLab.Geometry.C2TrappedReduce
import SingularityLab.Geometry.C2CompactHorismos
import SingularityLab.Geometry.C2EmbeddedCarrierShrink

/-! Actual same-carrier local achronality from actual strong
causality, C¹ log positivity and the proved embedded-carrier restriction. The resulting trapped
inner source has its own compact EFut equality proof. Strong causality remains an explicit
hypothesis here, to be derived separately from the frozen HP causal hypotheses. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec SG32Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_localAchronal_embedded_surface {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hsc : S.C2StronglyCausalAt (σ u₀)) :
    ∃ O ∈ 𝓝 (σ u₀), S.C2IsAchronal (Z ∩ O) := by
  classical
  let p := σ u₀
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  let M := S.metric e he
  let φ := surfRead (E := E) σ u₀
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hp
  rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hro : 0 < ro := hri.trans_le hriro
  have hx₀ : e p ∈ Metric.ball (e p) ro := Metric.mem_ball_self hro
  have hgc : ContinuousAt M.g (e p) :=
    (M.contDiffAt_g (S.metric_mem_U he hp)).continuousAt
  have hlogc : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (e p, e p) :=
    hL.2.2.2.2.1.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hx₀, hx₀⟩)
  have hlogd := (hL.2.2.2.2.2.2.2 _ hx₀).1
  have hsp : ∀ w : Fin d → ℝ, w ≠ 0 →
      0 < M.g (e p) (fderiv ℝ φ u₀ w) (fderiv ℝ φ u₀ w) := hσ.2.2.2.1
  obtain ⟨r, hr, hrP, hball, hpos⟩ := c2_spacelike_two_point_log hro hgc hlogc hlogd
    (fun x hx => log_self hL hx) C.parameterOpen
    (hσ.2.1.of_le (by norm_num)) C.base_mem (show φ u₀ = e p from rfl) hsp
  have hW : {u | σ u ∈ e.source} ∩ Metric.ball u₀ r ∈ 𝓝 u₀ :=
    inter_mem hσ.1 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  obtain ⟨δ, hδ, hδsub, O, hOo, hpO, hOeq⟩ := C.exists_closedBall_restriction hW
  obtain ⟨V, hV, hVsub, hVc⟩ := hsc (chartBallSet e (e p) ro) (hRO.mem_nhds (hUR hpU))
  refine ⟨V ∩ O ∩ chartBallSet e (e p) ri,
    inter_mem (inter_mem hV (hOo.mem_nhds hpO)) (hUO.mem_nhds hpU), ?_⟩
  intro z₁ hz₁ z₂ hz₂ hchr
  have hz₁O : z₁ ∈ σ '' Metric.ball u₀ δ := by rw [hOeq]; exact ⟨hz₁.1, hz₁.2.1.2⟩
  have hz₂O : z₂ ∈ σ '' Metric.ball u₀ δ := by rw [hOeq]; exact ⟨hz₂.1, hz₂.2.1.2⟩
  obtain ⟨u₁, hu₁, hu₁z⟩ := hz₁O
  obtain ⟨u₂, hu₂, hu₂z⟩ := hz₂O
  have hu₁r := (hδsub (Metric.ball_subset_closedBall hu₁)).2.2
  have hu₂r := (hδsub (Metric.ball_subset_closedBall hu₂)).2.2
  obtain ⟨c, a, b, hc, hca, hcb, _⟩ := hchr
  have hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro :=
    hVc c a b ⟨(hc.lt (fun _ _ _ h => h.1)).le, pw_timelike_causal hc⟩
      (by rw [hca]; exact hz₁.2.1.1) (by rw [hcb]; exact hz₂.2.1.1)
  have hconnect : LocalConnectProps S e he (e p) ro ri Φ := hcmp.2.2.2.2.2.2.2.1
  have hrel := ((hconnect z₁ hz₁.2.2 z₂ hz₂.2.2).1.mpr
    ⟨c, a, b, hc, hca, hcb, hcR⟩).1
  change M.g (e z₁) (Φ (e z₁) (e z₂)) (Φ (e z₁) (e z₂)) < 0 at hrel
  rw [← hu₁z, ← hu₂z] at hrel
  change M.g (φ u₁) (Φ (φ u₁) (φ u₂)) (Φ (φ u₁) (φ u₂)) < 0 at hrel
  by_cases hu : u₁ = u₂
  · rw [hu, log_self hL (hball u₂ hu₂r)] at hrel
    simpa using hrel
  · exact (not_lt_of_gt (hpos u₁ hu₁r u₂ hu₂r hu)) hrel

theorem C2EmbeddedFutureTrappedSurface.isLocallyAchronal_of_stronglyCausal
    (D : C2EmbeddedFutureTrappedSurface S) (hsc : S.C2StronglyCausal) :
    S.C2IsLocallyAchronal D.carrier := by
  intro p hp
  obtain ⟨P, hP, ⟨C⟩⟩ := D.local_trapped p hp
  simpa only [hP] using c2_localAchronal_embedded_surface C P.plus_normal (hsc (P.σ P.u₀))

theorem C2EmbeddedFutureTrappedSurface.isFutureTrapped_inner_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete)
    (hsc : S.C2StronglyCausal) :
    S.C2IsFutureTrapped (D.carrier \ S.C2IFut D.carrier) :=
  c2_isFutureTrapped_inner D.compact (D.isLocallyAchronal_of_stronglyCausal hsc)
    D.nonempty (D.isCompact_c2EFut_of_complete hdim hRic hcomplete)

end LorentzSpacetimeC2
end SingularityLab.Geometry
