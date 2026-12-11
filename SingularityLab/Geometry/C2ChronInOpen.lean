import SingularityLab.Geometry.C2EndpointLength
import SingularityLab.Geometry.C2CausalRelations

/-!
Actual endpoint openness and nearby timelike arcs
INSIDE ANY OPEN G. Existing exact-endpoint PW perturbations preserve the entire
image inside G. These actual lemmas introduce no smooth/class dictionary field.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Endpoint perturbations supplied by the proved EndpointLength theorem remain
inside G because its extra endpoint neighborhood is chosen to be G itself. -/
theorem ChronIn.eventually_right_in {G : Set X} (hG : IsOpen G) {x y : X}
    (hxy : S.ChronIn G x y) : ∀ᶠ y' in 𝓝 y, S.ChronIn G x y' := by
  obtain ⟨c, a, b, hc, hca, hcb, him⟩ := hxy
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have hW : G ∈ 𝓝 (c b) := hG.mem_nhds (him b ⟨hab.le, le_rfl⟩)
  obtain ⟨V, hV, hVc⟩ := exists_c2_end_nbhd_in hc (by norm_num : (0 : ℝ) < 1) hW
  rw [hcb] at hV
  filter_upwards [hV] with y' hy'
  obtain ⟨c', hc', hstart, hstop, hlen, hImage⟩ := hVc y' hy'
  refine ⟨c', a, b, hc', hstart.trans hca, hstop, ?_⟩
  intro t ht
  rcases hImage t ht with h | h
  · obtain ⟨s, hs, hcs⟩ := h
    rw [← hcs]
    exact him s hs
  · exact h

theorem ChronIn.eventually_left_in {G : Set X} (hG : IsOpen G) {x y : X}
    (hxy : S.ChronIn G x y) : ∀ᶠ x' in 𝓝 x, S.ChronIn G x' y := by
  obtain ⟨c, a, b, hc, hca, hcb, him⟩ := hxy
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have hW : G ∈ 𝓝 (c a) := hG.mem_nhds (him a ⟨le_rfl, hab.le⟩)
  obtain ⟨V, hV, hVc⟩ := exists_c2_start_nbhd_in hc (by norm_num : (0 : ℝ) < 1) hW
  rw [hca] at hV
  filter_upwards [hV] with x' hx'
  obtain ⟨c', hc', hstart, hstop, hlen, hImage⟩ := hVc x' hx'
  refine ⟨c', a, b, hc', hstart, hstop.trans hcb, ?_⟩
  intro t ht
  rcases hImage t ht with h | h
  · obtain ⟨s, hs, hcs⟩ := h
    rw [← hcs]
    exact him s hs
  · exact h

theorem isOpen_chronInFuture {G : Set X} (hG : IsOpen G) (x : X) :
    IsOpen {y | S.ChronIn G x y} :=
  isOpen_iff_mem_nhds.mpr (fun y hy => hy.eventually_right_in hG)

theorem isOpen_chronInPast {G : Set X} (hG : IsOpen G) (y : X) :
    IsOpen {x | S.ChronIn G x y} :=
  isOpen_iff_mem_nhds.mpr (fun x hx => hx.eventually_left_in hG)

theorem c2_exists_timelikeArc_in_nhds (x : X) (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ (c : ℝ → X) (h : ℝ), 0 < h ∧ c 0 = x ∧
      (∀ t ∈ Icc (-h) h, c t ∈ U) ∧ S.IsPWFutureTimelikeC2 c (-h) h := by
  let e := chartAt E x
  have he : e ∈ atlas E X := chart_mem_atlas E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hxt : e x ∈ e.target := e.map_source hx
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hx
  rcases hcmp.1 with
    ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hro : 0 < ro := hri.trans_le hriro
  let T₀ := S.timeField e he (e x)
  let c : ℝ → X := fun t => e.symm (e x + t • T₀)
  have hlin : Continuous (fun t : ℝ => e x + t • T₀) := by fun_prop
  have hzero : c 0 = x := by simpa only [c, zero_smul, add_zero] using e.left_inv hx
  have hc0 : ContinuousAt c 0 := by
    have hs : ContinuousAt e.symm (e x + (0 : ℝ) • T₀) := by
      simpa only [zero_smul, add_zero] using e.continuousAt_symm hxt
    exact hs.comp (f := fun t : ℝ => e x + t • T₀) hlin.continuousAt
  have hevR : ∀ᶠ t in 𝓝 (0 : ℝ), e x + t • T₀ ∈ Metric.ball (e x) ro :=
    hlin.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hro))
  have hevU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc0.preimage_mem_nhds (by rw [hzero]; exact hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hevR.and hevU)
  let h := δ / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have hseg : ∀ t ∈ Icc (-h) h,
      e x + t • T₀ ∈ Metric.ball (e x) ro ∧ c t ∈ U := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero, abs_lt]
    dsimp [h] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hpiece : S.TLPiece c (-h) h :=
    c2TLPiece_chartLine_actual he (by linarith)
      (fun t ht => hD.1 (Metric.ball_subset_ball hroρ (hseg t ht).1))
      (fun t ht => hT _ (hseg t ht).1)
  exact ⟨c, h, hh, hzero, fun t ht => (hseg t ht).2,
    PWC2.piece c hpiece (fun _ _ => rfl)⟩


/-- A nearby past endpoint in A, with the WHOLE real timelike connector in G. -/
theorem c2_exists_past_chronIn_near {G A : Set X} {x : X}
    (hG : IsOpen G) (hxG : x ∈ G) (hA : A ∈ 𝓝 x) :
    ∃ y ∈ A, S.ChronIn G y x := by
  obtain ⟨c, h, hh, hzero, hmem, hc⟩ := c2_exists_timelikeArc_in_nhds (S := S) x
    (A ∩ G) (Filter.inter_mem hA (hG.mem_nhds hxG))
  refine ⟨c (-h), (hmem (-h) ⟨le_rfl, by linarith⟩).1,
    c, -h, 0, hc.restrict le_rfl (by linarith) hh.le, rfl, hzero, ?_⟩
  intro t ht
  exact (hmem t ⟨ht.1, ht.2.trans hh.le⟩).2

end LorentzSpacetimeC2
end SingularityLab.Geometry
