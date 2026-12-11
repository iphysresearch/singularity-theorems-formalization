import SingularityLab.Geometry.C2PushUp

/-!
# Actual C² futures and closure propagation

The set futures are literal existential images of the actual finite piecewise C¹ relations.
One future timelike chart line gives nearby chronological points on both sides of every point.
Mixed push-up then proves equality of the closures of the causal and chronological futures,
and forward invariance of that closure under actual causal connections.

No dimension-four, global causality, curvature or completeness premise is used. In particular,
forward invariance of a closure is not an assertion that the causal future itself is closed.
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

/-- An actual finite timelike connection is an actual causal connection. -/
theorem C2Chron.caus {x y : X} (h : S.C2Chron x y) : S.C2Caus x y := by
  obtain ⟨c, a, b, hc, hca, hcb, hcR⟩ := h
  exact Or.inr ⟨c, a, b, pw_timelike_causal hc, hca, hcb, hcR⟩

/-- Actual causal reachability includes its stated reflexive alternative. -/
theorem C2Caus.refl (x : X) : S.C2Caus x x := Or.inl rfl

private theorem c2TLPiece_chartLine {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p v : E} {a b : ℝ} (hab : a < b)
    (hmem : ∀ t ∈ Icc a b, p + t • v ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (p + t • v) v) :
    S.TLPiece (fun t => e.symm (p + t • v)) a b := by
  refine ⟨hab, ?_⟩
  intro t ht
  let c : ℝ → X := fun r => e.symm (p + r • v)
  have hlin : ContDiff ℝ 1 (fun r : ℝ => p + r • v) := by fun_prop
  have htarget := hmem t ht
  have hread : (fun r => e (c r)) =ᶠ[𝓝 t] (fun r => p + r • v) := by
    filter_upwards [hlin.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)] with r hr
    exact e.right_inv hr
  have hsrc : c t ∈ e.source := e.map_target htarget
  have hct : e (c t) = p + t • v := e.right_inv htarget
  have hc : ContinuousAt c t := (e.continuousAt_symm htarget).comp (f := fun r : ℝ => p + r • v)
    hlin.continuous.continuousAt
  have hc1 : ContDiffAt ℝ 1 (fun r => e (c r)) t :=
    hlin.contDiffAt.congr_of_eventuallyEq hread
  have hder : deriv (fun r => e (c r)) t = v := by
    rw [hread.deriv_eq]
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  have hdiff := curveDiffAt_of_c1 he hsrc hc hc1
  have hneg : S.gA c (vel c) (vel c) t < 0 := by
    rw [S.gA_vel_chart hdiff he hsrc, hder, hct]
    exact (hcone t ht).1
  have hv0 : vel (E := E) c t ≠ 0 := by
    intro hzero
    simp [gA, hzero] at hneg
  have htrans : trD (chartAt E (c t)) e (c t) (vel c t) = v :=
    (deriv_chart hdiff he hsrc).symm.trans hder
  refine ⟨hc, contDiffAt_pref_of_chart hc he hsrc hc1, hneg, ?_⟩
  apply (S.isFutureVecC2_iff_chart hneg.le hv0 he hsrc).2
  rw [htrans, hct]
  exact (hcone t ht).2

private theorem exists_c2TimelikeArc_near (x : X) (U : Set X) (hU : U ∈ 𝓝 x) :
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
    c2TLPiece_chartLine he (by linarith)
      (fun t ht => hD.1 (Metric.ball_subset_ball hroρ (hseg t ht).1))
      (fun t ht => hT _ (hseg t ht).1)
  exact ⟨c, h, hh, hzero, fun t ht => (hseg t ht).2,
    PWC2.piece c hpiece (fun _ _ => rfl)⟩

variable (S)

/-- Every neighbourhood contains a point in the actual chronological future. -/
theorem exists_c2Chron_near_future (x : X) :
    ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.C2Chron x y := by
  intro U hU
  obtain ⟨c, h, hh, hzero, hmem, hc⟩ := exists_c2TimelikeArc_near (S := S) x U hU
  refine ⟨c h, hmem h ⟨by linarith, le_rfl⟩, c, 0, h,
    hc.restrict (by linarith) hh le_rfl, hzero, rfl, fun _ _ => mem_univ _⟩

/-- Every neighbourhood contains a point in the actual chronological past. -/
theorem exists_c2Chron_near_past (x : X) :
    ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.C2Chron y x := by
  intro U hU
  obtain ⟨c, h, hh, hzero, hmem, hc⟩ := exists_c2TimelikeArc_near (S := S) x U hU
  refine ⟨c (-h), hmem (-h) ⟨le_rfl, by linarith⟩, c, -h, 0,
    hc.restrict le_rfl (by linarith) hh.le, rfl, hzero, fun _ _ => mem_univ _⟩

/-- The literal chronological future of a set, using actual finite timelike curves. -/
def C2IFut (A : Set X) : Set X := {y | ∃ x ∈ A, S.C2Chron x y}

/-- The literal causal future of a set, including the relation's reflexive alternative. -/
def C2JFut (A : Set X) : Set X := {y | ∃ x ∈ A, S.C2Caus x y}

theorem isOpen_c2IFut (A : Set X) : IsOpen (S.C2IFut A) := by
  have hEq : S.C2IFut A = ⋃ x ∈ A, {y | S.C2Chron x y} := by ext y; simp [C2IFut]
  rw [hEq]
  exact isOpen_biUnion fun x _ => S.isOpen_c2ChronFuture x

theorem subset_c2JFut (A : Set X) : A ⊆ S.C2JFut A :=
  fun x hx => ⟨x, hx, C2Caus.refl x⟩

theorem c2IFut_subset_c2JFut (A : Set X) : S.C2IFut A ⊆ S.C2JFut A :=
  fun _ ⟨x, hx, hxy⟩ => ⟨x, hx, hxy.caus⟩

/-- Nearby future points and mixed push-up approximate each actual causal future point. -/
theorem c2JFut_subset_closure_c2IFut (A : Set X) :
    S.C2JFut A ⊆ closure (S.C2IFut A) := by
  rintro y ⟨x, hx, hxy⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z, hzU, hyz⟩ := S.exists_c2Chron_near_future y U hU
  exact ⟨z, hzU, x, hx, hxy.trans_chron hyz⟩

theorem closure_c2JFut_eq_closure_c2IFut (A : Set X) :
    closure (S.C2JFut A) = closure (S.C2IFut A) := by
  apply le_antisymm
  · exact closure_minimal (S.c2JFut_subset_closure_c2IFut A) isClosed_closure
  · exact closure_mono (S.c2IFut_subset_c2JFut A)

/-- Agreement with the frozen whole-carrier future-horismos definition. -/
theorem c2EFut_eq_diff (A : Set X) : S.C2EFut A = S.C2JFut A \ S.C2IFut A := rfl

/-- A strict chronological successor of a point in the closure is in the timelike future. -/
theorem mem_c2IFut_of_closure_c2JFut_chron {A : Set X} {y z : X}
    (hy : y ∈ closure (S.C2JFut A)) (hyz : S.C2Chron y z) : z ∈ S.C2IFut A := by
  obtain ⟨y', hy'chron, a, ha, hay'⟩ :=
    mem_closure_iff_nhds.1 hy _ hyz.eventually_left
  exact ⟨a, ha, hay'.trans_chron hy'chron⟩

/-- The closure of a set's actual causal future is forward invariant under actual causality. -/
theorem mem_closure_c2JFut_of_caus {A : Set X} {y z : X}
    (hy : y ∈ closure (S.C2JFut A)) (hyz : S.C2Caus y z) :
    z ∈ closure (S.C2JFut A) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z', hz'U, hzz'⟩ := S.exists_c2Chron_near_future z U hU
  exact ⟨z', hz'U, S.c2IFut_subset_c2JFut A
    (S.mem_c2IFut_of_closure_c2JFut_chron hy (hyz.trans_chron hzz'))⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
