import SingularityLab.Geometry.C2ChronOpen

/-!
# Closed local causal relations for actual C² metrics

The local log relation has a closed graph when both endpoints are restricted to a closed set
inside its domain. Local comparison then gives a closed graph for actual causal connections
inside the outer chart ball, with endpoints in the inner chart ball. Limits of actual finite
piecewise C¹ causal segments in such a closed set therefore admit an outer-ball connection.

The output connection need not stay in the endpoint set. No global causal closedness or
causal convexity is asserted, and no smooth-source metric or global bridge is assumed.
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

/-- The closed log-cone relation has a closed graph on every closed subset of its domain. -/
theorem isClosed_logRel0 {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}
    (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {K : Set X} (hK : IsClosed K) (hKR : K ⊆ chartBallSet e x₀ r) :
    IsClosed {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧ S.logRel0 e he Φ q.1 q.2} := by
  have hF : ContinuousOn (fun q : X × X =>
      ((S.metric e he).g (e q.1) (Φ (e q.1) (e q.2)) (Φ (e q.1) (e q.2)),
       (S.metric e he).g (e q.1) (S.timeField e he (e q.1)) (Φ (e q.1) (e q.2))))
      (K ×ˢ K) := by
    intro q hq
    have hx := hKR hq.1
    have hy := hKR hq.2
    have hfirst : ContinuousAt (fun q : X × X => e q.1) q :=
      (e.continuousAt hx.1).comp continuousAt_fst
    have hsecond : ContinuousAt (fun q : X × X => e q.2) q :=
      (e.continuousAt hy.1).comp continuousAt_snd
    have hlog : ContinuousAt (fun q : X × X => Φ (e q.1) (e q.2)) q :=
      (contDiffAt_log hL hx.2 hy.2).continuousAt.comp
        (f := fun q : X × X => (e q.1, e q.2)) (x := q) (hfirst.prodMk hsecond)
    have hxt : e q.1 ∈ e.target := hD.1 (ball_r_sub hL hx.2)
    have hxU : e q.1 ∈ (S.metric e he).U := by rw [S.domain]; exact hxt
    have hg : ContinuousAt (fun q : X × X => (S.metric e he).g (e q.1)) q :=
      ((S.metric e he).contDiffAt_g hxU).continuousAt.comp
        (f := fun q : X × X => e q.1) (x := q) hfirst
    have hT : ContinuousAt (fun q : X × X => S.timeField e he (e q.1)) q :=
      ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hxt)).comp
        (f := fun q : X × X => e q.1) (x := q) hfirst
    exact (((hg.clm_apply hlog).clm_apply hlog).prodMk
      ((hg.clm_apply hT).clm_apply hlog)).continuousWithinAt
  have hclosed := hF.preimage_isClosed_of_isClosed (hK.prod hK)
    ((isClosed_Iic (a := (0 : ℝ))).prod (isClosed_Iic (a := (0 : ℝ))))
  convert hclosed using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Iic,
    logRel0, coneC0, logVec]
  tauto

/-- Closedness of actual outer-ball causal connections with endpoints in a closed inner set. -/
theorem isClosed_local_causIn {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri) :
    IsClosed {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) q.1 q.2} := by
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hclosed := isClosed_logRel0 (he := he) hD hL hK (hKU.trans hUR)
  have heq : {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧
        S.CausIn (chartBallSet e (e p) ro) q.1 q.2} =
      {q : X × X | q.1 ∈ K ∧ q.2 ∈ K ∧ S.logRel0 e he Φ q.1 q.2} := by
    ext q
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hy, ((hconn q.1 (hKU hx) q.2 (hKU hy)).2).2 hxy⟩
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨hx, hy, ((hconn q.1 (hKU hx) q.2 (hKU hy)).2).1 hxy⟩
  rw [heq]
  exact hclosed

/-- Filter limits of actual locally related endpoints are still locally causally connected. -/
theorem local_causIn_of_tendsto {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot] {u v : ι → X} {x y : X}
    (hu : Tendsto u F (𝓝 x)) (hv : Tendsto v F (𝓝 y))
    (h : ∀ᶠ i in F, u i ∈ K ∧ v i ∈ K ∧
      S.CausIn (chartBallSet e (e p) ro) (u i) (v i)) :
    x ∈ K ∧ y ∈ K ∧ S.CausIn (chartBallSet e (e p) ro) x y :=
  (isClosed_local_causIn hcmp hK hKU).mem_of_tendsto (hu.prodMk_nhds hv) h

/-- Actual finite piecewise causal segments in K yield an outer-ball connection of their
endpoint limits. Neither the limit connection's containment in K nor a global closed J⁺ is claimed. -/
theorem local_causIn_of_segment_tendsto
    {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {K : Set X} (hK : IsClosed K) (hKU : K ⊆ chartBallSet e (e p) ri)
    {ι : Type*} {F : Filter ι} [F.NeBot] {c : ι → ℝ → X} {a b : ι → ℝ} {x y : X}
    (hx : Tendsto (fun i => c i (a i)) F (𝓝 x))
    (hy : Tendsto (fun i => c i (b i)) F (𝓝 y))
    (hc : ∀ᶠ i in F, S.IsPWFutureCausalC2 (c i) (a i) (b i) ∧
      ∀ t ∈ Icc (a i) (b i), c i t ∈ K) :
    x ∈ K ∧ y ∈ K ∧ S.CausIn (chartBallSet e (e p) ro) x y := by
  have hUR : chartBallSet e (e p) ri ⊆ chartBallSet e (e p) ro := by
    rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
      hRO, hUO, hpU, hUR, hT, hlegal⟩
    exact hUR
  apply local_causIn_of_tendsto hcmp hK hKU hx hy
  filter_upwards [hc] with i hi
  have hab := hi.1.lt (fun _ _ _ hσ => hσ.1)
  refine ⟨hi.2 (a i) ⟨le_rfl, hab.le⟩, hi.2 (b i) ⟨hab.le, le_rfl⟩, Or.inr ?_⟩
  exact ⟨c i, a i, b i, hi.1, rfl, rfl, fun t ht => hUR (hKU (hi.2 t ht))⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
