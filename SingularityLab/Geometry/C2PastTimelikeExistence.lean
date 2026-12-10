import SingularityLab.Geometry.C2CausalHorizonBase
import SingularityLab.Geometry.C2UniformChartBall

/-!
Actual past-inextendible timelike curves through every point.
The local segment is proved from the actual C² metric and its existing LocalComparisonAt.
An infinite chain of actual chart-sphere exits is concatenated in the ORIGINAL finite PW
class. Absence of a past endpoint is proved by locally uniform exit neighbourhoods.
No existence, global causal, completeness or limit-curve provider is assumed.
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

/- Public actual-C² copy of the private chart-line proof in C2CausalSets. -/
theorem c2TLPiece_chartLine_actual {e : OpenPartialHomeomorph X E}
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

/-- The existing actual comparison time vector gives a timelike past exit from
an actual chart ball. Its whole finite segment remains in the actual closed ball. -/
theorem C2LocalChart.exists_timelike_exit_line {p : X} (L : S.C2LocalChart p)
    {r : ℝ} (hr : 0 < r) (hrri : r < L.ri) {y : X} (hy : y ∈ L.OB r) :
    ∃ y' ∈ L.SB r, ∃ κ : ℝ → X,
      S.IsPWFutureTimelikeC2 κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y ∧
      ∀ t ∈ Icc (-1 : ℝ) 0, κ t ∈ L.CB r := by
  classical
  have hdata := L.hcmp.1
  rcases hdata with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  let T : E := S.timeField L.e L.he (L.e p)
  have hro : 0 < L.ro := hri.trans_le hriro
  have hTc : S.coneT L.e L.he (L.e p) T :=
    hT (L.e p) (Metric.mem_ball_self hro)
  have hTne : T ≠ 0 := by
    intro hz
    have hg := hTc.1
    rw [hz] at hg
    simp at hg
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hTne
  let f : ℝ → ℝ := fun s => dist (L.e y - s • T) (L.e p)
  have hfc : Continuous f := by fun_prop
  have hf0 : f 0 < r := by simpa [f] using hy.2
  let A : Set ℝ := {s | 0 ≤ s ∧ r ≤ f s}
  have hAc : IsClosed A := isClosed_Ici.inter (isClosed_le continuous_const hfc)
  let s₀ : ℝ := (r + dist (L.e y) (L.e p)) / ‖T‖
  have hs₀ : s₀ ∈ A := by
    have hpos : 0 ≤ s₀ := div_nonneg (by positivity) hTn.le
    refine ⟨hpos, ?_⟩
    have hn : ‖s₀ • T‖ = r + dist (L.e y) (L.e p) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, div_mul_cancel₀ _ hTn.ne']
    have hrev := norm_sub_norm_le (s₀ • T) (L.e y - L.e p)
    simp only [f, dist_eq_norm] at hrev hn ⊢
    have heq : L.e y - s₀ • T - L.e p = -(s₀ • T - (L.e y - L.e p)) := by abel
    rw [heq, norm_neg]
    linarith
  have hAb : BddBelow A := ⟨0, fun s hs => hs.1⟩
  let s₁ : ℝ := sInf A
  have hs₁A : s₁ ∈ A := hAc.csInf_mem ⟨s₀, hs₀⟩ hAb
  have hs₁pos : 0 < s₁ := lt_of_le_of_ne hs₁A.1 fun h => by
    have hf := hs₁A.2
    rw [← h] at hf
    linarith
  have hbefore : ∀ s ∈ Ico 0 s₁, f s < r := by
    intro s hs
    by_contra h
    push Not at h
    exact absurd (csInf_le hAb ⟨hs.1, h⟩) (not_le.2 hs.2)
  have hfs₁ : f s₁ = r := by
    refine le_antisymm ?_ hs₁A.2
    by_contra h
    push Not at h
    have hev : ∀ᶠ s in 𝓝 s₁, r < f s :=
      hfc.continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    have hm := hδs (y := max 0 (s₁ - δ / 2)) (by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right 0 (s₁ - δ / 2)]
      · rcases le_total 0 (s₁ - δ / 2) with h' | h'
        · rw [max_eq_right h']; linarith
        · rw [max_eq_left h']; linarith)
    have hb := hbefore (max 0 (s₁ - δ / 2))
      ⟨le_max_left _ _, max_lt hs₁pos (by linarith)⟩
    linarith
  have hle : ∀ s ∈ Icc 0 s₁, f s ≤ r := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h, hfs₁]
    · exact (hbefore s ⟨hs.1, h⟩).le
  have hpt : ∀ t ∈ Icc (-s₁) 0,
      L.e y + t • T ∈ Metric.closedBall (L.e p) r := by
    intro t ht
    have heq : L.e y + t • T = L.e y - (-t) • T := by simp
    rw [heq, Metric.mem_closedBall]
    exact hle (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hline : S.TLPiece (fun t : ℝ => L.e.symm (L.e y + t • T)) (-s₁) 0 :=
    c2TLPiece_chartLine_actual L.he (by linarith)
      (fun t ht => C2ChartBall.closedBall_sub_target L.hcmp hrri (hpt t ht))
      (fun t ht => hT _
        (Metric.closedBall_subset_ball (hrri.trans_le hriro) (hpt t ht)))
  have hscaled := hline.comp_affine (l := s₁) (m := 0) hs₁pos
  have hleft : (-s₁ - 0) / s₁ = (-1 : ℝ) := by
    rw [sub_zero, neg_div, div_self hs₁pos.ne']
  have hright : ((0 : ℝ) - 0) / s₁ = 0 := by simp
  rw [hleft, hright] at hscaled
  let κ : ℝ → X := fun t => L.e.symm (L.e y + (s₁ * t + 0) • T)
  have hκ : S.IsPWFutureTimelikeC2 κ (-1) 0 :=
    PWC2.piece κ hscaled (fun _ _ => rfl)
  let z : E := L.e y - s₁ • T
  have hz : z ∈ Metric.sphere (L.e p) r := by
    rw [Metric.mem_sphere]
    exact hfs₁
  refine ⟨L.e.symm z, ⟨z, hz, rfl⟩, κ, hκ, ?_, ?_, ?_⟩
  · simp [κ, z, sub_eq_add_neg]
  · simpa [κ] using L.e.left_inv hy.1
  · intro t ht
    have hst : s₁ * t + 0 ∈ Icc (-s₁) 0 := by
      constructor
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    exact ⟨_, hpt _ hst, rfl⟩

theorem c2PastTimelikeRay_of_pieces (κ : ℕ → ℝ → X)
    (hκ : ∀ n : ℕ, S.IsPWFutureTimelikeC2 (κ n) (-((n : ℝ) + 1)) (-(n : ℝ)))
    (hmatch : ∀ n : ℕ, κ (n + 1) (-((n : ℝ) + 1)) = κ n (-((n : ℝ) + 1))) :
    (∀ n : ℕ,
      EqOn (fun t => κ ⌊-t⌋₊ t) (κ n) (Icc (-((n : ℝ) + 1)) (-(n : ℝ)))) ∧
      S.C2PastTimelikeRay (fun t => κ ⌊-t⌋₊ t) := by
  have heq : ∀ n : ℕ,
      EqOn (fun t => κ ⌊-t⌋₊ t) (κ n) (Icc (-((n : ℝ) + 1)) (-(n : ℝ))) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      have hfl : ⌊-(-((n : ℝ) + 1))⌋₊ = n + 1 := by
        rw [Nat.floor_eq_iff (by rw [neg_neg]; positivity)]
        push_cast
        constructor <;> linarith
      simp only [hfl]
      exact hmatch n
    · have hfl : ⌊-t⌋₊ = n := by
        rw [Nat.floor_eq_iff (by linarith [ht.2])]
        constructor <;> linarith [ht.2]
      simp only [hfl]
  refine ⟨heq, ?_⟩
  have hpiece : ∀ n : ℕ,
      S.IsPWFutureTimelikeC2 (fun t => κ ⌊-t⌋₊ t) (-((n : ℝ) + 1)) (-(n : ℝ)) := by
    intro n
    exact PWC2.congr (fun {_ _ _} hσ => hσ.1) (hκ n)
      (fun t ht => (heq n ht).symm)
  have hn : ∀ n : ℕ,
      S.IsPWFutureTimelikeC2 (fun t => κ ⌊-t⌋₊ t) (-((n : ℝ) + 1)) 0 := by
    intro n
    induction n with
    | zero => simpa using hpiece 0
    | succ n ih =>
      have h1 := hpiece (n + 1)
      push_cast at h1 ⊢
      exact PWC2.trans h1 ih
  intro a ha
  obtain ⟨n, hna⟩ := exists_nat_gt (-a)
  exact (hn n).restrict (by linarith) ha le_rfl

/-- Every actual C² point is the endpoint of an actual past-inextendible
future timelike ray. Every negative compact suffix uses the original finite PW class. -/
theorem exists_c2PastInextTimelike (S : LorentzSpacetimeC2 E X) (x : X) :
    ∃ c : ℝ → X, S.C2IsPastInextTimelike c ∧ c 0 = x := by
  classical
  obtain ⟨q, L, r, hL, hW⟩ := S.exists_uniform_charts
  have hstep : ∀ y : X, ∃ y' : X, y' ∉ (L y).OB (r y) ∧ ∃ κ : ℝ → X,
      S.IsPWFutureTimelikeC2 κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y := by
    intro y
    obtain ⟨y', hy', κ, hκ, hκa, hκb, _⟩ :=
      (L y).exists_timelike_exit_line (hL y).1 (hL y).2.1 (hL y).2.2
    exact ⟨y', (L y).not_mem_OB_of_SB (hL y).2.1 hy', κ, hκ, hκa, hκb⟩
  choose nx hnx κ hκ hκa hκb using hstep
  let v : ℕ → X := fun n => nx^[n] x
  let σ : ℕ → ℝ → X := fun n t => κ (v n) (t + n)
  have hσ : ∀ n : ℕ,
      S.IsPWFutureTimelikeC2 (σ n) (-((n : ℝ) + 1)) (-(n : ℝ)) := by
    intro n
    have h := (hκ (v n)).comp_affine (l := 1) (m := (n : ℝ)) one_pos
    have ha : ((-1 : ℝ) - n) / 1 = -((n : ℝ) + 1) := by ring
    have hb : ((0 : ℝ) - n) / 1 = -(n : ℝ) := by ring
    rw [ha, hb] at h
    simpa only [one_mul] using h
  have hmatch : ∀ n : ℕ,
      σ (n + 1) (-((n : ℝ) + 1)) = σ n (-((n : ℝ) + 1)) := by
    intro n
    simp only [σ]
    rw [show -((n : ℝ) + 1) + ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
      show -((n : ℝ) + 1) + (n : ℝ) = -1 by ring, hκb, hκa]
    simp only [v, Function.iterate_succ_apply']
  obtain ⟨heq, hray⟩ := c2PastTimelikeRay_of_pieces σ hσ hmatch
  let c : ℝ → X := fun t => σ ⌊-t⌋₊ t
  have hcvertex : ∀ n : ℕ, c (-(n : ℝ)) = v n := by
    intro n
    calc
      c (-(n : ℝ)) = σ n (-(n : ℝ)) := heq n ⟨by linarith, le_rfl⟩
      _ = v n := by simp [σ, hκb]
  have hno : ¬ ∃ p, Tendsto v atTop (𝓝 p) := by
    apply not_tendsto_of_locally_uniform_exits hW
    intro n
    have hv : v (n + 1) = nx (v n) := by
      simp only [v, Function.iterate_succ_apply']
    rw [hv]
    exact hnx (v n)
  refine ⟨c, ⟨hray, ?_⟩, ?_⟩
  · rintro ⟨p, hp⟩
    have hnat : Tendsto (fun n : ℕ => c (-(n : ℝ))) atTop (𝓝 p) :=
      hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact hno ⟨p, hnat.congr hcvertex⟩
  · have hzero := hcvertex 0
    simpa [v] using hzero

/-- The actual existence theorem makes DPlusT nonvacuous: it lies in the actual
causal future of its source. No chronology or strong causality hypothesis is needed. -/
theorem c2DPlusT_subset_c2JFut (B : Set X) : S.C2DPlusT B ⊆ S.C2JFut B := by
  intro x hx
  obtain ⟨c, hc, hc0⟩ := S.exists_c2PastInextTimelike x
  obtain ⟨t, ht, htB⟩ := hx c hc hc0
  refine ⟨c t, htB, ?_⟩
  rw [← hc0]
  exact hc.1.causal.caus ht le_rfl

end LorentzSpacetimeC2
end SingularityLab.Geometry
