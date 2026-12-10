import SingularityLab.Geometry.C2TimelikeRayAlgebra

/-! Genuine following timelike ray in the ORIGINAL actual PW
class. Its NoPastEnd is proved by actual SC compact-escape applied to actual causal vertices,
not supplied as a field. Full every-point following relation is proved. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_exists_following (hsc : S.C2StronglyCausal) {c : ℝ → X}
    (hc : S.C2IsPastInextCausal c) {d : X} (hd : S.C2Chron (c 0) d) :
    ∃ c' : ℝ → X, S.C2IsPastInextTimelike c' ∧ c' 0 = d ∧
      ∀ s ≤ 0, ∃ t ≤ 0, S.C2Chron (c t) (c' s) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hstep : ∀ (k : ℕ) (w : X), ∃ w' : X, S.C2Chron (c (-(k : ℝ))) w →
      S.C2Chron (c (-((k : ℝ) + 1))) w' ∧ S.C2Chron w' w ∧
        dist w' (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := by
    intro k w
    by_cases hw : S.C2Chron (c (-(k : ℝ))) w
    · have hcaus : S.C2Caus (c (-((k : ℝ) + 1))) (c (-(k : ℝ))) :=
        hc.1.caus (by linarith) (by simp)
      have h1 : S.C2Chron (c (-((k : ℝ) + 1))) w := hcaus.trans_chron hw
      have hU : {u | S.C2Chron u w} ∩ Metric.ball (c (-((k : ℝ) + 1))) (1 / ((k : ℝ) + 2)) ∈
          𝓝 (c (-((k : ℝ) + 1))) :=
        Filter.inter_mem ((S.isOpen_c2ChronPast w).mem_nhds h1)
          (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨w', hw'U, hw'⟩ := S.exists_c2Chron_near_future _ _ hU
      exact ⟨w', fun _ => ⟨hw', hw'U.1, hw'U.2⟩⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose F hF using hstep
  set w : ℕ → X := fun k => Nat.rec d (fun k w => F k w) k
  have hw0 : w 0 = d := rfl
  have hwsucc : ∀ k, w (k + 1) = F k (w k) := fun k => rfl
  have hinv : ∀ k : ℕ, S.C2Chron (c (-(k : ℝ))) (w k) := by
    intro k
    induction k with
    | zero => simpa [hw0] using hd
    | succ k ih =>
      rw [hwsucc]; have := (hF k (w k) ih).1; push_cast; exact this
  have hrel : ∀ k : ℕ, S.C2Chron (w (k + 1)) (w k) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.1
  have hdist : ∀ k : ℕ, dist (w (k + 1)) (c (-((k : ℝ) + 1))) < 1 / ((k : ℝ) + 2) := fun k => by
    rw [hwsucc]; exact (hF k (w k) (hinv k)).2.2
  have hpiece : ∀ k : ℕ, ∃ κ : ℝ → X, S.IsPWFutureTimelikeC2 κ (-((k : ℝ) + 1)) (-(k : ℝ)) ∧
      κ (-((k : ℝ) + 1)) = w (k + 1) ∧ κ (-(k : ℝ)) = w k := by
    intro k
    obtain ⟨κ, a, b, hκ, ha, hb, _⟩ := hrel k
    obtain ⟨κ', hκ', h1, h2⟩ := hκ.reparam (show -((k : ℝ) + 1) < -(k : ℝ) by linarith)
    exact ⟨κ', hκ', h1.trans ha, h2.trans hb⟩
  choose κ hκ hκa hκb using hpiece
  have hmatch : ∀ k : ℕ, κ (k + 1) (-((k : ℝ) + 1)) = κ k (-((k : ℝ) + 1)) := fun k => by
    have := hκb (k + 1); push_cast at this; rw [this, hκa]
  obtain ⟨heq, hray⟩ := c2PastTimelikeRay_of_pieces κ hκ hmatch
  set c' : ℝ → X := fun t => κ ⌊-t⌋₊ t
  have hc'k : ∀ k : ℕ, c' (-(k : ℝ)) = w k := fun k => by
    rw [heq k ⟨by linarith, le_rfl⟩, hκb]
  refine ⟨c', ⟨hray, ?_⟩, by simpa [hw0] using hc'k 0, fun s hs => ?_⟩
  · rintro ⟨p, hp⟩
    have hlim : Tendsto (fun k : ℕ => w (k + 1)) atTop (𝓝 p) := by
      have h1 := hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ => w k) atTop (𝓝 p) :=
        h1.congr fun k => by simp only [Function.comp_def]; exact hc'k k
      exact (tendsto_add_atTop_iff_nat 1).2 h2
    have hlim' : Tendsto (fun k : ℕ => c (-((k : ℝ) + 1))) atTop (𝓝 p) := by
      refine tendsto_iff_dist_tendsto_zero.2 ?_
      have hd0 : Tendsto (fun k : ℕ => dist (w (k + 1)) (c (-((k : ℝ) + 1)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => dist_nonneg) (fun k => (hdist k).le) ?_
        have : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
          tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
        refine this.inv_tendsto_atTop.congr fun k => ?_
        simp [one_div]
      have hw := tendsto_iff_dist_tendsto_zero.1 hlim
      have hsum := hd0.add hw
      rw [zero_add] at hsum
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
      show dist (c (-((k : ℝ) + 1))) p ≤
        dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p
      calc dist (c (-((k : ℝ) + 1))) p ≤ dist (c (-((k : ℝ) + 1))) (w (k + 1)) + dist (w (k + 1)) p :=
            dist_triangle _ _ _
        _ = dist (w (k + 1)) (c (-((k : ℝ) + 1))) + dist (w (k + 1)) p := by rw [dist_comm]
    refine hc.1.not_frequently hc.2 hsc p fun U hU => ?_
    have hT : Tendsto (fun k : ℕ => -((k : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [Filter.Frequently]
    intro hev
    have h1 := hT.eventually hev
    have h2 := hlim' hU
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact hk1 hk2
  · set k := ⌊-s⌋₊
    have hk1 : (k : ℝ) ≤ -s := Nat.floor_le (by linarith)
    have hk2 : -s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsI : s ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
    refine ⟨-((k : ℝ) + 1), by linarith, ?_⟩
    have hcs : c' s = κ k s := heq k hsI
    have hcaus : S.C2Caus (w (k + 1)) (c' s) := by
      rw [hcs, ← hκa k]
      exact (pw_timelike_causal (hκ k)).caus_between
        ⟨le_rfl, by linarith⟩ hsI hsI.1
    have := hinv (k + 1); push_cast at this
    exact this.trans_caus hcaus

end LorentzSpacetimeC2
end SingularityLab.Geometry
