import SingularityLab.Geometry.C2CausalLengthBase

/-!
Actual C² endpoint competitors with proper-time
lower bound and image control. No differentiability at PW joins is required.
The new tail is a genuine chart timelike line for the actual metric cone.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open ContinuousLinearMap Set Filter Topology MeasureTheory intervalIntegral SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

private theorem c2TLPiece_shifted_chartLine {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {a b : ℝ} (hab : a < b) {y₀ u : E}
    (hmem : ∀ t ∈ Icc a b, y₀ + (t - a) • u ∈ e.target)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (y₀ + (t - a) • u) u) :
    S.TLPiece (fun t => e.symm (y₀ + (t - a) • u)) a b := by
  have heq : ∀ t : ℝ, y₀ + (t - a) • u = (y₀ - a • u) + t • u := by
    intro t
    rw [sub_smul]
    abel
  simpa only [heq] using c2TLPiece_chartLine_actual he hab
    (fun t ht => by rw [← heq]; exact hmem t ht)
    (fun t ht => by rw [← heq]; exact hcone t ht)

theorem exists_c2_end_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c b)) :
    ∃ V ∈ 𝓝 (c b), ∀ y ∈ V, ∃ c' : ℝ → X, S.IsPWFutureTimelikeC2 c' a b ∧ c' a = c a ∧ c' b = y ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W := by
  have hab := hc.lt (fun _ _ _ h => h.1)
  obtain ⟨σ, b₀, b', hσ, heq, hbm, hsub⟩ := PWC2.exists_piece_c2 (fun _ _ _ h => h.1) hc b ⟨hab.le, le_rfl⟩
  have hb' : b' = b := le_antisymm (hsub ⟨hσ.1.le, le_rfl⟩).2 hbm.2
  subst hb'
  have hσb := hσ.2 b' ⟨hσ.1.le, le_rfl⟩
  have hσdiff : CurveDiffAt (E := E) σ b' :=
    ⟨hσb.1, hσb.2.1.differentiableAt (by norm_num)⟩
  set e := chartAt E (σ b')
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b')
  have hxe : σ b' ∈ e.source := mem_chart_source E (σ b')
  set D := deriv (fun s => e (σ s)) b'
  have hD : HasDerivAt (fun s => e (σ s)) D b' :=
    (differentiableAt_chart hσdiff he hxe).hasDerivAt
  have hcone : S.coneT e he (e (σ b')) D :=
    piece_chart_coneT he hxe hσb.1 hσb.2.1 hσb.2.2.1 hσb.2.2.2
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 (isOpen_c2ChartT (S := S) he) (e (σ b'), D)
    ⟨e.map_source hxe, hcone⟩
  have hσbW : W ∈ 𝓝 (σ b') := by rw [← heq ⟨hσ.1.le, le_rfl⟩]; exact hW
  have hWsymm : e.symm ⁻¹' W ∈ 𝓝 (e (σ b')) := by
    have := (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      (by rw [e.left_inv hxe]; exact hσbW)
    exact this
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hWsymm
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hball : ∀ {p : E × E}, p ∈ Metric.ball (e (σ b'), D) ρ →
      p ∈ {q : E × E | q.1 ∈ e.target ∧ S.coneT e he q.1 q.2} := fun hp =>
    hball₁ (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂) hp)
  have hballW : Metric.ball (e (σ b')) ρ ⊆ e.symm ⁻¹' W :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  -- choice of `t₁`
  have hcont : ContinuousAt (fun s => e (σ s)) b' := hD.continuousAt
  have h1 : ∀ᶠ t in 𝓝[<] b', max a b₀ < t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hab hσ.1)) fun t ht => ht.1
  have h2 : ∀ᶠ t in 𝓝[<] b', ∀ s ∈ Icc t b', σ s ∈ e.source ∧
      dist (e (σ s)) (e (σ b')) < ρ / 2 := by
    have hev : ∀ᶠ s in 𝓝 b', σ s ∈ e.source ∧ dist (e (σ s)) (e (σ b')) < ρ / 2 :=
      (eventually_mem_source hσb.1 hxe).and
        (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hρ)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsLT (show b' - δ < b' by linarith)] with t ht s hs
    refine hδs ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1]
  have h3 : ∀ᶠ t in 𝓝[<] b', dist ((b' - t)⁻¹ • (e (σ b') - e (σ t))) D < ρ / 2 := by
    have hsl := hD.tendsto_slope.mono_left (nhdsLT_le_nhdsNE b')
    filter_upwards [hsl.eventually (Metric.ball_mem_nhds _ (half_pos hρ)),
      self_mem_nhdsWithin] with t ht htb
    have : slope (fun s => e (σ s)) b' t = (b' - t)⁻¹ • (e (σ b') - e (σ t)) := by
      rw [slope_def_module]
      rw [show t - b' = -(b' - t) by ring, inv_neg, neg_smul, ← smul_neg, neg_sub]
    rw [← this]; exact ht
  have h4 : ∀ᶠ t in 𝓝[<] b', S.properTimeC2 σ t b' < η :=
    (hσ.cc.tendsto_properTimeC2_left).eventually (gt_mem_nhds hη)
  obtain ⟨t₁, ht₁a, ht₁s, ht₁d, ht₁L, ht₁b⟩ :=
    (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
  have ht₁b : t₁ < b' := ht₁b
  have hat₁ : a < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁a
  have hb₀t₁ : b₀ < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁a
  have hpos : 0 < b' - t₁ := by linarith
  set z := e (σ t₁)
  set r := min (ρ / 2) ((b' - t₁) * (ρ / 2))
  have hr : 0 < r := lt_min (half_pos hρ) (mul_pos hpos (half_pos hρ))
  refine ⟨e.source ∩ (fun x => e x) ⁻¹' Metric.ball (e (σ b')) r, ?_, ?_⟩
  · exact Filter.inter_mem (e.open_source.mem_nhds (heq ⟨hσ.1.le, le_rfl⟩ ▸ hxe))
      ((e.continuousAt (heq ⟨hσ.1.le, le_rfl⟩ ▸ hxe)).preimage_mem_nhds
        (by rw [heq ⟨hσ.1.le, le_rfl⟩]; exact Metric.ball_mem_nhds _ hr))
  rintro y ⟨hys, hyb⟩
  set u := (b' - t₁)⁻¹ • (e y - z)
  have hyb' : dist (e y) (e (σ b')) < r := hyb
  -- the chart segment
  have hpt : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ Metric.ball (e (σ b')) (ρ / 2) := by
    intro t ht
    have hl : z + (t - t₁) • u = (1 - (t - t₁) / (b' - t₁)) • z + ((t - t₁) / (b' - t₁)) • e y := by
      simp only [u, smul_smul, smul_sub]
      rw [show (t - t₁) * (b' - t₁)⁻¹ = (t - t₁) / (b' - t₁) by ring, sub_smul, one_smul]
      abel
    rw [hl]
    have hl0 : 0 ≤ (t - t₁) / (b' - t₁) := div_nonneg (by linarith [ht.1]) hpos.le
    have hl1 : (t - t₁) / (b' - t₁) ≤ 1 := (div_le_one hpos).2 (by linarith [ht.2])
    refine (convex_ball (e (σ b')) (ρ / 2)) ?_ ?_ (by linarith) hl0 (by ring)
    · exact (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).2
    · exact lt_of_lt_of_le hyb' (min_le_left _ _)
  have hu : dist u D < ρ := by
    have e1 : u = (b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) := by
      simp only [u, ← smul_add]; congr 1; abel
    rw [e1]
    calc dist ((b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b'))) D
        ≤ dist ((b' - t₁)⁻¹ • (e (σ b') - z)) D + ‖(b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖(b' - t₁)⁻¹ • (e (σ b') - z) + (b' - t₁)⁻¹ • (e y - e (σ b')) - D‖
              = ‖((b' - t₁)⁻¹ • (e (σ b') - z) - D) + (b' - t₁)⁻¹ • (e y - e (σ b'))‖ := by
                congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by
          refine add_lt_add ht₁d ?_
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, ← dist_eq_norm]
          rw [inv_mul_lt_iff₀ hpos]
          calc dist (e y) (e (σ b')) < r := hyb'
            _ ≤ (b' - t₁) * (ρ / 2) := min_le_right _ _
      _ = ρ := by ring
  have hseg : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ e.target ∧ S.coneT e he (z + (t - t₁) • u) u :=
    fun t ht => hball (show (z + (t - t₁) • u, u) ∈ Metric.ball (e (σ b'), D) ρ by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.1 (hpt t ht)).trans (half_lt_self hρ)) hu)
  have hℓ := c2TLPiece_shifted_chartLine he ht₁b (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
  have hℓ0 : e.symm (z + (t₁ - t₁) • u) = c t₁ := by
    rw [sub_self, zero_smul, add_zero, e.left_inv (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).1,
      heq ⟨hb₀t₁.le, ht₁b.le⟩]
  have hℓ1 : e.symm (z + (b' - t₁) • u) = y := by
    simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel, e.left_inv hys]
  have hc₁ : S.IsPWFutureTimelikeC2 c a t₁ := hc.restrict le_rfl hat₁ ht₁b.le
  have hglue := hc₁.glue_c2 (PWC2.piece _ hℓ (fun t _ => rfl) : S.IsPWFutureTimelikeC2 _ t₁ b') hℓ0.symm
  refine ⟨_, hglue, by simp [hat₁.le], by simp [not_le.2 ht₁b, hℓ1], ?_⟩
  -- proper time
  have hglueA : S.IsPWFutureTimelikeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      a t₁ := hglue.restrict le_rfl hat₁ ht₁b.le
  have hglueB : S.IsPWFutureTimelikeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      t₁ b' := hglue.restrict hat₁.le ht₁b le_rfl
  rw [S.pw_properTime_add (pw_timelike_causal hglueA) (pw_timelike_causal hglueB), S.pw_properTime_add (pw_timelike_causal hc₁) (pw_timelike_causal (hc.restrict hat₁.le ht₁b le_rfl))]
  have e1 : S.properTimeC2 (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) a t₁ =
      S.properTimeC2 c a t₁ := properTime_congr_piece hat₁.le fun t ht => by simp [ht.2]
  have e2 : S.properTimeC2 c t₁ b' = S.properTimeC2 σ t₁ b' :=
    properTime_congr_piece ht₁b.le fun t ht => heq ⟨hb₀t₁.le.trans ht.1, ht.2⟩
  rw [e1, e2]
  have hnonneg : 0 ≤ S.properTimeC2
      (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) t₁ b' :=
    S.properTimeC2_nonneg_of_le _ ht₁b.le
  refine ⟨by linarith, fun t ht => ?_⟩
  by_cases htt : t ≤ t₁
  · simp only [htt, if_true]; exact Or.inl ⟨t, ⟨ht.1, htt.trans ht₁b.le⟩, rfl⟩
  · simp only [htt, if_false]
    push Not at htt
    exact Or.inr (hballW (Metric.ball_subset_ball (half_le_self hρ.le) (hpt t ⟨htt.le, ht.2⟩)))


theorem exists_c2_start_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c a)) :
    ∃ U ∈ 𝓝 (c a), ∀ x ∈ U, ∃ c' : ℝ → X, S.IsPWFutureTimelikeC2 c' a b ∧ c' a = x ∧ c' b = c b ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W := by
  obtain ⟨U, hU, hUc⟩ := exists_c2_end_nbhd_in (S := revC2 S) hc.reverse_c2 hη (W := W) (by simpa using hW)
  simp only [neg_neg] at hU
  refine ⟨U, hU, fun x hx => ?_⟩
  obtain ⟨c', hc', h0, h1, hL, himg⟩ := hUc x hx
  refine ⟨fun t => c' (-t), by simpa only [revC2_revC2, neg_neg] using hc'.reverse_c2, by simpa using h1, by simpa using h0, ?_,
    fun t ht => ?_⟩
  · have e1 := S.properTimeC2_comp_neg c' (-b) (-a)
    have e2 := S.properTimeC2_comp_neg c a b
    simp only [neg_neg, revC2_properTimeC2] at e1 e2 hL
    rw [e1]; rw [← e2]; exact hL
  · rcases himg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with ⟨s, hs, hst⟩ | h
    · exact Or.inl ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hst⟩
    · exact Or.inr h

/-- **Openness of `≪` with lower semicontinuity of length and image control.** -/
theorem c2_chron_open_len_in {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureTimelikeC2 c a b) {η : ℝ}
    (hη : 0 < η) {W₁ W₂ : Set X} (hW₁ : W₁ ∈ 𝓝 (c a)) (hW₂ : W₂ ∈ 𝓝 (c b)) :
    ∃ U ∈ 𝓝 (c a), ∃ V ∈ 𝓝 (c b), ∀ x ∈ U, ∀ y ∈ V, ∃ (c' : ℝ → X) (a' b' : ℝ),
      S.IsPWFutureTimelikeC2 c' a' b' ∧ c' a' = x ∧ c' b' = y ∧
      S.properTimeC2 c a b - η < S.properTimeC2 c' a' b' ∧
      ∀ t ∈ Icc a' b', c' t ∈ c '' Icc a b ∪ W₁ ∪ W₂ := by
  have hab := hc.lt (fun _ _ _ h => h.1)
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have h₁ := hc.restrict le_rfl ham hmb.le
  have h₂ := hc.restrict ham.le hmb le_rfl
  obtain ⟨U, hU, hUc⟩ := exists_c2_start_nbhd_in h₁ (half_pos hη) hW₁
  obtain ⟨V, hV, hVc⟩ := exists_c2_end_nbhd_in h₂ (half_pos hη) hW₂
  refine ⟨U, hU, V, hV, fun x hx y hy => ?_⟩
  obtain ⟨c₁, hc₁, hc₁a, hc₁m, hL₁, hi₁⟩ := hUc x hx
  obtain ⟨c₂, hc₂, hc₂m, hc₂b, hL₂, hi₂⟩ := hVc y hy
  have hglue := hc₁.glue_c2 hc₂ (hc₁m.trans hc₂m.symm)
  refine ⟨_, a, b, hglue, by simp [ham.le, hc₁a], by simp [not_le.2 hmb, hc₂b], ?_,
    fun t ht => ?_⟩
  · rw [S.pw_properTime_add (pw_timelike_causal (hglue.restrict le_rfl ham hmb.le)) (pw_timelike_causal (hglue.restrict ham.le hmb le_rfl)),
      S.pw_properTime_add (pw_timelike_causal h₁) (pw_timelike_causal h₂)]
    have e1 : S.properTimeC2 (fun t => if t ≤ m then c₁ t else c₂ t) a m = S.properTimeC2 c₁ a m :=
      properTime_congr_piece ham.le fun t ht => by simp [ht.2]
    have e2 : S.properTimeC2 (fun t => if t ≤ m then c₁ t else c₂ t) m b = S.properTimeC2 c₂ m b := by
      refine properTime_congr_piece hmb.le fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simp [hc₁m.trans hc₂m.symm]
      · simp [not_le.2 h]
    rw [e1, e2]; linarith
  · by_cases htm : t ≤ m
    · simp only [htm, if_true]
      rcases hi₁ t ⟨ht.1, htm⟩ with ⟨s, hs, hst⟩ | h
      · exact Or.inl (Or.inl ⟨s, ⟨hs.1, hs.2.trans hmb.le⟩, hst⟩)
      · exact Or.inl (Or.inr h)
    · simp only [htm, if_false]
      push Not at htm
      rcases hi₂ t ⟨htm.le, ht.2⟩ with ⟨s, hs, hst⟩ | h
      · exact Or.inl (Or.inl ⟨s, ⟨ham.le.trans hs.1, hs.2⟩, hst⟩)
      · exact Or.inr h


end LorentzSpacetimeC2
end SingularityLab.Geometry
