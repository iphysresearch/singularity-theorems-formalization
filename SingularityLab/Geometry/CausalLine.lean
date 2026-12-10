import SingularityLab.Geometry.CauchyHorizon

/-!
# SG-03 D1: causal lines from causal disconnection

The core compactness argument of the final contradiction (Minguzzi 2019, arXiv:1709.06494v4, Thm. 2.257, realised
with quasi-limits instead of a general limit-curve theorem).

* `exists_end_nbhd_in`, `exists_start_nbhd_in`, `chron_open_len_in`: lower semicontinuity of
  length (`chron_open_len`) with control of the image of the perturbed curves.
* `CLIn C x y ℓ`: a causal curve from `x` to `y` inside `C` of proper time `ℓ` (or `x = y`,
  `ℓ = 0`).
* `not_TL_of_nearMax`: for a family of nearly maximal causal curves (inside an exhausting
  family of compact sets), points `u, v` approximated by points of the curves whose
  intermediate proper times are asymptotically `≤ ℓ` (this bound is the hypothesis `hlen`)
  admit no timelike curve of proper time `> ℓ` (near-maximality + lower semicontinuity
  `chron_open_len_in`).
* `quasiLimit_chain`, `Chain.len`, `Chain.bound`: **upper semicontinuity of length** for the
  quasi-limit construction, `limsup L(c n |[t k n, t j n]) ≤ Σ_{k ≤ l < j} ℓ l` where the
  right side is the proper time of the limit broken geodesic (an equivalent form of contract
  §3.2 for this construction, not a general curve-convergence theorem).
* `exists_maximal_geodesic_diamond`: HP (2.11) in the diamond form.
* `GSeg`: future causal geodesic segments on `[0,1]`; `corner_TL`: a corner between two such
  segments yields a timelike curve longer than the broken one.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

theorem vel_congr_of_eventuallyEq {σ τ : ℝ → X} {t : ℝ} (h : σ =ᶠ[𝓝 t] τ) :
    vel (E := E) σ t = vel τ t := by
  simp only [vel]
  rw [h.eq_of_nhds]
  exact Filter.EventuallyEq.deriv_eq (h.mono fun s hs => by simp only [hs])

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-! ### Length-semicontinuity with image control -/

theorem exists_end_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c b)) :
    ∃ V ∈ 𝓝 (c b), ∀ y ∈ V, ∃ c' : ℝ → X, S.IsTimelikeCurve c' a b ∧ c' a = c a ∧ c' b = y ∧
      S.properTime c a b - η < S.properTime c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W := by
  have hab := hc.lt
  obtain ⟨σ, b₀, b', hσ, heq, hbm, hsub⟩ := PW.exists_piece IsPiece.lt' hc b ⟨hab.le, le_rfl⟩
  have hb' : b' = b := le_antisymm (hsub ⟨hσ.lt.le, le_rfl⟩).2 hbm.2
  subst hb'
  have hσb : C1At (E := E) σ b' := hσ.c1 b' ⟨hσ.lt.le, le_rfl⟩
  set e := chartAt E (σ b')
  have he : e ∈ atlas E X := chart_mem_atlas E (σ b')
  have hxe : σ b' ∈ e.source := mem_chart_source E (σ b')
  set D := deriv (fun s => e (σ s)) b'
  have hD : HasDerivAt (fun s => e (σ s)) D b' :=
    (differentiableAt_chart hσb.curveDiffAt he hxe).hasDerivAt
  have hcone : S.ChartT e he (e (σ b')) D :=
    (S.tCone_vel_iff_chart hσb.curveDiffAt he hxe).1 (hσ.cone b' ⟨hσ.lt.le, le_rfl⟩)
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.1 (S.isOpen_chartT he) (e (σ b'), D)
    ⟨e.map_source hxe, hcone⟩
  have hσbW : W ∈ 𝓝 (σ b') := by rw [← heq ⟨hσ.lt.le, le_rfl⟩]; exact hW
  have hWsymm : e.symm ⁻¹' W ∈ 𝓝 (e (σ b')) := by
    have := (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      (by rw [e.left_inv hxe]; exact hσbW)
    exact this
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hWsymm
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hball : ∀ {p : E × E}, p ∈ Metric.ball (e (σ b'), D) ρ →
      p ∈ {q : E × E | q.1 ∈ e.target ∧ S.ChartT e he q.1 q.2} := fun hp =>
    hball₁ (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂) hp)
  have hballW : Metric.ball (e (σ b')) ρ ⊆ e.symm ⁻¹' W :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  -- choice of `t₁`
  have hcont : ContinuousAt (fun s => e (σ s)) b' := hD.continuousAt
  have h1 : ∀ᶠ t in 𝓝[<] b', max a b₀ < t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (max_lt hab hσ.lt)) fun t ht => ht.1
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
  have h4 : ∀ᶠ t in 𝓝[<] b', S.properTime σ t b' < η :=
    (S.tendsto_properTime_left hσ.lt _ hσ).eventually (gt_mem_nhds hη)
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
  · exact Filter.inter_mem (e.open_source.mem_nhds (heq ⟨hσ.lt.le, le_rfl⟩ ▸ hxe))
      ((e.continuousAt (heq ⟨hσ.lt.le, le_rfl⟩ ▸ hxe)).preimage_mem_nhds
        (by rw [heq ⟨hσ.lt.le, le_rfl⟩]; exact Metric.ball_mem_nhds _ hr))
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
  have hseg : ∀ t ∈ Icc t₁ b', z + (t - t₁) • u ∈ e.target ∧ S.ChartT e he (z + (t - t₁) • u) u :=
    fun t ht => hball (show (z + (t - t₁) • u, u) ∈ Metric.ball (e (σ b'), D) ρ by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.1 (hpt t ht)).trans (half_lt_self hρ)) hu)
  have hℓ := S.isPiece_chartLine he ht₁b (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
  have hℓ0 : e.symm (z + (t₁ - t₁) • u) = c t₁ := by
    rw [sub_self, zero_smul, add_zero, e.left_inv (ht₁s t₁ ⟨le_rfl, ht₁b.le⟩).1,
      heq ⟨hb₀t₁.le, ht₁b.le⟩]
  have hℓ1 : e.symm (z + (b' - t₁) • u) = y := by
    simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel, e.left_inv hys]
  have hc₁ : S.IsTimelikeCurve c a t₁ := hc.restrict le_rfl hat₁ ht₁b.le
  have hglue := hc₁.glue (PW.piece _ hℓ (fun t _ => rfl) : S.IsTimelikeCurve _ t₁ b') hℓ0.symm
  refine ⟨_, hglue, by simp [hat₁.le], by simp [not_le.2 ht₁b, hℓ1], ?_⟩
  -- proper time
  have hglueA : S.IsTimelikeCurve (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      a t₁ := hglue.restrict le_rfl hat₁ ht₁b.le
  have hglueB : S.IsTimelikeCurve (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u))
      t₁ b' := hglue.restrict hat₁.le ht₁b le_rfl
  rw [S.pw_properTime_add hglueA hglueB, S.pw_properTime_add hc₁ (hc.restrict hat₁.le ht₁b le_rfl)]
  have e1 : S.properTime (fun t => if t ≤ t₁ then c t else e.symm (z + (t - t₁) • u)) a t₁ =
      S.properTime c a t₁ := S.properTime_congr hat₁.le fun t ht => by simp [ht.2]
  have e2 : S.properTime c t₁ b' = S.properTime σ t₁ b' :=
    S.properTime_congr ht₁b.le fun t ht => heq ⟨hb₀t₁.le.trans ht.1, ht.2⟩
  rw [e1, e2]
  have := S.pw_properTime_nonneg hglueB
  refine ⟨by linarith, fun t ht => ?_⟩
  by_cases htt : t ≤ t₁
  · simp only [htt, if_true]; exact Or.inl ⟨t, ⟨ht.1, htt.trans ht₁b.le⟩, rfl⟩
  · simp only [htt, if_false]
    push Not at htt
    exact Or.inr (hballW (Metric.ball_subset_ball (half_le_self hρ.le) (hpt t ⟨htt.le, ht.2⟩)))

/-- **Start-point perturbation** (time reversal of `exists_end_nbhd`). -/

theorem exists_start_nbhd_in {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝 (c a)) :
    ∃ U ∈ 𝓝 (c a), ∀ x ∈ U, ∃ c' : ℝ → X, S.IsTimelikeCurve c' a b ∧ c' a = x ∧ c' b = c b ∧
      S.properTime c a b - η < S.properTime c' a b ∧
      ∀ t ∈ Icc a b, c' t ∈ c '' Icc a b ∪ W := by
  obtain ⟨U, hU, hUc⟩ := S.rev.exists_end_nbhd_in hc.reverse hη (W := W) (by simpa using hW)
  simp only [neg_neg] at hU
  refine ⟨U, hU, fun x hx => ?_⟩
  obtain ⟨c', hc', h0, h1, hL, himg⟩ := hUc x hx
  refine ⟨fun t => c' (-t), by simpa using hc'.of_rev, by simpa using h1, by simpa using h0, ?_,
    fun t ht => ?_⟩
  · have e1 := S.properTime_comp_neg c' (-b) (-a)
    have e2 := S.properTime_comp_neg c a b
    simp only [neg_neg, rev_properTime] at e1 e2 hL
    rw [e1]; rw [← e2]; exact hL
  · rcases himg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with ⟨s, hs, hst⟩ | h
    · exact Or.inl ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hst⟩
    · exact Or.inr h

/-- **Openness of `≪` with lower semicontinuity of length and image control.** -/
theorem chron_open_len_in {c : ℝ → X} {a b : ℝ} (hc : S.IsTimelikeCurve c a b) {η : ℝ}
    (hη : 0 < η) {W₁ W₂ : Set X} (hW₁ : W₁ ∈ 𝓝 (c a)) (hW₂ : W₂ ∈ 𝓝 (c b)) :
    ∃ U ∈ 𝓝 (c a), ∃ V ∈ 𝓝 (c b), ∀ x ∈ U, ∀ y ∈ V, ∃ (c' : ℝ → X) (a' b' : ℝ),
      S.IsTimelikeCurve c' a' b' ∧ c' a' = x ∧ c' b' = y ∧
      S.properTime c a b - η < S.properTime c' a' b' ∧
      ∀ t ∈ Icc a' b', c' t ∈ c '' Icc a b ∪ W₁ ∪ W₂ := by
  have hab := hc.lt
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have h₁ := hc.restrict le_rfl ham hmb.le
  have h₂ := hc.restrict ham.le hmb le_rfl
  obtain ⟨U, hU, hUc⟩ := S.exists_start_nbhd_in h₁ (half_pos hη) hW₁
  obtain ⟨V, hV, hVc⟩ := S.exists_end_nbhd_in h₂ (half_pos hη) hW₂
  refine ⟨U, hU, V, hV, fun x hx y hy => ?_⟩
  obtain ⟨c₁, hc₁, hc₁a, hc₁m, hL₁, hi₁⟩ := hUc x hx
  obtain ⟨c₂, hc₂, hc₂m, hc₂b, hL₂, hi₂⟩ := hVc y hy
  have hglue := hc₁.glue hc₂ (hc₁m.trans hc₂m.symm)
  refine ⟨_, a, b, hglue, by simp [ham.le, hc₁a], by simp [not_le.2 hmb, hc₂b], ?_,
    fun t ht => ?_⟩
  · rw [S.pw_properTime_add (hglue.restrict le_rfl ham hmb.le) (hglue.restrict ham.le hmb le_rfl),
      S.pw_properTime_add h₁ h₂]
    have e1 : S.properTime (fun t => if t ≤ m then c₁ t else c₂ t) a m = S.properTime c₁ a m :=
      S.properTime_congr ham.le fun t ht => by simp [ht.2]
    have e2 : S.properTime (fun t => if t ≤ m then c₁ t else c₂ t) m b = S.properTime c₂ m b := by
      refine S.properTime_congr hmb.le fun t ht => ?_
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

/-! ### Causal curves inside a set -/

/-- A causal curve from `x` to `y` inside `C` of proper time `ℓ`, or `x = y`, `ℓ = 0`. -/
def CLIn (C : Set X) (x y : X) (ℓ : ℝ) : Prop :=
  (x = y ∧ ℓ = 0) ∨ ∃ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b ∧ c a = x ∧ c b = y ∧
    (∀ t ∈ Icc a b, c t ∈ C) ∧ S.properTime c a b = ℓ

variable {S}

theorem CLIn.trans {C : Set X} {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.CLIn C x y ℓ₁)
    (h₂ : S.CLIn C y z ℓ₂) : S.CLIn C x z (ℓ₁ + ℓ₂) := by
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨c₁, a, b, hc₁, rfl, rfl, hC₁, rfl⟩
  · simpa using h₂
  rcases h₂ with ⟨rfl, rfl⟩ | ⟨c₂, a', b', hc₂, hy, rfl, hC₂, rfl⟩
  · rw [add_zero]; exact Or.inr ⟨c₁, a, b, hc₁, rfl, rfl, hC₁, rfl⟩
  obtain ⟨c, hc, hca, hcb, heq1, heq2⟩ := hc₁.concat hc₂ hy.symm
  have hab := hc₁.lt
  have hb' : b < b + (b' - a') := by linarith [hc₂.lt]
  refine Or.inr ⟨c, a, b + (b' - a'), hc, hca, hcb, fun t ht => ?_, ?_⟩
  · by_cases htb : t ≤ b
    · rw [heq1 ⟨ht.1, htb⟩]; exact hC₁ t ⟨ht.1, htb⟩
    · push Not at htb
      rw [heq2 t ⟨htb.le, ht.2⟩]
      exact hC₂ _ ⟨by linarith, by linarith [ht.2]⟩
  · rw [S.pw_properTime_add (hc.restrict le_rfl hab hb'.le) (hc.restrict hab.le hb' le_rfl),
      S.properTime_congr hab.le heq1]
    congr 1
    rw [S.properTime_congr hb'.le heq2]
    have := S.properTime_shift c₂ (a' - b) a' b'
    rw [show a' - (a' - b) = b by ring, show b' - (a' - b) = b + (b' - a') by ring] at this
    exact this

theorem clIn_restrict {C : Set X} {c : ℝ → X} {a b s t : ℝ} (hc : S.IsCausalCurve c a b)
    (hC : ∀ u ∈ Icc a b, c u ∈ C) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    S.CLIn C (c s) (c t) (S.properTime c s t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · left; simp [properTime]
  · exact Or.inr ⟨c, s, t, hc.restrict has hlt htb, rfl, rfl,
      fun u hu => hC u ⟨has.trans hu.1, hu.2.trans htb⟩, rfl⟩

theorem CLIn.nonneg {C : Set X} {x y : X} {ℓ : ℝ} (h : S.CLIn C x y ℓ) : 0 ≤ ℓ := by
  rcases h with ⟨-, rfl⟩ | ⟨c, a, b, hc, -, -, -, rfl⟩
  · exact le_rfl
  · exact S.pw_properTime_nonneg hc

theorem properTime_add3 {c : ℝ → X} {a b s t : ℝ} (hc : S.IsCausalCurve c a b) (h1 : a ≤ s)
    (h2 : s ≤ t) (h3 : t ≤ b) :
    S.properTime c a b = S.properTime c a s + S.properTime c s t + S.properTime c t b := by
  rw [S.properTime_split hc ⟨h1, h2.trans h3⟩]
  rcases eq_or_lt_of_le (h2.trans h3) with h | h
  · have hst : s = t := le_antisymm h2 (h ▸ h3)
    subst hst; rw [h]; simp [properTime]
  · rw [add_assoc, S.properTime_split (hc.restrict h1 h le_rfl) ⟨h2, h3⟩]

/-! ### Upper semicontinuity of length along nearly maximal families -/

/-- **No longer timelike connection between limits of nearly maximal curves.** -/
theorem not_TL_of_nearMax {C : ℕ → Set X} (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} (hc : ∀ n, S.IsCausalCurve (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTime (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {u v : X} {T₁ T₂ : ℕ → ℝ} {ℓ : ℝ}
    (hT : ∀ᶠ n in 𝒰, a n ≤ T₁ n ∧ T₁ n ≤ T₂ n ∧ T₂ n ≤ b n)
    (hu : Tendsto (fun n => c n (T₁ n)) 𝒰 (𝓝 u)) (hv : Tendsto (fun n => c n (T₂ n)) 𝒰 (𝓝 v))
    (hlen : ∀ ε > 0, ∀ᶠ n in 𝒰, S.properTime (c n) (T₁ n) (T₂ n) < ℓ + ε) :
    ¬ S.TL u v ℓ := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rintro ⟨κ, α, β, hκ, hκα, hκβ, hlt⟩
  set η := (S.properTime κ α β - ℓ) / 4
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨W₁, hW₁c, hW₁⟩ := exists_compact_mem_nhds (κ α)
  obtain ⟨W₂, hW₂c, hW₂⟩ := exists_compact_mem_nhds (κ β)
  obtain ⟨U, hU, V, hV, hUV⟩ := S.chron_open_len_in hκ hη hW₁ hW₂
  set Q := κ '' Icc α β ∪ W₁ ∪ W₂
  have hQ : IsCompact Q :=
    ((isCompact_Icc.image_of_continuousOn hκ.continuousOn).union hW₁c).union hW₂c
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < η :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)
  have hU' : U ∈ 𝓝 u := by rw [← hκα]; exact hU
  have hV' : V ∈ 𝓝 v := by rw [← hκβ]; exact hV
  obtain ⟨n, hTn, hun, hvn, hlenn, hQn, hsn⟩ := (hT.and ((hu.eventually_mem hU').and
    ((hv.eventually_mem hV').and ((hlen η hη).and
      (((hC Q hQ).and hsmall).filter_mono h𝒰))))).exists
  obtain ⟨κ', a', b', hκ', hκ'a, hκ'b, hκ'L, hκ'i⟩ := hUV _ hun _ hvn
  obtain ⟨h1, h2, h3⟩ := hTn
  have hc1 := clIn_restrict (hc n) (hcC n) le_rfl h1 (h2.trans h3)
  have hc3 := clIn_restrict (hc n) (hcC n) (h1.trans h2) h3 le_rfl
  have hc2 : S.CLIn (C n) (c n (T₁ n)) (c n (T₂ n)) (S.properTime κ' a' b') :=
    Or.inr ⟨κ', a', b', hκ'.causal, hκ'a, hκ'b, fun t ht => hQn (hκ'i t ht), rfl⟩
  have hall := (hc1.trans hc2).trans hc3
  rw [hca, hcb] at hall
  have hlt' := hmax n _ hall
  have hsplit := properTime_add3 (hc n) h1 h2 h3
  have hηdef : 4 * η = S.properTime κ α β - ℓ := by simp only [η]; ring
  linarith

theorem properTime_nonneg_of_le (σ : ℝ → X) {a b : ℝ} (h : a ≤ b) : 0 ≤ S.properTime σ a b := by
  rw [properTime_eq_ptInt]
  exact intervalIntegral.integral_nonneg h fun t _ => S.ptInt_nonneg σ t

/-! ### Geodesic segments and corners -/

variable (S) in
/-- A future causal geodesic segment on `[0,1]` from `u` to `v` of proper time `ℓ`. -/
structure GSeg (u v : X) (ℓ : ℝ) where
  γ : ℝ → X
  J : Set ℝ
  geo : S.IsSpacetimeGeodesic γ J
  sub : Icc (0 : ℝ) 1 ⊆ J
  start : γ 0 = u
  stop : γ 1 = v
  len : S.properTime γ 0 1 = ℓ
  cone : ∀ s ∈ Icc (0 : ℝ) 1, S.CCone (γ s) (vel γ s)

namespace LCChart

variable {p : X} (L : S.LCChart p)

theorem radial_cone {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.Rel x y) (hne : x ≠ y) :
    ∀ s ∈ Icc (0 : ℝ) 1, S.CCone (L.radialCurve x y s) (vel (L.radialCurve x y) s) := by
  have hw : L.D.Φ (L.e x) (L.e y) ≠ 0 := by
    intro hw
    apply hne
    have hxU : L.e x ∈ (S.metric L.e L.he).U := L.D.mem_U (L.D.ball_r_sub (L.mem_ball hx))
    have := L.D.exp_Φ _ (L.mem_ball hx) _ (L.mem_ball hy)
    rw [hw, LorentzMetric.expC_zero hxU] at this
    exact L.e.injOn hx.1 hy.1 this
  obtain ⟨-, -, hfl⟩ := L.radial_curve hx hy
  obtain ⟨hd1, hd2, hd3⟩ := S.radial_chart_data L.he hfl
  have hC : S.ChartC L.e L.he (L.e x) (L.D.Φ (L.e x) (L.e y)) :=
    chartC_of_cb (target_of_W L.D (L.mem_ball hx)) h hw
  have hpiece := S.isPiece_chartC L.he zero_lt_one hd1 hd2 fun s hs => by
    rw [hd3 s hs]; exact (S.radial_vel_cone L.he hfl hs).2 hC
  exact fun s hs => hpiece.cone s hs

/-- The radial geodesic as a geodesic segment. -/
noncomputable def gseg {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.Rel x y) (hne : x ≠ y) :
    S.GSeg x y (radRho L.D (L.e x) (L.e y)) where
  γ := L.radialCurve x y
  J := ((S.metric L.e L.he).maxG (L.e x, L.D.Φ (L.e x) (L.e y))).2
  geo := (L.radial_geodesic hx hy).1
  sub := (L.radial_geodesic hx hy).2.1
  start := (L.radial_geodesic hx hy).2.2.1
  stop := (L.radial_geodesic hx hy).2.2.2.1
  len := (L.radial_geodesic hx hy).2.2.2.2.1
  cone := L.radial_cone hx hy h hne

theorem TL_of_relT {x y : X} (hx : x ∈ L.R) (hy : y ∈ L.R) (h : L.RelT x y) {r : ℝ}
    (hr : r < radRho L.D (L.e x) (L.e y)) : S.TL x y r := by
  obtain ⟨h0, h1, hfl⟩ := L.radial_curve hx hy
  obtain ⟨hd1, hd2, hd3⟩ := S.radial_chart_data L.he hfl
  have hpiece := S.isPiece_chartT L.he zero_lt_one hd1 hd2 fun s hs => by
    rw [hd3 s hs]; exact (S.radial_vel_cone L.he hfl hs).1 h
  have hlen := (L.radial_geodesic hx hy).2.2.2.2.1
  exact ⟨_, 0, 1, PW.piece _ hpiece fun _ _ => rfl, h0, h1, lt_of_lt_of_eq hr hlen.symm⟩

end LCChart

theorem IsSpacetimeGeodesic.tls {γ : ℝ → X} {J : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ J)
    {s t : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ J) (hC : S.CCone (γ s) (vel γ s)) :
    (∀ r < S.properTime γ s t, S.TL (γ s) (γ t) r) ∨
      (S.properTime γ s t = 0 ∧ S.Caus (γ s) (γ t)) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · right; exact ⟨by simp [properTime], Caus.refl _⟩
  have hsJ := hsub ⟨le_rfl, hst⟩
  by_cases hT : S.gA γ (vel γ) (vel γ) s < 0
  · left
    have hTC : S.TCone (γ s) (vel γ s) := ⟨hT, hC.2.2⟩
    have hall := hγ.tCone_const S hsJ hTC
    have hcurve := hγ.isTimelikeCurve S hlt hsub fun u hu => hall u (hsub hu)
    exact fun r hr => ⟨γ, s, t, hcurve, rfl, rfl, hr⟩
  · right
    have h0 : S.gA γ (vel γ) (vel γ) s = 0 := le_antisymm hC.2.1 (not_lt.1 hT)
    refine ⟨?_, Or.inr ⟨γ, s, t, hγ.isCausalCurve S hlt hsub fun u hu =>
      hγ.cCone_const S hsJ hC u (hsub hu), rfl, rfl⟩⟩
    rw [hγ.properTime_eq S hst hsub, h0]; simp

variable (S) in
/-- Timelike connections of every length `< ℓ`, or a causal connection with `ℓ = 0`. -/
def TLs (x y : X) (ℓ : ℝ) : Prop := (∀ r < ℓ, S.TL x y r) ∨ (ℓ = 0 ∧ S.Caus x y)

theorem TLs.trans_TL {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : S.TLs x y ℓ₁)
    (h₂ : ∀ r < ℓ₂, S.TL y z r) : ∀ r < ℓ₁ + ℓ₂, S.TL x z r := by
  intro r hr
  rcases h₁ with h₁ | ⟨rfl, hc⟩
  · set δ := (ℓ₁ + ℓ₂ - r) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    exact ((h₁ (ℓ₁ - δ) (by linarith)).trans (h₂ (ℓ₂ - δ) (by linarith))).mono
      (by simp only [δ]; linarith)
  · exact hc.trans_TL (h₂ r (by linarith))

theorem TL_trans_TLs {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : ∀ r < ℓ₁, S.TL x y r)
    (h₂ : S.TLs y z ℓ₂) : ∀ r < ℓ₁ + ℓ₂, S.TL x z r := by
  intro r hr
  rcases h₂ with h₂ | ⟨rfl, hc⟩
  · set δ := (ℓ₁ + ℓ₂ - r) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    exact ((h₁ (ℓ₁ - δ) (by linarith)).trans (h₂ (ℓ₂ - δ) (by linarith))).mono
      (by simp only [δ]; linarith)
  · exact (h₁ r (by linarith)).trans_caus hc

/-- **A corner yields a longer timelike curve.** -/
theorem corner_TL {u w v : X} {ℓ₁ ℓ₂ : ℝ} (σ₁ : S.GSeg u w ℓ₁) (σ₂ : S.GSeg w v ℓ₂)
    (hnot : ∀ c : ℝ, 0 < c → vel (E := E) σ₂.γ 0 ≠ c • vel σ₁.γ 1) :
    S.TL u v (ℓ₁ + ℓ₂) := by
  set γ₂ : ℝ → X := fun s => σ₂.γ (1 * s + -1)
  have hgeo₂ : S.IsSpacetimeGeodesic γ₂ ((fun s => 1 * s + -1) ⁻¹' σ₂.J) :=
    σ₂.geo.comp_affine S one_ne_zero (-1)
  have hsub₂ : ∀ {a b : ℝ}, 1 ≤ a → b ≤ 2 → Icc a b ⊆ (fun s => 1 * s + -1) ⁻¹' σ₂.J :=
    fun ha hb s hs => σ₂.sub ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
  have hvel₂ : ∀ s, vel (E := E) γ₂ s = vel σ₂.γ (1 * s + -1) := fun s => by
    simp only [γ₂]; rw [vel_comp_affine, one_smul]
  have hcone₂ : ∀ s ∈ Icc (1 : ℝ) 2, S.CCone (γ₂ s) (vel γ₂ s) := fun s hs => by
    rw [hvel₂]; exact σ₂.cone _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hp₁ := σ₁.geo.isPiece S zero_lt_one σ₁.sub σ₁.cone
  have hp₂ := hgeo₂.isPiece S one_lt_two (hsub₂ le_rfl le_rfl) hcone₂
  have hjoin : σ₁.γ 1 = γ₂ 1 := by simp only [γ₂]; norm_num; rw [σ₁.stop, σ₂.start]
  have hnot' : ∀ c : ℝ, 0 < c → vel (E := E) γ₂ 1 ≠ c • vel σ₁.γ 1 := fun c hc => by
    rw [hvel₂]; norm_num; exact hnot c hc
  obtain ⟨a', ha', b', hb', L, haR, hbR, hrel, hlt⟩ := corner_improve hp₁ hp₂ hjoin hnot'
  have hn1 := S.properTime_nonneg_of_le σ₁.γ ha'.2.le
  have hn2 := S.properTime_nonneg_of_le γ₂ hb'.1.le
  have hT := L.relT_of_radRho_pos haR hrel (by linarith)
  have hmid : ∀ r < radRho L.D (L.e (σ₁.γ a')) (L.e (γ₂ b')), S.TL (σ₁.γ a') (γ₂ b') r :=
    fun r hr => L.TL_of_relT haR hbR hT hr
  have h₁ := σ₁.geo.tls ha'.1 (fun s hs => σ₁.sub ⟨hs.1, hs.2.trans ha'.2.le⟩)
    (σ₁.cone 0 ⟨le_rfl, zero_le_one⟩)
  have h₃ := hgeo₂.tls hb'.2 (hsub₂ hb'.1.le le_rfl) (hcone₂ b' ⟨hb'.1.le, hb'.2⟩)
  have hall := TL_trans_TLs (TLs.trans_TL h₁ hmid) h₃
  have hc₁ := σ₁.geo.isCausalCurve S zero_lt_one σ₁.sub σ₁.cone
  have hc₂ := hgeo₂.isCausalCurve S one_lt_two (hsub₂ le_rfl le_rfl) hcone₂
  have e1 := S.properTime_split hc₁ ⟨ha'.1, ha'.2.le⟩
  have e2 := S.properTime_split hc₂ ⟨hb'.1.le, hb'.2⟩
  have e3 : S.properTime γ₂ 1 2 = ℓ₂ := by
    have := S.properTime_comp_affine σ₂.γ one_pos (-1) 0 1
    rw [σ₂.len] at this
    have h1 : ((0 : ℝ) - -1) / 1 = 1 := by norm_num
    have h2 : ((1 : ℝ) - -1) / 1 = 2 := by norm_num
    rw [h1, h2] at this; exact this
  rw [σ₁.len] at e1
  have := hall (ℓ₁ + ℓ₂) (by linarith)
  rw [σ₁.start] at this
  have hend : γ₂ 2 = v := by simp only [γ₂]; norm_num; exact σ₂.stop
  rwa [hend] at this

/-! ### Chains of geodesic segments approximated by a family of curves -/

variable (S) in
/-- A quasi-limit chain of geodesic segments for the curves `c n` on `[a n, b n]`. -/
structure Chain (𝒰 : Ultrafilter ℕ) (c : ℕ → ℝ → X) (a b : ℕ → ℝ) (x : X) where
  y : ℕ → X
  t : ℕ → ℕ → ℝ
  ℓ : ℕ → ℝ
  seg : ∀ j, S.GSeg (y j) (y (j + 1)) (ℓ j)
  y0 : y 0 = x
  t0 : t 0 = a
  lim : ∀ j, Tendsto (fun n => c n (t j n)) 𝒰 (𝓝 (y j))
  mono : ∀ j, ∀ᶠ n in 𝒰, a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n
  len : ∀ j, ∀ ε > 0, ∀ᶠ n in 𝒰, S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε
  noLim : ¬ ∃ p, Tendsto y atTop (𝓝 p)

/-- Quasi-limits as chains of geodesic segments. -/
theorem quasiLimit_chain (𝒰 : Ultrafilter ℕ) (c : ℕ → ℝ → X) (a b : ℕ → ℝ)
    (hc : ∀ᶠ n in 𝒰, S.IsCausalCurve (c n) (a n) (b n)) {x : X}
    (hx : Tendsto (fun n => c n (a n)) 𝒰 (𝓝 x)) :
    (∃ z, Tendsto (fun n => c n (b n)) 𝒰 (𝓝 z)) ∨ Nonempty (S.Chain 𝒰 c a b x) := by
  rcases quasiLimit 𝒰 c a b hc hx with ⟨z, hz, -⟩ | ⟨y, t, q, L, ρ, hy0, ht0, hρ, hlim, hbd, hrel,
    -, hend⟩
  · exact Or.inl ⟨z, hz⟩
  right
  have hR : ∀ j, y j ∈ (L j).R ∧ y (j + 1) ∈ (L j).R := fun j =>
    ⟨(L j).CB_sub_R (hρ j) (hrel j).1, (L j).CB_sub_R (hρ j) (hrel j).2.1⟩
  refine ⟨⟨y, t, fun j => radRho (L j).D ((L j).e (y j)) ((L j).e (y (j + 1))),
    fun j => (L j).gseg (hR j).1 (hR j).2 (hrel j).2.2.1 (hrel j).2.2.2, hy0, ht0, hlim,
    fun j => (hbd j).mono fun n h => ⟨h.1, h.2.1.le, h.2.2.1⟩, fun j ε hε => ?_, hend⟩⟩
  have hcont := ((L j).continuousOn_radRho (y j, y (j + 1)) ⟨(hR j).1, (hR j).2⟩).tendsto
  have hpair : Tendsto (fun n => (c n (t j n), c n (t (j + 1) n))) 𝒰
      (𝓝[(L j).R ×ˢ (L j).R] (y j, y (j + 1))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hlim j).prodMk_nhds (hlim (j + 1)), ?_⟩
    filter_upwards [hbd j] with n hn
    exact ⟨(L j).CB_sub_R (hρ j) (hn.2.2.2 _ ⟨le_rfl, hn.2.1.le⟩),
      (L j).CB_sub_R (hρ j) (hn.2.2.2 _ ⟨hn.2.1.le, le_rfl⟩)⟩
  have h1 := (hcont.comp hpair).eventually (gt_mem_nhds (lt_add_of_pos_right
    (radRho (L j).D ((L j).e (y j)) ((L j).e (y (j + 1)))) hε))
  filter_upwards [hbd j, hc, h1] with n hn hcn h1n
  have := ((L j).rel_of_segment hcn hn.1 hn.2.1.le hn.2.2.1 fun u hu =>
    (L j).CB_sub_R (hρ j) (hn.2.2.2 u hu)).2
  exact lt_of_le_of_lt this h1n

theorem properTime_split3 {c : ℝ → X} {a b s t u : ℝ} (hc : S.IsCausalCurve c a b) (h1 : a ≤ s)
    (h2 : s ≤ t) (h3 : t ≤ u) (h4 : u ≤ b) :
    S.properTime c s u = S.properTime c s t + S.properTime c t u := by
  rcases eq_or_lt_of_le (h2.trans h3) with h | h
  · have hst : s = t := le_antisymm h2 (h ▸ h3)
    subst hst; rw [← h]; simp [properTime]
  · exact S.properTime_split (hc.restrict h1 h h4) ⟨h2, h3⟩

namespace Chain

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}

/-- Accumulated length bounds along a chain. -/
theorem bound (ch : S.Chain 𝒰 c a b x) {a' : ℕ → ℝ}
    (hc : ∀ n, S.IsCausalCurve (c n) (a' n) (b n)) (ha : ∀ n, a' n ≤ a n) (k : ℕ) :
    ∀ j, k ≤ j → (∀ᶠ n in 𝒰, a n ≤ ch.t k n ∧ ch.t k n ≤ ch.t j n ∧ ch.t j n ≤ b n) ∧
      ∀ ε > 0, ∀ᶠ n in 𝒰, S.properTime (c n) (ch.t k n) (ch.t j n) <
        (∑ l ∈ Finset.Ico k j, ch.ℓ l) + ε := by
  intro j hkj
  induction j, hkj using Nat.le_induction with
  | base =>
    refine ⟨(ch.mono k).mono fun n h => ⟨h.1, le_rfl, h.2.1.trans h.2.2⟩, fun ε hε => ?_⟩
    exact Filter.Eventually.of_forall fun n => by simp [properTime, hε]
  | succ j hkj ih =>
    refine ⟨(ih.1.and (ch.mono j)).mono fun n h => ⟨h.1.1, h.1.2.1.trans h.2.2.1, h.2.2.2⟩,
      fun ε hε => ?_⟩
    filter_upwards [ih.1, ch.mono j, ih.2 (ε / 2) (half_pos hε), ch.len j (ε / 2) (half_pos hε)]
      with n h1 h2 h3 h4
    rw [properTime_split3 (hc n) ((ha n).trans h1.1) h1.2.1 h2.2.1 h2.2.2,
      Finset.sum_Ico_succ_top hkj]
    linarith

end Chain

/-- Reversal of an `S.rev`-segment. -/
noncomputable def GSeg.revS {u v : X} {ℓ : ℝ} (σ : S.rev.GSeg u v ℓ) : S.GSeg v u ℓ where
  γ := fun s => σ.γ (-1 * s + 1)
  J := (fun s => -1 * s + 1) ⁻¹' σ.J
  geo := (rev_isSpacetimeGeodesic.1 σ.geo).comp_affine S (by norm_num) 1
  sub := fun s hs => σ.sub ⟨by linarith [hs.2], by linarith [hs.1]⟩
  start := by simp [σ.stop]
  stop := by simp [σ.start]
  len := by
    have e : (fun s => σ.γ (-1 * s + 1)) = fun s => (fun t => σ.γ (t + 1)) (-s) :=
      funext fun s => by ring_nf
    rw [e]
    have h1 := S.properTime_comp_neg (fun t => σ.γ (t + 1)) (-1) 0
    have h2 := S.properTime_shift σ.γ 1 0 1
    norm_num at h1 h2
    rw [h1, h2]
    have := σ.len
    simpa using this
  cone := fun s hs => by
    rw [vel_comp_affine, neg_one_smul]
    have := σ.cone (-1 * s + 1) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [S.rev_cCone] at this
    exact this

theorem CLIn.of_rev {C : Set X} {x y : X} {ℓ : ℝ} (h : S.rev.CLIn C x y ℓ) : S.CLIn C y x ℓ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨c, a, b, hc, hca, hcb, hC, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨fun t => c (-t), -b, -a, hc.of_rev, by simp [hcb], by simp [hca],
      fun t ht => hC _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [S.properTime_comp_neg]; rfl

/-! ### Lines from one side of a chain -/

/-- **The chain of a nearly maximal family is a maximal geodesic** (one side). -/
theorem Chain.toGeodesic {C : ℕ → Set X} (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} (hc : ∀ n, S.IsCausalCurve (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTime (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {m : ℕ → ℝ} (hm : ∀ n, a n ≤ m n)
    {x : X} (ch : S.Chain 𝒰 c m b x)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D) (h0 : (0 : ℝ) ∈ D)
    (hG0 : G 0 = x) {μ : ℝ} (hμ : 0 < μ) (hvel : vel (E := E) G 0 = μ⁻¹ • vel (ch.seg 0).γ 0) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧ (∀ j, s j ∈ D ∧ G (s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, τ < s j) ∧ ∀ j, S.properTime G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
  classical
  -- maximality between vertices
  have hmaxP : ∀ k j, k < j → ¬ S.TL (ch.y k) (ch.y j) (∑ l ∈ Finset.Ico k j, ch.ℓ l) := by
    intro k j hkj
    obtain ⟨hT, hlen⟩ := ch.bound hc hm k j hkj.le
    exact not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰
      (hT.mono fun n h => ⟨(hm n).trans h.1, h.2.1, h.2.2⟩) (ch.lim k) (ch.lim j) hlen
  -- alignment at the vertices
  have halign : ∀ j, ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg (j + 1)).γ 0 = k • vel (ch.seg j).γ 1 := by
    intro j
    by_contra hno
    push Not at hno
    have h := corner_TL (ch.seg j) (ch.seg (j + 1)) fun k hk => hno k hk
    apply hmaxP j (j + 2) (by omega)
    rw [show j + 2 = j + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact h
  choose k hk hkv using halign
  set lam : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ) μ (fun j l => k j * l) j
  have hlam0 : lam 0 = μ := rfl
  have hlams : ∀ j, lam (j + 1) = k j * lam j := fun j => rfl
  have hlampos : ∀ j, 0 < lam j := by
    intro j; induction j with
    | zero => exact hμ
    | succ j ih => rw [hlams]; exact mul_pos (hk j) ih
  set s : ℕ → ℝ := fun j => ∑ l ∈ Finset.range j, lam l
  have hs0 : s 0 = 0 := by simp [s]
  have hss : ∀ j, s (j + 1) = s j + lam j := fun j => Finset.sum_range_succ _ _
  -- the reparametrised segments
  set ψ : ℕ → ℝ → X := fun j w => (ch.seg j).γ ((lam j)⁻¹ * w + -((lam j)⁻¹ * s j))
  set Jψ : ℕ → Set ℝ := fun j => (fun w => (lam j)⁻¹ * w + -((lam j)⁻¹ * s j)) ⁻¹' (ch.seg j).J
  have hψgeo : ∀ j, S.IsSpacetimeGeodesic (ψ j) (Jψ j) := fun j =>
    (ch.seg j).geo.comp_affine S (inv_ne_zero (hlampos j).ne') _
  have hpre : ∀ j u, (lam j)⁻¹ * (lam j * u + s j) + -((lam j)⁻¹ * s j) = u := fun j u => by
    field_simp [(hlampos j).ne']; ring
  have hmemJ : ∀ j u, u ∈ (ch.seg j).J → lam j * u + s j ∈ Jψ j := fun j u hu => by
    simp only [Jψ, mem_preimage, hpre]; exact hu
  have hψval : ∀ j u, ψ j (lam j * u + s j) = (ch.seg j).γ u := fun j u => by
    simp only [ψ, hpre]
  have hψvel : ∀ j u, vel (E := E) (ψ j) (lam j * u + s j) =
      (lam j)⁻¹ • vel (ch.seg j).γ u := fun j u => by
    simp only [ψ]; rw [vel_comp_affine, hpre]
  have hψ0 : ∀ j, ψ j (s j) = (ch.seg j).γ 0 := fun j => by
    have := hψval j 0; rwa [mul_zero, zero_add] at this
  have hψv0 : ∀ j, vel (E := E) (ψ j) (s j) = (lam j)⁻¹ • vel (ch.seg j).γ 0 := fun j => by
    have := hψvel j 0; rwa [mul_zero, zero_add] at this
  have hJ0 : ∀ j, s j ∈ Jψ j := fun j => by
    have := hmemJ j 0 ((ch.seg j).sub ⟨le_rfl, zero_le_one⟩); rwa [mul_zero, zero_add] at this
  have hs1 : ∀ j, lam j * 1 + s j = s (j + 1) := fun j => by rw [hss]; ring
  have hJ1 : ∀ j, s (j + 1) ∈ Jψ j := fun j => by
    have := hmemJ j 1 ((ch.seg j).sub ⟨zero_le_one, le_rfl⟩); rwa [hs1] at this
  -- the induction
  have hP : ∀ j, s j ∈ D ∧ G (s j) = ch.y j ∧
      vel (E := E) G (s j) = (lam j)⁻¹ • vel (ch.seg j).γ 0 := by
    intro j
    induction j with
    | zero => exact ⟨by rw [hs0]; exact h0, by rw [hs0, hG0, ch.y0], by rw [hs0, hvel, hlam0]⟩
    | succ j ih =>
      obtain ⟨hsD, hGs, hGv⟩ := ih
      obtain ⟨hJD, hEq⟩ := hG.extend (hψgeo j) (hJ0 j) hsD
        (by rw [hψ0, (ch.seg j).start, hGs]) (by rw [hψv0, hGv])
      refine ⟨hJD (hJ1 j), ?_, ?_⟩
      · rw [← hEq (hJ1 j), ← hs1, hψval, (ch.seg j).stop]
      · have hev : ψ j =ᶠ[𝓝 (s (j + 1))] G :=
          Filter.mem_of_superset ((hψgeo j).1.mem_nhds (hJ1 j)) fun w hw => hEq hw
        rw [← vel_congr_of_eventuallyEq hev, ← hs1, hψvel, hkv j, hlams, smul_smul]
        congr 1
        field_simp [(hlampos j).ne', (hk j).ne']
  have hext : ∀ j, Jψ j ⊆ D ∧ EqOn (ψ j) G (Jψ j) := fun j =>
    hG.extend (hψgeo j) (hJ0 j) (hP j).1 (by rw [hψ0, (ch.seg j).start, (hP j).2.1])
      (by rw [hψv0, (hP j).2.2])
  have hsmono : StrictMono s := strictMono_nat_of_lt_succ fun j => by
    rw [hss]; linarith [hlampos j]
  -- lengths of the pieces
  have hIcc : ∀ j, Icc (s j) (s (j + 1)) ⊆ Jψ j := by
    intro j w hw
    have e : (lam j)⁻¹ * w + -((lam j)⁻¹ * s j) = (lam j)⁻¹ * (w - s j) := by ring
    show (lam j)⁻¹ * w + -((lam j)⁻¹ * s j) ∈ (ch.seg j).J
    rw [e]
    refine (ch.seg j).sub ⟨mul_nonneg (inv_nonneg.2 (hlampos j).le) (by linarith [hw.1]), ?_⟩
    rw [inv_mul_le_iff₀ (hlampos j)]; rw [hss] at hw; linarith [hw.2]
  have hpiece : ∀ j, S.properTime G (s j) (s (j + 1)) = ch.ℓ j := by
    intro j
    have hle : s j ≤ s (j + 1) := (hsmono (Nat.lt_succ_self j)).le
    rw [← S.properTime_congr hle fun w hw => (hext j).2 (hIcc j hw)]
    have := S.properTime_comp_affine (ch.seg j).γ (inv_pos.2 (hlampos j)) (-((lam j)⁻¹ * s j)) 0 1
    have hl := (hlampos j).ne'
    have e1 : (0 - -((lam j)⁻¹ * s j)) / (lam j)⁻¹ = s j := by
      rw [div_eq_iff (inv_ne_zero hl)]; ring
    have e2 : (1 - -((lam j)⁻¹ * s j)) / (lam j)⁻¹ = s (j + 1) := by
      rw [div_eq_iff (inv_ne_zero hl), hss, add_mul, mul_inv_cancel₀ hl]; ring
    rw [e1, e2, (ch.seg j).len] at this
    exact this
  -- causality of `G`
  have hC0 : S.CCone (G 0) (vel G 0) := by
    have h1 : G 0 = (ch.seg 0).γ 0 := by rw [hG0, (ch.seg 0).start, ch.y0]
    rw [hvel, h1]
    exact ((ch.seg 0).cone 0 ⟨le_rfl, zero_le_one⟩).smul S (inv_pos.2 hμ)
  have hCD := hG.1.cCone_const S h0 hC0
  have hlen : ∀ j, S.properTime G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
    intro j
    induction j with
    | zero => rw [hs0]; simp [properTime]
    | succ j ih =>
      have hpos : 0 < s (j + 1) := by rw [← hs0]; exact hsmono (Nat.succ_pos j)
      have hsub : Icc 0 (s (j + 1)) ⊆ D := hG.1.2.1.Icc_subset h0 (hP (j + 1)).1
      have hcG := hG.1.isCausalCurve S hpos hsub fun w hw => hCD w (hsub hw)
      rw [S.properTime_split hcG ⟨by rw [← hs0]; exact hsmono.monotone (Nat.zero_le j),
        (hsmono (Nat.lt_succ_self j)).le⟩, ih, hpiece, Finset.sum_range_succ]
  refine ⟨s, hs0, hsmono, fun j => ⟨(hP j).1, (hP j).2.1⟩, fun τ hτ => ?_, hlen⟩
  by_contra hno
  push Not at hno
  have hbdd : BddAbove (range s) := ⟨τ, by rintro _ ⟨j, rfl⟩; exact hno j⟩
  have htend := tendsto_atTop_ciSup hsmono.monotone hbdd
  set s' := ⨆ j, s j
  have hs'τ : s' ≤ τ := ciSup_le hno
  have hs'0 : 0 ≤ s' := by rw [← hs0]; exact le_ciSup hbdd 0
  have hs'D : s' ∈ D := hG.1.2.1.Icc_subset h0 hτ ⟨hs'0, hs'τ⟩
  have hGc := (hG.1.continuousAt S hs'D).tendsto.comp htend
  exact ch.noLim ⟨G s', hGc.congr fun j => (hP j).2.1⟩

theorem corner_TL' {u w w' v : X} {ℓ₁ ℓ₂ : ℝ} (σ₁ : S.GSeg u w ℓ₁) (σ₂ : S.GSeg w' v ℓ₂)
    (hw : w = w') (hnot : ∀ c : ℝ, 0 < c → vel (E := E) σ₂.γ 0 ≠ c • vel σ₁.γ 1) :
    S.TL u v (ℓ₁ + ℓ₂) := by
  subst hw; exact corner_TL σ₁ σ₂ hnot

/-! ### No causal disconnection -/

theorem exists_bound_CLIn (hsc : ∀ z, S.StronglyCausalAt z) {K : Set X} (hK : IsCompact K)
    (x y : X) : ∃ B : ℝ, ∀ ℓ, S.CLIn K x y ℓ → ℓ ≤ B := by
  classical
  obtain ⟨Cv⟩ := S.exists_causalCover hK (fun z _ => hsc z)
  have hbd : ∀ κ : Fin Cv.F.card → Cv.F, ∃ B, ∀ z ∈ Cv.Ch x y κ, Cv.val x κ z ≤ B := fun κ => by
    obtain ⟨B, hB⟩ := (Cv.isCompact_Ch x y κ).bddAbove_image (Cv.continuousOn_val x y κ)
    exact ⟨B, fun z hz => hB ⟨z, hz, rfl⟩⟩
  choose B hB using hbd
  refine ⟨∑ κ, |B κ|, fun ℓ hℓ => ?_⟩
  rcases hℓ with ⟨-, rfl⟩ | ⟨c, a, b, hc, hca, hcb, hcK, rfl⟩
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · obtain ⟨κ, z, hz, hle⟩ := Cv.chain_of_curve hc hca hcb hcK
    calc S.properTime c a b ≤ Cv.val x κ z := hle
      _ ≤ B κ := hB κ z hz
      _ ≤ |B κ| := le_abs_self _
      _ ≤ ∑ κ', |B κ'| := Finset.single_le_sum (f := fun κ' => |B κ'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ κ)

/-- **HP (2.11), diamond form**: if `p ≪ q`, the causal diamond `J⁺(p) ∩ J⁻(q)` is compact and
strong causality holds on it, there is a maximal timelike geodesic from `p` to `q`. -/
theorem exists_maximal_geodesic_diamond {p q : X} (hpq : S.Chron p q)
    (hK : IsCompact (S.JFut {p} ∩ S.JPast {q}))
    (hsc : ∀ x ∈ S.JFut {p} ∩ S.JPast {q}, S.StronglyCausalAt x) :
    ∃ (v : E) (T : ℝ), 0 < T ∧ T ∈ S.geodDom p v ∧ S.geodAt p v T = q ∧
      (∀ t ∈ Icc 0 T, S.TCone (S.geodAt p v t) (vel (S.geodAt p v) t)) ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p → c b = q →
        S.properTime c a b ≤ S.properTime (S.geodAt p v) 0 T :=
  S.exists_maximal_geodesic hpq hK (fun _ _ _ hc hca hcb _ ht =>
    ⟨⟨p, rfl, hca ▸ hc.caus_of_mem le_rfl ht.1 ht.2⟩,
      ⟨q, rfl, hcb ▸ hc.caus_of_mem ht.1 ht.2 le_rfl⟩⟩) hsc

/-- **A strongly causal space-time in which every maximal causal geodesic has a pair of
conjugate points is not causally disconnected by a compact set.** -/
theorem no_causal_disconnection (hsc : ∀ z, S.StronglyCausalAt z)
    (hconj : ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
      (∀ t ∈ D, S.CCone (G t) (vel G t)) →
      ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁)
    {K : Set X} (hK : IsCompact K) {p q : ℕ → X} (hp : Tendsto p atTop (cocompact X))
    (hq : Tendsto q atTop (cocompact X)) (hpq : ∀ n, S.Chron (p n) (q n))
    (hmeet : ∀ n (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p n → c b = q n →
      ∃ t ∈ Icc a b, c t ∈ K) : False := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  set Ex := CompactExhaustion.choice X
  -- compact sets containing a connecting curve
  have hσ : ∀ n, ∃ N : ℕ, n ≤ N ∧ ∃ ℓ, S.CLIn (Ex N) (p n) (q n) ℓ := by
    intro n
    obtain ⟨σ, a, b, hσ, hσa, hσb⟩ := hpq n
    obtain ⟨M, hM⟩ := Ex.exists_superset_of_isCompact
      (isCompact_Icc.image_of_continuousOn hσ.continuousOn)
    exact ⟨max n M, le_max_left _ _, _, Or.inr ⟨σ, a, b, hσ.causal, hσa, hσb, fun t ht =>
      Ex.subset (le_max_right _ _) (hM ⟨t, ht, rfl⟩), rfl⟩⟩
  choose N hNn hσN using hσ
  set C : ℕ → Set X := fun n => Ex (N n)
  have hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n := by
    intro Q hQ
    obtain ⟨M, hM⟩ := Ex.exists_superset_of_isCompact hQ
    filter_upwards [eventually_ge_atTop M] with n hn
    exact hM.trans (Ex.subset (hn.trans (hNn n)))
  -- nearly maximal curves
  have hnm : ∀ n, ∃ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b ∧ c a = p n ∧ c b = q n ∧
      (∀ t ∈ Icc a b, c t ∈ C n) ∧
      ∀ ℓ, S.CLIn (C n) (p n) (q n) ℓ → ℓ < S.properTime c a b + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨B, hB⟩ := exists_bound_CLIn hsc (Ex.isCompact (N n)) (p n) (q n)
    set A := {ℓ | S.CLIn (C n) (p n) (q n) ℓ}
    have hAne : A.Nonempty := hσN n
    have hAb : BddAbove A := ⟨B, fun ℓ h => hB ℓ h⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ℓ, hℓA, hℓ⟩ := exists_lt_of_lt_csSup hAne (show sSup A - 1 / ((n : ℝ) + 1) < sSup A
      by linarith)
    rcases hℓA with ⟨heq, -⟩ | ⟨c, a, b, hc, hca, hcb, hcC, rfl⟩
    · exact absurd (heq ▸ hpq n) (hsc _).not_chron_self
    · exact ⟨c, a, b, hc, hca, hcb, hcC, fun ℓ' hℓ' => by have := le_csSup hAb hℓ'; linarith⟩
  choose c a b hc hca hcb hcC hmax using hnm
  have hmK : ∀ n, ∃ t ∈ Icc (a n) (b n), c n t ∈ K := fun n =>
    hmeet n (c n) (a n) (b n) (hc n) (hca n) (hcb n)
  choose m hm hmK using hmK
  -- the ultrafilter and the limit point
  set 𝒰 := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨x, -, hx⟩ := exists_tendsto_of_eventually_mem 𝒰 hK (Filter.Eventually.of_forall hmK)
  have hesc : ∀ {r : ℕ → X}, Tendsto r atTop (cocompact X) → ¬ ∃ z, Tendsto r 𝒰 (𝓝 z) := by
    rintro r hr ⟨z, hz⟩
    obtain ⟨Q, hQc, hQ⟩ := exists_compact_mem_nhds z
    obtain ⟨n, h1n, h2n⟩ := ((hz.eventually_mem hQ).and
      ((hr.eventually hQc.compl_mem_cocompact).filter_mono h𝒰)).exists
    exact h2n h1n
  have hmb : ∀ᶠ n in 𝒰, m n < b n := by
    filter_upwards [(hq.eventually hK.compl_mem_cocompact).filter_mono h𝒰] with n hn
    exact lt_of_le_of_ne (hm n).2 fun h => hn (by rw [← hcb n, ← h]; exact hmK n)
  have ham : ∀ᶠ n in 𝒰, a n < m n := by
    filter_upwards [(hp.eventually hK.compl_mem_cocompact).filter_mono h𝒰] with n hn
    exact lt_of_le_of_ne (hm n).1 fun h => hn (by rw [← hca n, h]; exact hmK n)
  -- the future chain
  have hchF : Nonempty (S.Chain 𝒰 c m b x) := by
    rcases quasiLimit_chain 𝒰 c m b (hmb.mono fun n h => (hc n).restrict (hm n).1 h le_rfl) hx
      with ⟨z, hz⟩ | h
    · exact absurd ⟨z, by simpa [hcb] using hz⟩ (hesc hq)
    · exact h
  obtain ⟨chF⟩ := hchF
  -- the past chain (time reversal)
  set c' : ℕ → ℝ → X := fun n t => c n (-t)
  have hchP : Nonempty (S.rev.Chain 𝒰 c' (fun n => -m n) (fun n => -a n) x) := by
    rcases S.rev.quasiLimit_chain 𝒰 c' (fun n => -m n) (fun n => -a n)
      (ham.mono fun n h => ((hc n).restrict le_rfl h (hm n).2).reverse)
      (by simpa [c'] using hx) with ⟨z, hz⟩ | h
    · exact absurd ⟨z, by simpa [c', hca] using hz⟩ (hesc hp)
    · exact h
  obtain ⟨chP⟩ := hchP
  have hcR : ∀ n, S.rev.IsCausalCurve (c' n) (-b n) (-a n) := fun n => (hc n).reverse
  have hcaR : ∀ n, c' n (-b n) = q n := fun n => by simp [c', hcb]
  have hcbR : ∀ n, c' n (-a n) = p n := fun n => by simp [c', hca]
  have hcCR : ∀ n, ∀ t ∈ Icc (-b n) (-a n), c' n t ∈ C n := fun n t ht =>
    hcC n (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hptR : ∀ n s t, S.rev.properTime (c' n) s t = S.properTime (c n) (-t) (-s) := by
    intro n s t
    have := S.properTime_comp_neg (c n) (-t) (-s)
    simp only [neg_neg] at this
    simp only [rev_properTime, c']; exact this
  have hmaxR : ∀ n ℓ, S.rev.CLIn (C n) (q n) (p n) ℓ →
      ℓ < S.rev.properTime (c' n) (-b n) (-a n) + 1 / ((n : ℝ) + 1) := fun n ℓ hℓ => by
    rw [hptR, neg_neg, neg_neg]; exact hmax n ℓ hℓ.of_rev
  -- maximality between past and future vertices
  have hmix : ∀ i j, ¬ S.TL (chP.y i) (chF.y j)
      ((∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l) := by
    intro i j
    obtain ⟨hTP, hlenP⟩ := chP.bound hcR (fun n => neg_le_neg (hm n).2) 0 i (Nat.zero_le i)
    obtain ⟨hTF, hlenF⟩ := chF.bound hc (fun n => (hm n).1) 0 j (Nat.zero_le j)
    have htP0 : ∀ n, chP.t 0 n = -m n := fun n => by rw [chP.t0]
    have htF0 : ∀ n, chF.t 0 n = m n := fun n => by rw [chF.t0]
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    refine not_TL_of_nearMax hC hc hca hcb hcC hmax 𝒰 h𝒰 (T₁ := fun n => -(chP.t i n))
      (T₂ := chF.t j) ?_ ?_ (chF.lim j) ?_
    · filter_upwards [hTP, hTF] with n h1 h2
      rw [htP0] at h1; rw [htF0] at h2
      exact ⟨by linarith [h1.2.2], by linarith [h1.2.1, h2.2.1], h2.2.2⟩
    · simpa [c'] using chP.lim i
    · intro ε hε
      filter_upwards [hTP, hTF, hlenP (ε / 2) (half_pos hε), hlenF (ε / 2) (half_pos hε)]
        with n h1 h2 h3 h4
      rw [htP0] at h1 h3; rw [htF0] at h2 h4
      rw [hptR, neg_neg] at h3
      rw [properTime_split3 (hc n) (by linarith [h1.2.2]) (by linarith [h1.2.1]) h2.2.1 h2.2.2]
      linarith
  -- alignment at `x`
  set σP := (chP.seg 0).revS
  obtain ⟨k, hk, hkv⟩ : ∃ k : ℝ, 0 < k ∧ vel (E := E) (chF.seg 0).γ 0 = k • vel σP.γ 1 := by
    by_contra hno
    push Not at hno
    have h := corner_TL' σP (chF.seg 0) (chP.y0.trans chF.y0.symm) fun k hk => hno k hk
    apply hmix 1 1
    simpa using h
  -- the limit geodesic
  set v := vel (E := E) (chF.seg 0).γ 0
  have hvC : S.CCone x v := by
    have := (chF.seg 0).cone 0 ⟨le_rfl, zero_le_one⟩
    have h1 : (chF.seg 0).γ 0 = x := (chF.seg 0).start.trans chF.y0
    rwa [h1] at this
  set κv := (S.met x).g (chartAt E x x) v v
  set μ : ℝ := if κv < 0 then Real.sqrt (-κv) else 1
  have hμ : 0 < μ := by
    simp only [μ]; split_ifs with h
    · exact Real.sqrt_pos.2 (by linarith)
    · exact one_pos
  set w := μ⁻¹ • v
  obtain ⟨h0, hG0, hGv, hGmax, -⟩ := S.geodAt_spec x w
  set G := S.geodAt x w
  set D := S.geodDom x w
  obtain ⟨sF, hsF0, hsFm, hsFv, hsFcof, hsFlen⟩ :=
    chF.toGeodesic hC hc hca hcb hcC hmax h𝒰 (fun n => (hm n).1) hGmax h0 hG0 hμ hGv
  -- the past side
  have hG'max := hGmax.reverse
  have hσPv : vel (E := E) σP.γ 1 = -vel (chP.seg 0).γ 0 := by
    show vel (fun s => (chP.seg 0).γ (-1 * s + 1)) 1 = _
    rw [vel_comp_affine]; norm_num
  have hμ' : 0 < μ / k := div_pos hμ hk
  have hG'v : vel (E := E) (fun u => G (-u)) 0 = (μ / k)⁻¹ • vel (chP.seg 0).γ 0 := by
    rw [vel_comp_neg, neg_zero, hGv]
    have : vel (E := E) (chP.seg 0).γ 0 = -(k⁻¹ • v) := by
      rw [show v = k • vel σP.γ 1 from hkv, hσPv]
      simp only [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [this, smul_neg, smul_smul]
    have e : (μ / k)⁻¹ * k⁻¹ = μ⁻¹ := by field_simp
    rw [e]
  obtain ⟨sP, hsP0, hsPm, hsPv, hsPcof, hsPlen⟩ :=
    chP.toGeodesic hC hcR hcaR hcbR hcCR hmaxR h𝒰 (fun n => neg_le_neg (hm n).2) hG'max
      (by simpa using h0) (by simpa using hG0) hμ' hG'v
  -- causal character along `G`
  have hC0 : S.CCone (G 0) (vel G 0) := by rw [hG0, hGv]; exact hvC.smul S (inv_pos.2 hμ)
  have hCD : ∀ t ∈ D, S.CCone (G t) (vel G t) := hGmax.1.cCone_const S h0 hC0
  obtain ⟨t₀, ht₀, t₁, ht₁, h01, hcj⟩ := hconj G D hGmax hCD
  obtain ⟨j, hj⟩ := hsFcof t₁ ht₁
  obtain ⟨i, hi⟩ := hsPcof (-t₀) (by simpa using ht₀)
  have hPi : -sP i ∈ D := by simpa using (hsPv i).1
  have hPy : G (-sP i) = chP.y i := (hsPv i).2
  have hFj : sF j ∈ D := (hsFv j).1
  have hFy : G (sF j) = chF.y j := (hsFv j).2
  have hlt : -sP i < sF j := by linarith
  have hsub : Icc (-sP i) (sF j) ⊆ D := hGmax.1.2.1.Icc_subset hPi hFj
  have hcG := hGmax.1.isCausalCurve S hlt hsub fun t ht => hCD t (hsub ht)
  have hsP_nn : 0 ≤ sP i := by rw [← hsP0]; exact hsPm.monotone (Nat.zero_le i)
  have hsF_nn : 0 ≤ sF j := by rw [← hsF0]; exact hsFm.monotone (Nat.zero_le j)
  have hlenG : S.properTime G (-sP i) (sF j) =
      (∑ l ∈ Finset.range i, chP.ℓ l) + ∑ l ∈ Finset.range j, chF.ℓ l := by
    rw [S.properTime_split hcG ⟨by linarith, hsF_nn⟩, hsFlen, ← hsPlen i]
    have := S.properTime_comp_neg G (-sP i) 0
    simp only [neg_neg, neg_zero] at this
    rw [rev_properTime, this]
  have hfut : ∀ t ∈ Icc (-sP i) (sF j), S.IsFutureVec (G t) (vel G t) :=
    fun t ht => (hCD t (hsub ht)).2.2
  have hgA0 : S.gA G (vel G) (vel G) 0 = μ⁻¹ * μ⁻¹ * κv := by
    simp only [gA]; rw [hG0, hGv]
    simp [w, map_smul, smul_apply, smul_eq_mul, κv]; ring
  by_cases hT : κv < 0
  · -- timelike case: unit speed
    have hμ2 : μ * μ = -κv := by
      simp only [μ, if_pos hT]; exact Real.mul_self_sqrt (by linarith)
    have hunit : ∀ t ∈ Icc (-sP i) (sF j), S.gA G (vel G) (vel G) t = -1 := by
      intro t ht
      rw [hGmax.1.gA_vel_const S (hsub ht) h0, hgA0]
      field_simp
      linarith
    obtain ⟨cc, hcc, hcca, hccb, hlong⟩ := S.exists_longer_curve_of_conjugate hGmax.1 hsub
      (by linarith) hj hcj hunit hfut
    apply hmix i j
    rw [← hlenG, ← hPy, ← hFy]
    exact ⟨cc, -sP i, sF j, hcc, hcca, hccb, hlong⟩
  · -- null case
    have hκ0 : κv = 0 := le_antisymm hvC.2.1 (not_lt.1 hT)
    have hnull : S.gA G (vel G) (vel G) t₀ = 0 := by
      rw [hGmax.1.gA_vel_const S ht₀ h0, hgA0, hκ0, mul_zero]
    have hne0 : vel (E := E) G t₀ ≠ 0 :=
      hGmax.1.vel_ne_zero S h0 (by rw [hGv]; exact smul_ne_zero (inv_ne_zero hμ.ne') hvC.1) ht₀
    have hchr := S.chron_of_conjugate_null hGmax.1 hsub (by linarith) hj hcj hnull hne0 hfut
    have hzero : S.properTime G (-sP i) (sF j) = 0 := by
      rw [hGmax.1.properTime_eq S hlt.le hsub, hGmax.1.gA_vel_const S hPi h0, hgA0, hκ0]; simp
    apply hmix i j
    rw [← hlenG, hzero, ← hPy, ← hFy]
    exact TL_of_chron hchr

end LorentzSpacetime

end SingularityLab.Geometry
