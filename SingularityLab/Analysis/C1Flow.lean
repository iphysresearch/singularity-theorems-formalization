import SingularityLab.Analysis.C1FlowVar

/-!
# SG-21 D (analysis): the common local `C¹` flow of a `C¹` vector field

For `f ∈ C¹` on an open `W` of a finite-dimensional real normed space, any `x₀ ∈ W` and any
`t₀ : ℝ`, `exists_c1_flow` gives `ε > 0`, an open `V ∋ x₀` (`V ⊆ W`) and `Φ : ℝ × F → F` such that,
on the **common** box `Ioo (t₀−ε) (t₀+ε) ×ˢ V`:

* `Φ(t₀,z) = z`, `Φ(t,z) ∈ W`, `∂_tΦ(t,z) = f(Φ(t,z))` (actual `HasDerivAt`);
* `Φ` is jointly `C¹` in `(t, z)`;
* uniqueness on the whole common open interval for every solution with the same initial value;
* the actual Fréchet derivative `fderiv (q ↦ Φ(t,q)) z` exists, is continuous on the box, equals
  `Id` at `t₀` and solves `∂_t (fderiv … z h) = Df(Φ(t,z)) (fderiv … z h)`;
* `DΦ(t,z)(δ,h) = δ • f(Φ(t,z)) + fderiv (q ↦ Φ(t,q)) z h`.

Proof: Mathlib's Picard–Lindelöf flow on a common ball (`C1FlowLocal`), the linearization `Y`
along each actual solution and the Grönwall first-variation estimates (`C1FlowVar`) show that `Y`
**is** the Fréchet derivative of the flow in the data and is jointly continuous; the time
derivative is `f ∘ Φ`; continuous partial derivatives give the joint derivative and `C¹`.
Only `f ∈ C¹` is used (no second derivative, no symmetry of mixed partials).
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Metric Filter Topology
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace LocalFlowData

variable {f : F → F} {W : Set F} {x₀ : F} {t₀ R r T C : ℝ} {α : F → ℝ → F} {L' : ℝ≥0}
  {Y : F → ℝ → F →L[ℝ] F}

/-- `Y x t` is the actual Fréchet derivative of `y ↦ α y t` at every interior initial point. -/
theorem hasFDerivAt_data (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ ball x₀ r) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    HasFDerivAt (fun y => α y t) (Y x t) x := by
  have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  obtain ⟨δ, hδ, h⟩ := D.deriv_estimate hc
  filter_upwards [ball_mem_nhds x hδ, isOpen_ball.mem_nhds hx] with y hy hy'
  exact h x hxc y (ball_subset_closedBall hy') (by rwa [mem_ball, dist_eq_norm] at hy) t ht

/-- Joint continuity of the flow on the closed box. -/
theorem continuousOn_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContinuousOn (fun p : ℝ × F => α p.2 p.1) (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r) := by
  have h : ContinuousOn (fun q : F × ℝ => α q.1 q.2) (closedBall x₀ r ×ˢ Icc (t₀ - T) (t₀ + T)) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith (fun q : F × ℝ => α q.1 q.2) L'
      (fun x hx => fun t ht => (D.deriv x hx t ht).continuousWithinAt) (fun t ht => D.lip t ht)
  exact h.comp continuous_swap.continuousOn (fun p hp => ⟨hp.2, hp.1⟩)

/-- Joint continuity of the linearization on the closed box. -/
theorem continuousOn_Y (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContinuousOn (fun p : ℝ × F => Y p.2 p.1) (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht, hx⟩ θ hθ
  obtain ⟨δ, hδ, h⟩ := D.Y_estimate (half_pos hθ)
  have hct : ContinuousWithinAt (Y x) (Icc (t₀ - T) (t₀ + T)) t :=
    (D.Yderiv x hx t ht).continuousWithinAt
  obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 hct (θ / 2) (half_pos hθ)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  rintro ⟨s, y⟩ ⟨hs, hy⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 : ‖Y y s - Y x s‖ ≤ θ / 2 :=
    h x hx y hy (by rw [← dist_eq_norm]; exact lt_of_lt_of_le hd.2 (min_le_left _ _)) s hs
  have h2 : dist (Y x s) (Y x t) < θ / 2 := hη' hs (lt_of_lt_of_le hd.1 (min_le_right _ _))
  calc dist (Y y s) (Y x t) ≤ dist (Y y s) (Y x s) + dist (Y x s) (Y x t) := dist_triangle _ _ _
    _ < θ := by rw [dist_eq_norm (Y y s)]; linarith

theorem hasDerivAt_alpha (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasDerivAt (α x) (f (α x t)) t :=
  (D.deriv x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **Joint derivative** `DΦ(t,x)(δ,h) = δ • f(α x t) + Y x t h` at interior points. -/
theorem hasFDerivAt_joint (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {t : ℝ} {x : F}
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (hx : x ∈ ball x₀ r) :
    HasFDerivAt (fun p : ℝ × F => α p.2 p.1)
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) (t, x) := by
  have hxc : x ∈ closedBall x₀ r := ball_subset_closedBall hx
  have htc : t ∈ Icc (t₀ - T) (t₀ + T) := Ioo_subset_Icc_self ht
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hc2 : 0 < c / 2 := half_pos hc
  set box := Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r
  have hfc : ContinuousOn (fun p : ℝ × F => f (α p.2 p.1)) box :=
    D.c1.continuousOn.comp D.continuousOn_alpha (fun p hp => D.mem_W hp.2 hp.1)
  have hbox : box ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2)
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
  have hcont : ContinuousAt (fun p : ℝ × F => f (α p.2 p.1)) (t, x) :=
    (hfc (t, x) ⟨htc, hxc⟩).continuousAt hbox
  have hN : box ∩ {p | dist (f (α p.2 p.1)) (f (α x t)) < c / 2} ∈ 𝓝 (t, x) :=
    inter_mem hbox (hcont.preimage_mem_nhds (ball_mem_nhds _ hc2))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, hdel⟩ := D.deriv_estimate hc2
  filter_upwards [ball_mem_nhds (t, x) (lt_min hη hδ)] with q hq
  obtain ⟨s, y⟩ := q
  rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hq
  obtain ⟨⟨hst, -⟩, ⟨hyη, hyδ⟩⟩ := hq
  have hyc : y ∈ closedBall x₀ r := (hηsub (show (s, y) ∈ ball (t, x) η by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hst, hyη⟩)).1.2
  -- the segment between `t` and `s`, at the initial point `y`
  have hseg : ∀ u ∈ uIcc t s, (u, y) ∈ box ∩ {p | dist (f (α p.2 p.1)) (f (α x t)) < c / 2} := by
    intro u hu
    apply hηsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_le_of_lt ?_ hst, hyη⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t s with h | h
    · rw [uIcc_of_le h] at hu
      rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
    · rw [uIcc_of_ge h] at hu
      rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
  have hsegI : uIcc t s ⊆ Icc (t₀ - T) (t₀ + T) := fun u hu => (hseg u hu).1.1
  set g₁ : ℝ → F := fun u => α y u - u • f (α x t)
  have hg₁ : ∀ u ∈ uIcc t s, HasDerivWithinAt g₁ (f (α y u) - f (α x t)) (uIcc t s) u := by
    intro u hu
    have h1 := ((D.deriv y hyc u (hsegI hu)).mono hsegI).sub
      (((hasDerivAt_id u).smul_const (f (α x t))).hasDerivWithinAt (s := uIcc t s))
    exact h1.congr_deriv (by simp)
  have hg₁b : ∀ u ∈ uIcc t s, ‖f (α y u) - f (α x t)‖ ≤ c / 2 := fun u hu => by
    have := (hseg u hu).2
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have hmv := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hg₁ hg₁b
    left_mem_uIcc right_mem_uIcc
  have hdata := hdel x hxc y hyc (by rwa [← dist_eq_norm]) t htc
  have hsplit : α y s - α x t -
      ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (f (α x t)) +
        (Y x t).comp (ContinuousLinearMap.snd ℝ ℝ F)) ((s, y) - (t, x)) =
      (g₁ s - g₁ t) + (α y t - α x t - Y x t (y - x)) := by
    simp only [g₁, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Prod.fst_sub, Prod.snd_sub, sub_smul]
    abel
  show ‖α y s - α x t - _‖ ≤ c * ‖(s, y) - (t, x)‖
  rw [hsplit]
  have hn1 : ‖s - t‖ ≤ ‖(s, y) - (t, x)‖ := norm_fst_le ((s, y) - (t, x))
  have hn2 : ‖y - x‖ ≤ ‖(s, y) - (t, x)‖ := norm_snd_le ((s, y) - (t, x))
  calc ‖(g₁ s - g₁ t) + (α y t - α x t - Y x t (y - x))‖
      ≤ ‖g₁ s - g₁ t‖ + ‖α y t - α x t - Y x t (y - x)‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖s - t‖ + c / 2 * ‖y - x‖ := add_le_add hmv hdata
    _ ≤ c / 2 * ‖(s, y) - (t, x)‖ + c / 2 * ‖(s, y) - (t, x)‖ := by gcongr
    _ = c * ‖(s, y) - (t, x)‖ := by ring

/-- **Joint `C¹`** of the flow on the open box. -/
theorem contDiffOn_flow (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) :
    ContDiffOn ℝ 1 (fun p : ℝ × F => α p.2 p.1) (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) := by
  have hopen : IsOpen (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) := isOpen_Ioo.prod isOpen_ball
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun p hp => (D.hasFDerivAt_joint hp.1 hp.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  have hsub : Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r ⊆ Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ r :=
    prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hfc : ContinuousOn (fun p : ℝ × F => f (α p.2 p.1))
      (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (D.c1.continuousOn.comp D.continuousOn_alpha (fun p hp => D.mem_W hp.2 hp.1)).mono hsub
  have h1 : ContinuousOn (fun p : ℝ × F => (ContinuousLinearMap.fst ℝ ℝ F).smulRight
      (f (α p.2 p.1))) (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (ContinuousLinearMap.smulRightL ℝ (ℝ × F) F (ContinuousLinearMap.fst ℝ ℝ F)).continuous.comp_continuousOn hfc
  have h2 : ContinuousOn (fun p : ℝ × F => (Y p.2 p.1).comp (ContinuousLinearMap.snd ℝ ℝ F))
      (Ioo (t₀ - T) (t₀ + T) ×ˢ ball x₀ r) :=
    (D.continuousOn_Y.mono hsub).clm_comp continuousOn_const
  exact (h1.add h2).congr fun p hp => (D.hasFDerivAt_joint hp.1 hp.2).fderiv

/-- Local uniqueness at a parameter where a solution meets the flow. -/
theorem eventuallyEq_of_solution (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {σ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J)
    (hσ : ∀ t ∈ J, HasDerivAt σ (f (σ t)) t) {t : ℝ} (htJ : t ∈ J)
    (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) (heq : σ t = α x t) : σ =ᶠ[𝓝 t] α x := by
  have hq : α x t ∈ W := D.mem_W hx (Ioo_subset_Icc_self ht)
  obtain ⟨K, s, hs, hK⟩ := (D.c1.contDiffAt (D.isOpen.mem_nhds hq)).exists_lipschitzOnWith
  have hs' : s ∈ 𝓝 (σ t) := by rw [heq]; exact hs
  apply ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => s) (K := K)
    (Eventually.of_forall fun _ => hK)
  · filter_upwards [hJ.mem_nhds htJ, (hσ t htJ).continuousAt.preimage_mem_nhds hs'] with u hu hus
    exact ⟨hσ u hu, hus⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht,
      (D.hasDerivAt_alpha hx ht).continuousAt.preimage_mem_nhds hs] with u hu hus
    exact ⟨D.hasDerivAt_alpha hx hu, hus⟩
  · exact heq

/-- **Uniqueness on the whole common open interval.** -/
theorem eqOn_of_solution (D : LocalFlowData f W x₀ t₀ R r T C α L' Y) {x : F}
    (hx : x ∈ closedBall x₀ r) {σ : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (ht₀ : t₀ ∈ J) (hσ0 : σ t₀ = x) (hσ : ∀ t ∈ J, HasDerivAt σ (f (σ t)) t) :
    EqOn σ (α x) (J ∩ Ioo (t₀ - T) (t₀ + T)) := by
  set P := J ∩ Ioo (t₀ - T) (t₀ + T)
  have hPo : IsOpen P := hJ.inter isOpen_Ioo
  have hPc : IsPreconnected P := by
    rw [isPreconnected_iff_ordConnected] at hJc ⊢
    exact hJc.inter ordConnected_Ioo
  have ht₀P : t₀ ∈ P := ⟨ht₀, by constructor <;> linarith [D.hT]⟩
  set u := {t | σ =ᶠ[𝓝 t] α x}
  have hcont : ContinuousOn (fun s => σ s - α x s) P := fun t ht =>
    ((hσ t ht.1).continuousAt.sub (D.hasDerivAt_alpha hx ht.2).continuousAt).continuousWithinAt
  set v := P ∩ (fun s => σ s - α x s) ⁻¹' {0}ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv : IsOpen v := hcont.isOpen_inter_preimage hPo isOpen_compl_singleton
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro t htu htv
    exact htv.2 (by simp [htu.self_of_nhds])
  have hcover : P ⊆ u ∪ v := by
    intro t ht
    by_cases h : σ t = α x t
    · exact Or.inl (D.eventuallyEq_of_solution hx hJ hσ ht.1 ht.2 h)
    · exact Or.inr ⟨ht, by simpa [sub_eq_zero] using h⟩
  have hne : (P ∩ u).Nonempty :=
    ⟨t₀, ht₀P, D.eventuallyEq_of_solution hx hJ hσ ht₀ ht₀P.2 (by rw [hσ0, D.init x hx])⟩
  have hsub := hPc.subset_left_of_subset_union hu hv hdisj hcover hne
  exact fun t ht => (hsub ht).self_of_nhds

end LocalFlowData

/-- **Common local `C¹` flow** of a `C¹` vector field (all conclusions on one common box). -/
theorem exists_c1_flow {f : F → F} {W : Set F} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f W)
    {x₀ : F} (hx₀ : x₀ ∈ W) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ V : Set F, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ W ∧ ∃ Φ : ℝ × F → F,
      (∀ z ∈ V, Φ (t₀, z) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        Φ (t, z) ∈ W ∧ HasDerivAt (fun τ => Φ (τ, z)) (f (Φ (t, z))) t) ∧
      ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, ∀ (σ : ℝ → F) (J : Set ℝ), IsOpen J → IsPreconnected J → t₀ ∈ J →
        σ t₀ = z → (∀ t ∈ J, HasDerivAt σ (f (σ t)) t) →
        EqOn σ (fun t => Φ (t, z)) (J ∩ Ioo (t₀ - ε) (t₀ + ε))) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
        HasFDerivAt (fun q => Φ (t, q)) (fderiv ℝ (fun q => Φ (t, q)) z) z) ∧
      ContinuousOn (fun p : ℝ × F => fderiv ℝ (fun q => Φ (p.1, q)) p.2)
        (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) ∧
      (∀ z ∈ V, fderiv ℝ (fun q => Φ (t₀, q)) z = ContinuousLinearMap.id ℝ F) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : F,
        HasDerivAt (fun τ => fderiv ℝ (fun q => Φ (τ, q)) z h)
          (fderiv ℝ f (Φ (t, z)) (fderiv ℝ (fun q => Φ (t, q)) z h)) t) ∧
      (∀ p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, HasFDerivAt Φ (fderiv ℝ Φ p) p ∧
        ∀ (δ : ℝ) (h : F), fderiv ℝ Φ p (δ, h) = δ • f (Φ p) + fderiv ℝ (fun q => Φ (p.1, q)) p.2 h) := by
  obtain ⟨R, r, T, C, α, L', Y, D⟩ := exists_localFlowData hW hf hx₀ t₀
  have hx₀r : x₀ ∈ ball x₀ r := mem_ball_self D.hr
  have hrW : ball x₀ r ⊆ W := fun z hz =>
    D.hRW (closedBall_subset_closedBall D.hrR.le (ball_subset_closedBall hz))
  have ht₀c : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith [D.hT], by linarith [D.hT]⟩
  have hfd : ∀ z ∈ ball x₀ r, ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      fderiv ℝ (fun q => α q t) z = Y z t := fun z hz t ht => (D.hasFDerivAt_data hz ht).fderiv
  refine ⟨T, D.hT, ball x₀ r, isOpen_ball, hx₀r, hrW, fun p => α p.2 p.1,
    fun z hz => D.init z (ball_subset_closedBall hz), fun z hz t ht => ⟨D.mem_W
      (ball_subset_closedBall hz) (Ioo_subset_Icc_self ht),
      D.hasDerivAt_alpha (ball_subset_closedBall hz) ht⟩, D.contDiffOn_flow,
    fun z hz σ J hJ hJc ht₀ hσ0 hσ => D.eqOn_of_solution (ball_subset_closedBall hz) hJ hJc ht₀ hσ0 hσ,
    fun z hz t ht => ?_, ?_, fun z hz => ?_, fun z hz t ht h => ?_, fun p hp => ?_⟩
  · exact (D.hasFDerivAt_data hz (Ioo_subset_Icc_self ht)).differentiableAt.hasFDerivAt
  · refine (D.continuousOn_Y.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)).congr
      fun p hp => hfd p.2 hp.2 p.1 (Ioo_subset_Icc_self hp.1)
  · show fderiv ℝ (fun q => α q t₀) z = _
    rw [hfd z hz t₀ ht₀c, D.Yinit z (ball_subset_closedBall hz)]
  · have hzc := ball_subset_closedBall hz
    have hY := ((D.Yderiv z hzc t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).clm_apply (hasDerivAt_const t h)
    have hev : (fun τ => fderiv ℝ (fun q => α q τ) z h) =ᶠ[𝓝 t] fun τ => Y z τ h := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      rw [hfd z hz τ (Ioo_subset_Icc_self hτ)]
    show HasDerivAt (fun τ => fderiv ℝ (fun q => α q τ) z h)
      (fderiv ℝ f (α z t) (fderiv ℝ (fun q => α q t) z h)) t
    rw [hfd z hz t (Ioo_subset_Icc_self ht)]
    refine (hY.congr_deriv ?_).congr_of_eventuallyEq hev
    simp
  · obtain ⟨t, z⟩ := p
    have hJ := D.hasFDerivAt_joint hp.1 hp.2
    refine ⟨hJ.differentiableAt.hasFDerivAt, fun δ h => ?_⟩
    rw [hJ.fderiv]
    show _ = δ • f (α z t) + fderiv ℝ (fun q => α q t) z h
    rw [hfd z hp.2 t (Ioo_subset_Icc_self hp.1)]
    simp

end SingularityLab.Analysis
