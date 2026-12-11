import SingularityLab.Geometry.C2HP1970Statement
import SingularityLab.Geometry.C2GeodesicFuture
import SingularityLab.Geometry.SpacelikeLocal

/-!
Actual C² exit of a nonnormal null geodesic from the SAME
embedded carrier. The only results reused from the smooth SpacelikeLocal module are the
metric-independent scalar lemmas `eventually_quad_neg` and `eventually_lin_neg`.
All exp/log, geodesic, metric, time field, cone and Chron objects below are the actual C² ones.
The existing normal field ell supplies the spacelike surface's local regularity; NO normality
of the tested vector k is assumed. No GH, chronology, completeness or global-flow input.
-/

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

/-- A nonnormal future null direction from an actual local spacelike surface enters the
chronological future of that SAME carrier immediately. -/
theorem c2_exit_of_nonnormal {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {k : E} (hk : gBase S σ u₀ k k = 0)
    (hkf : S.IsFutureVecC2 (σ u₀) k)
    {w : Fin d → ℝ} (hw : gBase S σ u₀ k (surfTan σ u₀ w) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ C.parameterDomain,
      S.C2Chron (σ u) (S.maxGeo (σ u₀) k 0 t) := by
  classical
  let p := σ u₀
  let e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  let M := S.metric e he
  let φ := surfRead (E := E) σ u₀
  let γ := S.maxGeo p k 0
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
  change γ 0 = p at hp
  change vel (E := E) γ 0 = k at hv
  have hpsrc : p ∈ e.source := mem_chart_source E p
  have hsrc : γ 0 ∈ e.source := by rw [hp]; exact hpsrc
  have hγe : HasDerivAt (fun t => e (γ t)) k 0 := by
    have h := hm.1.hasDerivAt_chart S h0 he hsrc
    have hv' : deriv (fun t => e (γ t)) 0 = k := by
      simpa only [vel, hp, γ, e] using hv
    exact h.congr_deriv (h.deriv.symm.trans hv')
  have hγ0 : e (γ 0) = φ u₀ := by rw [hp]; rfl
  have hφ0 : φ u₀ = e p := rfl
  change M.g (φ u₀) k k = 0 at hk
  change M.g (φ u₀) (S.timeField e he (φ u₀)) k < 0 at hkf
  change M.g (φ u₀) k (fderiv ℝ φ u₀ w) ≠ 0 at hw
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he hpsrc
  rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hro : 0 < ro := hri.trans_le hriro
  obtain ⟨w₁, ha₁, hw₁⟩ : ∃ w₁ : Fin d → ℝ,
      0 < M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) ∧ w₁ ≠ 0 := by
    rcases lt_or_gt_of_ne hw with h | h
    · refine ⟨-w, by rw [map_neg, map_neg]; linarith, fun h0 => ?_⟩
      rw [neg_eq_zero] at h0
      subst h0
      simp at h
    · exact ⟨w, h, fun h0 => by subst h0; simp at h⟩
  have hh₁ : 0 < M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁) :=
    hσ.2.2.2.1 w₁ hw₁
  let μ : ℝ := min
    (M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) /
      M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁))
    (-(M.g (φ u₀) (S.timeField e he (φ u₀)) k) /
      (2 * (|M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)| + 1)))
  have hμ : 0 < μ := lt_min (div_pos ha₁ hh₁)
    (div_pos (by linarith) (by positivity))
  have hμ1 : μ * M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁) ≤
      M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) := by
    have h := min_le_left
      (M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) /
        M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁))
      (-(M.g (φ u₀) (S.timeField e he (φ u₀)) k) /
        (2 * (|M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)| + 1)))
    rw [le_div_iff₀ hh₁] at h
    exact h
  have hμ2 : μ * (|M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)| + 1) ≤
      -(M.g (φ u₀) (S.timeField e he (φ u₀)) k) / 2 := by
    have h := min_le_right
      (M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) /
        M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁))
      (-(M.g (φ u₀) (S.timeField e he (φ u₀)) k) /
        (2 * (|M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)| + 1)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let α : ℝ → Fin d → ℝ := fun t => u₀ + (μ * t) • w₁
  let β : ℝ → E := fun t => φ (α t)
  have hlin : HasDerivAt α (μ • w₁) 0 := by
    simpa only [α, id_eq, mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul μ).smul_const w₁).const_add u₀
  have hα0 : α 0 = u₀ := by simp [α]
  have hφd : HasFDerivAt φ (fderiv ℝ φ u₀) (α 0) := by
    rw [hα0]
    exact (hσ.2.1.differentiableAt (by norm_num)).hasFDerivAt
  have hβ : HasDerivAt β (μ • fderiv ℝ φ u₀ w₁) 0 := by
    have h := hφd.comp_hasDerivAt 0 hlin
    rw [map_smul] at h
    exact h
  have hβ0 : β 0 = φ u₀ := by simp [β, hα0]
  let Pf : ℝ → E := fun t => Φ (β t) (e (γ t))
  have hΦ : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (e p, e p) :=
    (hL.2.2.2.2.2.2.2 _ (Metric.mem_ball_self hro)).1
  have hP : HasDerivAt Pf (k - μ • fderiv ℝ φ u₀ w₁) 0 := by
    have hpair : HasDerivAt (fun t => (β t, e (γ t)))
        (μ • fderiv ℝ φ u₀ w₁, k) 0 := hβ.prodMk hγe
    have hΦ' : HasFDerivAt (fun q : E × E => Φ q.1 q.2)
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)
        (β 0, e (γ 0)) := by
      rw [hβ0, hγ0, hφ0]
      exact hΦ
    have h := hΦ'.comp_hasDerivAt 0 hpair
    exact h.congr_deriv (by simp)
  have hP0 : Pf 0 = 0 := by
    simp only [Pf, hβ0, hγ0, hφ0]
    exact log_self hL (Metric.mem_ball_self hro)
  have hg0 : ContinuousAt M.g (β 0) := by
    rw [hβ0, hφ0]
    exact (M.contDiffAt_g (S.metric_mem_U he hpsrc)).continuousAt
  have hgc : ContinuousAt (fun t => M.g (β t)) 0 :=
    ContinuousAt.comp (g := M.g) (f := β) (x := 0) hg0 hβ.continuousAt
  have hτ0 : ContinuousAt (S.timeField e he) (β 0) := by
    rw [hβ0, hφ0]
    exact (S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (e.map_source hpsrc))
  have hτc : ContinuousAt (fun t => S.timeField e he (β t)) 0 :=
    ContinuousAt.comp (g := S.timeField e he) (f := β) (x := 0) hτ0 hβ.continuousAt
  have hQlim : M.g (β 0) (k - μ • fderiv ℝ φ u₀ w₁)
      (k - μ • fderiv ℝ φ u₀ w₁) < 0 := by
    rw [hβ0]
    have heq : M.g (φ u₀) (k - μ • fderiv ℝ φ u₀ w₁)
        (k - μ • fderiv ℝ φ u₀ w₁) =
        M.g (φ u₀) k k - μ * M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) -
        μ * M.g (φ u₀) (fderiv ℝ φ u₀ w₁) k +
        μ ^ 2 * M.g (φ u₀) (fderiv ℝ φ u₀ w₁) (fderiv ℝ φ u₀ w₁) := by
      simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have hsym : M.g (φ u₀) (fderiv ℝ φ u₀ w₁) k =
        M.g (φ u₀) k (fderiv ℝ φ u₀ w₁) := by
      have hU : φ u₀ ∈ M.U := by rw [hφ0]; exact S.metric_mem_U he hpsrc
      exact M.symm hU (fderiv ℝ φ u₀ w₁) k
    rw [heq, hk, hsym]
    nlinarith [ha₁, hh₁, hμ1, hμ]
  have hFlim : M.g (β 0) (S.timeField e he (β 0))
      (k - μ • fderiv ℝ φ u₀ w₁) < 0 := by
    rw [hβ0]
    have heq : M.g (φ u₀) (S.timeField e he (φ u₀))
        (k - μ • fderiv ℝ φ u₀ w₁) =
        M.g (φ u₀) (S.timeField e he (φ u₀)) k -
        μ * M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    rw [heq]
    nlinarith [neg_le_abs (M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)),
      abs_nonneg (M.g (φ u₀) (S.timeField e he (φ u₀)) (fderiv ℝ φ u₀ w₁)), hμ, hμ2, hkf]
  have hQ := eventually_quad_neg hP0 hP hgc hQlim
  have hF := eventually_lin_neg hP0 hP (hgc.clm_apply hτc) hFlim
  have hαtend : Tendsto α (𝓝 (0 : ℝ)) (𝓝 u₀) := by
    simpa only [hα0] using hlin.continuousAt.tendsto
  have hαsrc : ∀ᶠ t in 𝓝 (0 : ℝ), σ (α t) ∈ e.source := hαtend.eventually hσ.1
  have hαdom : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ C.parameterDomain :=
    hαtend.eventually (C.parameterOpen.mem_nhds C.base_mem)
  have hβball : ∀ᶠ t in 𝓝 (0 : ℝ), β t ∈ Metric.ball (e p) ro :=
    hβ.continuousAt.preimage_mem_nhds (by
      rw [hβ0, hφ0]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hro))
  have hγball : ∀ᶠ t in 𝓝 (0 : ℝ),
      γ t ∈ e.source ∧ e (γ t) ∈ Metric.ball (e p) ro := by
    have hc := hm.1.continuousAt S h0
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source :=
      hc.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), e (γ t) ∈ Metric.ball (e p) ro :=
      hγe.continuousAt.preimage_mem_nhds (by
      rw [hγ0, hφ0]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hro))
    exact h1.and h2
  filter_upwards [hQ, hF, nhdsWithin_le_nhds hαsrc, nhdsWithin_le_nhds hαdom,
    nhdsWithin_le_nhds hβball, nhdsWithin_le_nhds hγball] with t hQt hFt hst hdt hbt hgt
  have hxR : σ (α t) ∈ chartBallSet e (e p) ro := ⟨hst, hbt⟩
  have hyR : γ t ∈ chartBallSet e (e p) ro := hgt
  have hcone : S.coneT e he (e (σ (α t))) (logVec e Φ (σ (α t)) (γ t)) := ⟨hQt, hFt⟩
  have htl := radial_tlPiece hD hκ hL hR hG hxR hyR hcone
  have hends := radial_ends hD hL hxR hyR
  refine ⟨α t, hdt, S.radialC e Φ (σ (α t)) (γ t), 0, 1, ?_,
    hends.1, hends.2, fun _ _ => mem_univ _⟩
  exact PWC2.piece _ htl (fun _ _ => rfl)

/-- Endpoint horismos plus actual causal continuation forces the initial vector to be normal
to the SAME embedded surface. No boundary-generator, normality or TLPiece provider is used. -/
theorem c2_initial_normal_of_endpoint_mem_efut {d : ℕ} {Z : Set X}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (C : C2EmbeddedCarrierChart Z σ u₀) (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {k : E} (hk : gBase S σ u₀ k k = 0)
    (hkf : S.IsFutureVecC2 (σ u₀) k) {T : ℝ} (hT : 0 < T)
    (hseg : Icc 0 T ⊆ S.maxDom (σ u₀) k 0)
    (hE : S.maxGeo (σ u₀) k 0 T ∈ S.C2EFut Z) :
    ∀ w : Fin d → ℝ, gBase S σ u₀ k (surfTan σ u₀ w) = 0 := by
  intro w
  by_contra hw
  have hlocal := c2_exit_of_nonnormal C hσ hk hkf hw
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlocal
  change 0 < ε at hε
  let t : ℝ := min T ε / 2
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have htT : t < T := by dsimp only [t]; linarith [min_le_left T ε]
  have htε : t < ε := by dsimp only [t]; linarith [min_le_right T ε]
  obtain ⟨u, hu, hchron⟩ := hsmall ⟨ht0, htε⟩
  have huZ : σ u ∈ Z := by
    have hmem : σ u ∈ σ '' C.parameterDomain := ⟨u, hu, rfl⟩
    rw [C.image_eq] at hmem
    exact hmem.1
  let γ := S.maxGeo (σ u₀) k 0
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec (σ u₀) k 0
  change γ 0 = σ u₀ at hp
  change vel (E := E) γ 0 = k at hv
  have hkne : k ≠ 0 := by
    intro hz
    simp only [hz, IsFutureVecC2, map_zero, lt_self_iff_false] at hkf
  have hvne : vel (E := E) γ 0 ≠ 0 := by rw [hv]; exact hkne
  have hnorm : S.gA γ (vel γ) (vel γ) 0 ≤ 0 := by
    change (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (vel γ 0) (vel γ 0) ≤ 0
    rw [hp, hv]
    exact hk.le
  have hfut : S.IsFutureVecC2 (γ 0) (vel γ 0) := by rw [hp, hv]; exact hkf
  have hsub : Icc t T ⊆ S.maxDom (σ u₀) k 0 :=
    fun r hr => hseg ⟨ht0.le.trans hr.1, hr.2⟩
  have hcc := hm.1.ccPiece_of_initial h0 hvne hnorm hfut htT hsub
  have hcaus : S.C2Caus (γ t) (γ T) :=
    Or.inr ⟨γ, t, T, PWC2.piece _ hcc (fun _ _ => rfl), rfl, rfl,
      fun _ _ => mem_univ _⟩
  exact hE.2 ⟨σ u, huZ, hchron.trans_caus hcaus⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
