import SingularityLab.Geometry.ChronStrong

/-!
# SG-03 B3: maximal geodesics have no end points

The bridge between "maximal affine extension" (`IsMaximalSpacetimeGeodesic`, SG-02) and
"inextendible as a curve" (no end point, HP 1970 p. 533) for geodesics with non-zero velocity:

* `IsMaximalSpacetimeGeodesic.no_future_end`: `G t` has no limit as `t → sup D` within `D`;
* `IsMaximalSpacetimeGeodesic.no_past_end`: `G t` has no limit as `t → inf D` within `D`.

Proof (uniform normal neighbourhood of the would-be end point `p`): near `p` the geodesic is the
radial geodesic `s ↦ expC x ((s - t₂) • w)` of the chart at `p`; the inverse `Φ x` of `expC x` is
continuous and takes values in the injectivity ball, so `(s - t₂) • w` stays in that ball, which
forces a finite supremum and lets `(ω - t₂) • w = Φ x (e p)` lie in the flow domain; the chart
geodesic then extends the maximal geodesic beyond `ω`, a contradiction.  Completeness (unbounded
affine parameter) is a third notion and is not used.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

/-- **A maximal space-time geodesic with non-zero velocity has no future end point.** -/
theorem IsMaximalSpacetimeGeodesic.no_future_end {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    (hv : vel (E := E) G t₀ ≠ 0) (p : X) :
    ¬ ∀ U ∈ 𝓝 p, ∃ T ∈ D, ∀ t ∈ D, T ≤ t → G t ∈ U := by
  classical
  intro hlim
  set e := chartAt E p
  have he : e ∈ atlas E X := chart_mem_atlas E p
  have hpe : p ∈ e.source := mem_chart_source E p
  set M := S.metric e he
  set x₀ := e p
  have hx₀U : x₀ ∈ M.U := by rw [S.domain]; exact e.map_source hpe
  obtain ⟨Dn⟩ := M.exists_UNData hx₀U
  set U := e.source ∩ e ⁻¹' Metric.ball x₀ Dn.r
  have hU : U ∈ 𝓝 p := (e.continuousOn.isOpen_inter_preimage e.open_source
    Metric.isOpen_ball).mem_nhds ⟨hpe, Metric.mem_ball_self Dn.r_pos⟩
  obtain ⟨T, hTD, hT⟩ := hlim U hU
  have hDo := hG.1.1
  have hDc := hG.1.2.1
  -- a parameter beyond `T` and `t₀`
  obtain ⟨t₂, ht₂D, hTt₂, ht₀t₂⟩ : ∃ t₂ ∈ D, T < t₂ ∧ t₀ ≤ t₂ := by
    have hm : max T t₀ ∈ D := by
      rcases le_total T t₀ with h | h
      · rw [max_eq_right h]; exact ht₀
      · rw [max_eq_left h]; exact hTD
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo _ hm
    refine ⟨max T t₀ + ε / 2, hball ?_, by linarith [le_max_left T t₀],
      by linarith [le_max_right T t₀]⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
  -- the part of the geodesic beyond `T` lies in the chart ball
  set J := D ∩ Ioi T
  have hJo : IsOpen J := hDo.inter isOpen_Ioi
  have hJc : IsPreconnected J :=
    ((isPreconnected_iff_ordConnected.1 hDc).inter ordConnected_Ioi).isPreconnected
  have hJ₂ : t₂ ∈ J := ⟨ht₂D, hTt₂⟩
  have hJe : ∀ s ∈ J, G s ∈ e.source := fun s hs => (hT s hs.1 hs.2.le).1
  have hJb : ∀ s ∈ J, e (G s) ∈ Metric.ball x₀ Dn.r := fun s hs => (hT s hs.1 hs.2.le).2
  have hη : M.IsGeodesic (fun s => e (G s)) J :=
    hG.1.chart S he hJo hJc ⟨t₂, hJ₂⟩ inter_subset_left hJe
  set x := e (G t₂)
  set w := deriv (fun s => e (G s)) t₂
  have hxU : x ∈ M.U := hη.mem_U t₂ hJ₂
  have hxb : x ∈ Metric.ball x₀ Dn.r := hJb t₂ hJ₂
  have hw : w ≠ 0 := by
    have hcd := hG.1.curveDiffAt S ht₂D
    have hv₂ := hG.1.vel_ne_zero S ht₀ hv ht₂D
    intro h0
    apply hv₂
    exact trD_injective (chart_mem_atlas E _) he (mem_chart_source E _) (hJe t₂ hJ₂)
      ((trD_vel hcd he (hJe t₂ hJ₂)).trans (h0.trans (map_zero _).symm))
  -- the chart curve is the maximal chart geodesic of `(x, w)`
  have hshift := hη.comp_affine (l := 1) one_ne_zero t₂
  have h0J : (0 : ℝ) ∈ (fun s => 1 * s + t₂) ⁻¹' J := by
    simp only [mem_preimage, mul_zero, zero_add]; exact hJ₂
  obtain ⟨-, hγm0, hγmd, ⟨hγm, -⟩, hmax⟩ := M.maxG_spec (z := (x, w)) hxU
  have hderiv0 : deriv (fun s => e (G (1 * s + t₂))) 0 = w := by
    rw [hshift.2 0 h0J]; simp [w]
  obtain ⟨hJsub, hEq⟩ := hmax _ _ hshift.1 h0J (by simp [x]) hderiv0
  have hmemJ : ∀ t ∈ J, t - t₂ ∈ (fun s => 1 * s + t₂) ⁻¹' J := fun t ht => by
    simp only [mem_preimage, one_mul, sub_add_cancel]; exact ht
  have hexp : ∀ t ∈ J, e (G t) = M.expC x ((t - t₂) • w) := by
    intro t ht
    rw [(LorentzMetric.expC_smul_of_mem hxU (hJsub (hmemJ t ht))).2, ← hEq (hmemJ t ht)]
    simp only [one_mul, sub_add_cancel]
  -- continuity of `Φ x`
  have hΦc : ContinuousOn (fun y => Dn.Φ x y) (Metric.ball x₀ Dn.r) :=
    Dn.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => ⟨hxb, hy⟩
  have hΦat : ∀ y ∈ Metric.ball x₀ Dn.r, ContinuousAt (fun y => Dn.Φ x y) y := fun y hy =>
    (hΦc y hy).continuousAt (Metric.isOpen_ball.mem_nhds hy)
  have hfat : ∀ s ∈ J, ContinuousAt (fun s => Dn.Φ x (e (G s))) s := fun s hs =>
    ContinuousAt.comp (g := fun y => Dn.Φ x y) (f := fun s => e (G s)) (hΦat _ (hJb s hs))
      (ContinuousAt.comp (g := e) (f := G) (e.continuousAt (hJe s hs))
        (hG.1.continuousAt S hs.1))
  -- the radial velocity stays in the injectivity ball
  have hclaim : ∀ t ∈ D, t₂ ≤ t → ‖(t - t₂) • w‖ < Dn.ρ ∧
      Dn.Φ x (e (G t)) = (t - t₂) • w := by
    intro t₁ ht₁ h21
    have hsubJ : Icc t₂ t₁ ⊆ J := fun s hs =>
      ⟨hDc.Icc_subset ht₂D ht₁ hs, lt_of_lt_of_le hTt₂ hs.1⟩
    have hgood : ∀ s ∈ Icc t₂ t₁, ‖(s - t₂) • w‖ < Dn.ρ →
        Dn.Φ x (e (G s)) = (s - t₂) • w := fun s hs hn => by
      have hb := hJb s (hsubJ hs)
      rw [hexp s (hsubJ hs)] at hb ⊢
      exact Dn.Φ_exp hxb (by rw [Metric.mem_ball, dist_zero_right]; exact hn) hb
    by_cases hn : ‖(t₁ - t₂) • w‖ < Dn.ρ
    · exact ⟨hn, hgood t₁ ⟨h21, le_rfl⟩ hn⟩
    exfalso
    push Not at hn
    set B := {s | s ∈ Icc t₂ t₁ ∧ Dn.ρ ≤ ‖(s - t₂) • w‖}
    have hBc : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const ((continuous_sub_right t₂).smul continuous_const).norm)
    have hBb : BddBelow B := ⟨t₂, fun s hs => hs.1.1⟩
    set τ := sInf B
    have hτB : τ ∈ B := hBc.csInf_mem ⟨t₁, ⟨h21, le_rfl⟩, hn⟩ hBb
    have hτpos : t₂ < τ := lt_of_le_of_ne hτB.1.1 fun h => by
      have := hτB.2; rw [← h] at this; simp at this; linarith [Dn.ρ_pos]
    have hbefore : ∀ s ∈ Ico t₂ τ, ‖(s - t₂) • w‖ < Dn.ρ := fun s hs => by
      by_contra hn'; push Not at hn'
      exact absurd (csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hτB.1.2⟩, hn'⟩) (not_le.2 hs.2)
    have : (𝓝[Ico t₂ τ] τ).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hτpos]; infer_instance
    have hl1 : Tendsto (fun s => Dn.Φ x (e (G s))) (𝓝[Ico t₂ τ] τ) (𝓝 (Dn.Φ x (e (G τ)))) :=
      (hfat τ (hsubJ hτB.1)).tendsto.mono_left nhdsWithin_le_nhds
    have hl2 : Tendsto (fun s => Dn.Φ x (e (G s))) (𝓝[Ico t₂ τ] τ) (𝓝 ((τ - t₂) • w)) := by
      have hc : Tendsto (fun s : ℝ => (s - t₂) • w) (𝓝[Ico t₂ τ] τ) (𝓝 ((τ - t₂) • w)) :=
        ((continuous_sub_right t₂).smul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hgood s ⟨hs.1, hs.2.le.trans hτB.1.2⟩ (hbefore s hs)).symm
    have heq := tendsto_nhds_unique hl1 hl2
    have hmem := Dn.Φ_mem x hxb _ (hJb τ (hsubJ hτB.1))
    rw [heq, Metric.mem_ball, dist_zero_right] at hmem
    exact absurd hτB.2 (not_le.2 hmem)
  by_cases hbdd : BddAbove D
  · set ω := sSup D
    have hωD : ω ∉ D := fun h => by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hDo ω h
      have := le_csSup hbdd (hb (show ω + ε / 2 ∈ Metric.ball ω ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith))
      linarith
    have hlt : ∀ t ∈ D, t < ω := fun t ht =>
      lt_of_le_of_ne (le_csSup hbdd ht) fun h => hωD (h ▸ ht)
    have ht₂ω := hlt t₂ ht₂D
    have hDint : ∀ t, t₂ ≤ t → t < ω → t ∈ D := fun t h1 h2 => by
      obtain ⟨t', ht'D, ht'⟩ := exists_lt_of_lt_csSup ⟨t₂, ht₂D⟩ h2
      exact hDc.Icc_subset ht₂D ht'D ⟨h1, ht'.le⟩
    have hF : Tendsto G (𝓝[<] ω) (𝓝 p) := by
      intro V hV
      obtain ⟨T', hT'D, hT'⟩ := hlim V hV
      rw [Filter.mem_map]
      filter_upwards [Ioo_mem_nhdsLT (show max T' t₂ < ω from max_lt (hlt T' hT'D) ht₂ω)]
        with t ht
      exact hT' t (hDint t ((le_max_right _ _).trans ht.1.le) ht.2)
        ((le_max_left _ _).trans ht.1.le)
    have h1 : Tendsto (fun t => Dn.Φ x (e (G t))) (𝓝[<] ω) (𝓝 (Dn.Φ x x₀)) :=
      (hΦat x₀ (Metric.mem_ball_self Dn.r_pos)).tendsto.comp
        ((e.continuousAt hpe).tendsto.comp hF)
    have h2 : Tendsto (fun t => Dn.Φ x (e (G t))) (𝓝[<] ω) (𝓝 ((ω - t₂) • w)) := by
      have hc : Tendsto (fun t : ℝ => (t - t₂) • w) (𝓝[<] ω) (𝓝 ((ω - t₂) • w)) :=
        ((continuous_sub_right t₂).smul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₂ω] with t ht
      exact ((hclaim t (hDint t ht.1.le ht.2) ht.1.le).2).symm
    have hval : (ω - t₂) • w = Dn.Φ x x₀ := tendsto_nhds_unique h2 h1
    have hfl : ((1 : ℝ), (x, (ω - t₂) • w)) ∈ M.flowDom := by
      rw [hval]; exact Dn.flowDom_Φ hxb (Metric.mem_ball_self Dn.r_pos)
    have hωm : ω - t₂ ∈ (M.maxG (x, w)).2 := (LorentzMetric.flowDom_iff_mem_maxG hxU).1 hfl
    set γm := (M.maxG (x, w)).1
    set Jm := (M.maxG (x, w)).2
    have hγmc : ContinuousOn γm Jm := fun s hs =>
      (hγm.hasDerivAt s hs).continuousAt.continuousWithinAt
    -- the extension set
    set O := (fun t : ℝ => t - t₂) ⁻¹' (Jm ∩ γm ⁻¹' e.target)
    have hOo : IsOpen O :=
      (hγmc.isOpen_inter_preimage hγm.isOpen e.open_target).preimage (continuous_sub_right t₂)
    have hIccO : Icc t₂ ω ⊆ O := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h]
        refine ⟨hωm, ?_⟩
        show γm (ω - t₂) ∈ e.target
        have hγω : γm (ω - t₂) = M.expC x ((ω - t₂) • w) :=
          (LorentzMetric.expC_smul_of_mem hxU hωm).2.symm
        rw [hγω, hval,
          Dn.exp_Φ x hxb x₀ (Metric.mem_ball_self Dn.r_pos)]
        exact e.map_source hpe
      · have htJ : t ∈ J := ⟨hDint t ht.1 h, lt_of_lt_of_le hTt₂ ht.1⟩
        refine ⟨hJsub (hmemJ t htJ), ?_⟩
        show γm (t - t₂) ∈ e.target
        rw [← hEq (hmemJ t htJ)]
        simp only [one_mul, sub_add_cancel]
        exact e.map_source (hJe t htJ)
    set K := connectedComponentIn O t₂
    have hKo : IsOpen K := hOo.connectedComponentIn
    have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
    have hKO : K ⊆ O := connectedComponentIn_subset _ _
    have ht₂K : t₂ ∈ K := mem_connectedComponentIn (hIccO ⟨le_rfl, ht₂ω.le⟩)
    have hIccK : Icc t₂ ω ⊆ K :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨le_rfl, ht₂ω.le⟩ hIccO
    -- the extended space-time geodesic
    set ψ : ℝ → X := fun t => e.symm (γm (t - t₂))
    have hψgeo : S.IsSpacetimeGeodesic ψ K := by
      have hg := (hγm.comp_affine (l := 1) one_ne_zero (-t₂)).1
      have hg' : M.IsGeodesic (fun s => γm (1 * s + -t₂)) K :=
        hg.mono hKo hKc ⟨t₂, ht₂K⟩ fun s hs => by
          simp only [mem_preimage, one_mul, ← sub_eq_add_neg]; exact (hKO hs).1
      refine ⟨hKo, hKc, ⟨t₂, ht₂K⟩, fun t ht => ⟨e, he, K, ht, subset_rfl,
        fun s hs => e.map_target (hKO hs).2, hg'.congr fun s hs => ?_⟩⟩
      simp only [ψ, one_mul, ← sub_eq_add_neg]
      exact (e.right_inv (hKO hs).2).symm
    have hψ₂ : ψ t₂ = G t₂ := by
      simp only [ψ, sub_self, hγm0]; exact e.left_inv (hJe t₂ hJ₂)
    have hψv : vel (E := E) ψ t₂ = vel G t₂ := by
      have hcdψ := hψgeo.curveDiffAt S ht₂K
      have hcdG := hG.1.curveDiffAt S ht₂D
      have hsrcψ : ψ t₂ ∈ e.source := by rw [hψ₂]; exact hJe t₂ hJ₂
      have h1 := trD_vel hcdψ he hsrcψ
      have h2 := trD_vel hcdG he (hJe t₂ hJ₂)
      have hev : (fun s => e (ψ s)) =ᶠ[𝓝 t₂] fun s => γm (s - t₂) :=
        Filter.mem_of_superset (hKo.mem_nhds ht₂K) fun s hs => e.right_inv (hKO hs).2
      have hdψ : deriv (fun s => e (ψ s)) t₂ = w := by
        rw [hev.deriv_eq, deriv_comp_sub_const, sub_self, hγmd]
      have hcongr : ∀ (u v : X), u = v → trD (chartAt E u) e u = trD (chartAt E v) e v := by
        intro u v huv; subst huv; rfl
      rw [hcongr _ _ hψ₂, hdψ] at h1
      exact trD_injective (chart_mem_atlas E _) he (mem_chart_source E _) (hJe t₂ hJ₂)
        (h1.trans h2.symm)
    obtain ⟨hKD, -⟩ := hG.extend hψgeo ht₂K ht₂D hψ₂ hψv
    exact hωD (hKD (hIccK ⟨ht₂ω.le, le_rfl⟩))
  · -- unbounded parameter: the bounded radial velocity forces `w = 0`
    have hall : ∀ t, t₂ ≤ t → t ∈ D := fun t ht => by
      obtain ⟨t', ht'D, ht'⟩ : ∃ t' ∈ D, t < t' := by
        by_contra hno; push Not at hno; exact hbdd ⟨t, hno⟩
      exact hDc.Icc_subset ht₂D ht'D ⟨ht, ht'.le⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s := (Dn.ρ + 1) / ‖w‖
    have hs : 0 ≤ s := div_nonneg (by linarith [Dn.ρ_pos]) hwn.le
    have h := (hclaim (t₂ + s) (hall _ (by linarith)) (by linarith)).1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
      div_mul_cancel₀ _ hwn.ne'] at h
    linarith

/-- **A maximal space-time geodesic with non-zero velocity has no past end point.** -/
theorem IsMaximalSpacetimeGeodesic.no_past_end {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) {t₀ : ℝ} (ht₀ : t₀ ∈ D)
    (hv : vel (E := E) G t₀ ≠ 0) (p : X) :
    ¬ ∀ U ∈ 𝓝 p, ∃ T ∈ D, ∀ t ∈ D, t ≤ T → G t ∈ U := by
  intro hlim
  have hR := hG.reverse
  have hv' : vel (E := E) (fun u => G (-u)) (-t₀) ≠ 0 := by
    rw [vel_comp_neg, neg_neg]; exact neg_ne_zero.2 hv
  refine hR.no_future_end (t₀ := -t₀) (by simpa using ht₀) hv' p fun U hU => ?_
  obtain ⟨T, hTD, hT⟩ := hlim U hU
  exact ⟨-T, by simpa using hTD, fun t ht hTt => hT (-t) ht (by linarith)⟩

end LorentzSpacetime

end SingularityLab.Geometry
