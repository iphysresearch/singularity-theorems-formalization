import SingularityLab.Geometry.C2NullJunctionContinuation

/-!
Actual forward JBar propagation along the actual maximal null
geodesic produced by c2_jbar_initial. Nullness is that theorem's proved whole-domain fact,
not an additional HP hypothesis. No smooth geometry, affine provider or limit-curve premise.
Closed-null-loop cases are retained and handled by a distinct nearby past point.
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

theorem c2_mem_of_mapClusterPt_eventually {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsClosed K) {u : ℕ → Y} {z : Y} (hz : MapClusterPt z atTop u)
    (hu : ∀ᶠ n in atTop, u n ∈ K) : z ∈ K := by
  by_contra hzK
  have h := (mapClusterPt_iff_frequently.1 hz) Kᶜ (hK.isOpen_compl.mem_nhds hzK)
  obtain ⟨n, hn, hnK⟩ := (h.and_eventually hu).exists
  exact hn hnK

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- From distinct actual endpoints in the closure of the actual causal relation, construct
one ACTUAL outer-ball causal exit x→u retaining (u,y)∈JBar. This is finite endpoint compactness,
not an assumed limit-curve theorem. -/
theorem c2_jbar_exit_of_ne {x y : X} (hJ : (x, y) ∈ S.C2JBar) (hne : x ≠ y) :
    ∃ u : X, x ≠ u ∧ S.C2Caus x u ∧ (u, y) ∈ S.C2JBar := by
  classical
  let e := chartAt E x
  have he : e ∈ atlas E X := chart_mem_atlas E x
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E x)
  have hxnot : x ∈ ({y} : Set X)ᶜ := by
    simpa only [mem_compl_iff, mem_singleton_iff] using hne
  obtain ⟨r, hr0, hrri, hCBsub⟩ := C2ChartBall.exists_CB_subset_nhds hcmp
    (isClosed_singleton.isOpen_compl.mem_nhds hxnot)
  have hyCB : y ∉ C2ChartBall.CB e x r := fun h => hCBsub h (mem_singleton _)
  change (x, y) ∈ closure {q : X × X | S.C2Caus q.1 q.2} at hJ
  obtain ⟨q, hqC, hqlim⟩ := mem_closure_iff_seq_limit.1 hJ
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hqlim
  have hq2 : Tendsto (fun n => (q n).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp hqlim
  have hev1 : ∀ᶠ n in atTop, (q n).1 ∈ C2ChartBall.OB e x r :=
    hq1 (C2ChartBall.OB_mem_nhds hcmp hr0)
  have hev2 : ∀ᶠ n in atTop, (q n).2 ∉ C2ChartBall.CB e x r :=
    hq2 ((C2ChartBall.isCompact_CB hcmp hrri).isClosed.isOpen_compl.mem_nhds hyCB)
  have hexit : ∀ n, ∃ u : X,
      (q n).1 ∈ C2ChartBall.OB e x r → (q n).2 ∉ C2ChartBall.CB e x r →
      u ∈ C2ChartBall.SB e x r ∧
        S.CausIn (chartBallSet e (e x) ro) (q n).1 u ∧ S.C2Caus u (q n).2 := by
    intro n
    by_cases h : (q n).1 ∈ C2ChartBall.OB e x r ∧ (q n).2 ∉ C2ChartBall.CB e x r
    · obtain ⟨h1, h2⟩ := h
      rcases hqC n with heq | ⟨c, a, b, hc, hca, hcb, _⟩
      · exact (h2 (heq ▸ C2ChartBall.OB_sub_CB e x r h1)).elim
      have hab := hc.lt (fun _ _ _ h => h.1)
      obtain ⟨t, ht, htS, htC⟩ := C2ChartBall.first_exit hcmp hrri hab.le hc.continuousOn
        (hca ▸ h1) (fun h' => h2 (hcb ▸ C2ChartBall.OB_sub_CB e x r h'))
      have hlocal : S.CausIn (chartBallSet e (e x) ro) (q n).1 (c t) :=
        Or.inr ⟨c, a, t, hc.restrict le_rfl ht.1 ht.2, hca, rfl,
          fun u hu => C2ChartBall.CB_sub_outer hcmp hrri (htC u hu)⟩
      have hsuffix : S.C2Caus (c t) (q n).2 := by
        rw [← hcb]
        exact hc.caus_between ⟨ht.1.le, ht.2⟩ ⟨hab.le, le_rfl⟩ ht.2
      exact ⟨c t, fun _ _ => ⟨htS, hlocal, hsuffix⟩⟩
    · exact ⟨x, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose u hu using hexit
  have hevu : ∀ᶠ n in atTop, u n ∈ C2ChartBall.SB e x r ∧
      S.CausIn (chartBallSet e (e x) ro) (q n).1 (u n) ∧
      S.C2Caus (u n) (q n).2 ∧ (q n).1 ∈ C2ChartBall.OB e x r :=
    (hev1.and hev2).mono (fun n hn => ⟨(hu n hn.1 hn.2).1,
      (hu n hn.1 hn.2).2.1, (hu n hn.1 hn.2).2.2, hn.1⟩)
  obtain ⟨z, hzS, hz⟩ := (C2ChartBall.isCompact_SB hcmp hrri).exists_mapClusterPt
    (f := atTop) (u := u) (by
      rw [le_principal_iff, mem_map]
      exact hevu.mono (fun _ h => h.1))
  have hlocal : S.CausIn (chartBallSet e (e x) ro) x z :=
    (c2_mem_of_mapClusterPt_eventually (C2ChartBall.isClosed_causIn_CB hcmp hrri)
      (c2_mapClusterPt_prod_left hq1 hz)
      (hevu.mono (fun n hn => ⟨C2ChartBall.OB_sub_CB e x r hn.2.2.2,
        C2ChartBall.SB_sub_CB e x r hn.1, hn.2.1⟩))).2.2
  have hJ' : (z, y) ∈ S.C2JBar := c2_mem_of_mapClusterPt_eventually isClosed_c2JBar
    (c2_mapClusterPt_prod_right hq2 hz) (hevu.mono (fun n hn => c2Caus_mem_jbar hn.2.2.1))
  refine ⟨z, (C2ChartBall.SB_center_ne hcmp hr0 hrri hzS).symm, ?_, hJ'⟩
  rcases hlocal with h | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun _ _ => mem_univ _⟩

theorem c2_jbar_propagate_null_of_ne (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) (hne : G t ≠ G s) :
    ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Icc t (t + δ), (G t', G s) ∈ S.C2JBar := by
  obtain ⟨u, hune, htu, huJ⟩ := c2_jbar_exit_of_ne hJ hne
  let a : ℝ := (s + t) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have ha : a ∈ D := hG.1.2.1.Icc_subset hs ht ⟨hsa.le, hat.le⟩
  have hsub : Icc a t ⊆ D := hG.1.2.1.Icc_subset ha ht
  have hcc := c2_ccPiece_geodesic hG.1 hat hsub (fun r hr => hC r (hsub hr))
  have hPW : S.IsPWFutureCausalC2 G a t := PWC2.piece _ hcc (fun _ _ => rfl)
  obtain ⟨c, b, htb, hc, heq, hcb⟩ := c2_pw_append_caus hPW htu hune
  have hnot : ¬ S.C2Chron (c a) (c b) := by
    rw [heq ⟨le_rfl, hat.le⟩, hcb]
    intro h
    have hcas : S.C2Caus (G s) (G a) := c2_caus_geodesic hG.1 hsa.le
      (hG.1.2.1.Icc_subset hs ha) (fun r hr => hC r (hG.1.2.1.Icc_subset hs ha hr))
    exact not_c2Chronological_of_jbar (hcas.trans_chron h) huJ hchr
  obtain ⟨δ, hδ, htδ, hδu⟩ := c2_null_geodesic_continues_achronal_trace
    hG hC hnull ha ht hat htb hc heq hnot
  rw [hcb] at hδu
  have hJδ := c2JBar_left hδu huJ
  refine ⟨δ, hδ, htδ, fun t' ht' => ?_⟩
  have hsub' : Icc t (t + δ) ⊆ D := hG.1.2.1.Icc_subset ht htδ
  have hcas : S.C2Caus (G t') (G (t + δ)) := c2_caus_geodesic hG.1 ht'.2
    (hG.1.2.1.Icc_subset (hsub' ht') htδ)
    (fun r hr => hC r (hG.1.2.1.Icc_subset (hsub' ht') htδ hr))
  exact c2JBar_left hcas hJδ

/-- Whole forward propagation, including the possible closed-null-loop case. -/
theorem c2_jbar_propagate_null (hchr : S.C2IsChronological)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (hJ : (G t, G s) ∈ S.C2JBar) :
    ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Icc t (t + δ), (G t', G s) ∈ S.C2JBar := by
  classical
  by_cases hne : G t ≠ G s
  · exact c2_jbar_propagate_null_of_ne hchr hG hC hnull hs ht hst hJ hne
  · have hloop : G t = G s := not_ne_iff.mp hne
    obtain ⟨u, hu, hune⟩ := c2_geodesic_exists_ne_before hG.1 ht hst (hC t ht).2.2
    have huD : u ∈ D := hG.1.2.1.Icc_subset hs ht ⟨hu.1.le, hu.2.le⟩
    have htu : S.C2Caus (G t) (G u) := by
      rw [hloop]
      exact c2_caus_geodesic hG.1 hu.1.le (hG.1.2.1.Icc_subset hs huD)
        (fun r hr => hC r (hG.1.2.1.Icc_subset hs huD hr))
    obtain ⟨δ, hδ, htδ, hprop⟩ := c2_jbar_propagate_null_of_ne hchr hG hC hnull
      huD ht hu.2 (c2Caus_mem_jbar htu) hune.symm
    have hus : S.C2Caus (G u) (G s) := by
      rw [← hloop]
      exact c2_caus_geodesic hG.1 hu.2.le (hG.1.2.1.Icc_subset huD ht)
        (fun r hr => hC r (hG.1.2.1.Icc_subset huD ht hr))
    exact ⟨δ, hδ, htδ, fun t' ht' => c2JBar_right (hprop t' ht') hus⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
