import SingularityLab.Geometry.HawkingPenrose

/-!
# SG-04 B: horismos points lie on null geodesics (generator lemma)

Under strong causality (which SG-04 derives from the classical hypotheses via HP (2.10)):

* `chron_of_properTime_pos`: a causal curve of positive proper time joins chronologically related
  points;
* `exists_null_geodesic_of_not_chron` (**generator lemma**, HP (2.5)-type, Hawking–Ellis Prop.
  4.5.10): if a causal curve joins `x ≠ q` and `x ≪ q` fails, then `q = geodAt x v T` for a
  future **null** vector `v` and some `T > 0` in the maximal domain.  This is the fact that points
  of `J⁺(x) \ I⁺(x)` are reached by null geodesics from `x`; it is the entry point of the
  compactness arguments for the horismos of trapped surfaces, of points and of hypersurfaces.

Proof: the curve is decomposed into a finite chain inside local causal charts (`chain_of_curve`,
SG-03 (2.11) machinery); all radial steps have zero proper time and the chain is optimal, so the
radial steps glue into one geodesic (`glue_step`); a timelike initial velocity would give `x ≪ q`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable {S : LorentzSpacetime E X}

theorem radRho_nonneg {x₀ : E} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    (D : (S.metric e he).UNData x₀) (x y : E) : 0 ≤ radRho D x y := Real.sqrt_nonneg _

/-- **Positive proper time ⇒ chronological relation** (strong causality). -/
theorem chron_of_properTime_pos (hsc : ∀ x, S.StronglyCausalAt x) {c : ℝ → X} {a b : ℝ}
    (hc : S.IsCausalCurve c a b) (hpos : 0 < S.properTime c a b) : S.Chron (c a) (c b) := by
  classical
  have hK : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn hc.continuousOn
  obtain ⟨C⟩ := S.exists_causalCover hK (fun x _ => hsc x)
  obtain ⟨κ, x, hx, hle⟩ := C.chain_of_curve hc rfl rfl (fun t ht => ⟨t, ht, rfl⟩)
  have hval : 0 < C.val (c a) κ x := lt_of_lt_of_le hpos hle
  obtain ⟨j, hj, hdj⟩ : ∃ j ∈ Finset.range C.F.card, 0 < C.dist (c a) κ x j := by
    by_contra h
    push Not at h
    exact absurd (Finset.sum_nonpos h) (not_le.2 hval)
  have hjN := Finset.mem_range.1 hj
  obtain ⟨hyR, hzR⟩ := C.mem_R hx hjN
  have hrel := (hx.2.2 j hjN).2.2
  rw [C.dist_eq rfl] at hdj
  have hT := (C.L _).relT_of_radRho_pos hyR hrel hdj
  have hchr := (C.L _).chron_of_relT hyR hzR hT
  have h1 := (C.realize_prefix hx j hjN.le).caus
  have h2 := (C.realize_suffix hx (j + 1) hjN).caus
  rw [hx.1] at h1
  rw [hx.2.1 _ le_rfl] at h2
  exact h1.trans_chron (hchr.trans_caus h2)

/-- **Generator lemma.**  If a causal curve joins `x = c a ≠ c b = q` and `x ≪ q` fails (strong
causality everywhere), then `q` lies on the maximal geodesic from `x` with a future null initial
velocity `v`, at a parameter `T > 0`. -/
theorem exists_null_geodesic_of_not_chron (hsc : ∀ x, S.StronglyCausalAt x) {c : ℝ → X}
    {a b : ℝ} (hc : S.IsCausalCurve c a b) (hne : c a ≠ c b) (hnc : ¬ S.Chron (c a) (c b)) :
    ∃ (v : E) (T : ℝ), 0 < T ∧ T ∈ S.geodDom (c a) v ∧ S.geodAt (c a) v T = c b ∧
      S.CCone (c a) v ∧ (S.met (c a)).g (chartAt E (c a) (c a)) v v = 0 := by
  classical
  set p := c a
  set q := c b
  have hK : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn hc.continuousOn
  obtain ⟨C⟩ := S.exists_causalCover hK (fun x _ => hsc x)
  obtain ⟨κs, xs, hxs, -⟩ := C.chain_of_curve hc rfl rfl (fun t ht => ⟨t, ht, rfl⟩)
  have hdist0 : ∀ j, 0 ≤ C.dist p κs xs j := fun j => radRho_nonneg _ _ _
  have hnolonger : ∀ ℓ, S.CausLen p q ℓ → ℓ ≤ 0 := by
    rintro ℓ (⟨h, -⟩ | ⟨c', a', b', hc', hca, hcb, rfl⟩)
    · exact absurd h hne
    · by_contra hpos
      push Not at hpos
      have := chron_of_properTime_pos hsc hc' hpos
      rw [hca, hcb] at this
      exact hnc this
  have hxsN : xs C.F.card = q := hxs.2.1 _ le_rfl
  have hxs0 : xs 0 = p := hxs.1
  have hglue : ∀ k ≤ C.F.card, ∃ (v : E) (T : ℝ), 0 ≤ T ∧ T ∈ S.geodDom p v ∧
      S.geodAt p v T = xs k ∧
      S.properTime (S.geodAt p v) 0 T = ∑ j ∈ Finset.range k, C.dist p κs xs j ∧
      (0 < T → S.CCone (S.geodAt p v 0) (vel (S.geodAt p v) 0)) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨h0, hp0, -⟩ := S.geodAt_spec p 0
      exact ⟨0, 0, le_rfl, h0, hp0.trans hxs0.symm, by simp [properTime],
        fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      have hkN : k < C.F.card := hk
      obtain ⟨v, T, hT0, hTd, hGT, hlen, hcone⟩ := ih hkN.le
      obtain ⟨hyR, hzR⟩ := C.mem_R hxs hkN
      rw [Finset.sum_range_succ]
      by_cases hyz : xs (k + 1) = xs k
      · refine ⟨v, T, hT0, hTd, hGT.trans hyz.symm, ?_, hcone⟩
        rw [hlen]
        simp only [CausalCover.dist, hyz]
        rw [(C.L _).radRho_self hyR, add_zero]
      have hsuf := C.realize_suffix hxs (k + 1) hk
      rw [hxsN] at hsuf
      have hopt : ∀ ℓ, S.CausLen p q ℓ → ℓ ≤ (∑ j ∈ Finset.range k, C.dist p κs xs j) +
          C.dist p κs xs k + ∑ j ∈ Finset.Ico (k + 1) C.F.card, C.dist p κs xs j := by
        intro ℓ hℓ
        have h1 := hnolonger ℓ hℓ
        have h2 : 0 ≤ ∑ j ∈ Finset.range k, C.dist p κs xs j :=
          Finset.sum_nonneg fun j _ => hdist0 j
        have h3 : 0 ≤ ∑ j ∈ Finset.Ico (k + 1) C.F.card, C.dist p κs xs j :=
          Finset.sum_nonneg fun j _ => hdist0 j
        have h4 := hdist0 k
        linarith
      obtain ⟨v', T', hT', hT'd, hGT', hlen', hcone'⟩ := glue_step (C.L (C.idx p κs k)) hyR hzR
        (hxs.2.2 k hkN).2.2 hyz hT0 hTd hGT hlen hcone hsuf hopt
      exact ⟨v', T', hT'.le, hT'd, hGT', hlen', fun _ => hcone'⟩
  obtain ⟨v, T, hT0, hTd, hGT, -, hcone⟩ := hglue C.F.card le_rfl
  rw [hxsN] at hGT
  obtain ⟨h0, hp0, hv0, -, -⟩ := S.geodAt_spec p v
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hT0 with h | h
    · exfalso; apply hne; rw [← hGT, ← h, hp0]
    · exact h
  have hC := hcone hTpos
  rw [hp0, hv0] at hC
  refine ⟨v, T, hTpos, hTd, hGT, hC, le_antisymm hC.2.1 (not_lt.1 fun hlt => hnc ?_)⟩
  -- a timelike initial velocity would give `p ≪ q`
  have hg := S.geodAt_isGeodesic p v
  have hsub : Icc 0 T ⊆ S.geodDom p v := hg.2.1.Icc_subset h0 hTd
  have hTC : S.TCone (S.geodAt p v 0) (vel (S.geodAt p v) 0) := by
    rw [hp0, hv0]; exact ⟨hlt, hC.2.2⟩
  have hall := hg.tCone_const S h0 hTC
  have hcurve := hg.isTimelikeCurve S hTpos hsub fun u hu => hall u (hsub hu)
  exact ⟨_, 0, T, hcurve, hp0, hGT⟩

end LorentzSpacetime

end SingularityLab.Geometry
