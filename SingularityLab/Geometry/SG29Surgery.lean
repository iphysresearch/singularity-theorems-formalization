import SingularityLab.Geometry.SG29Reparam
import SingularityLab.Geometry.SG28Root

/-!
# SG-29 §4: the actual corner surgery inside an arbitrary open set

For any open `C`, two actual `C¹` future causal pieces with a common join, both in `C`, with
same-point actual velocities that are not positive multiples, and any window `a < α < m < β < b`:
the chart at the join and the frozen SG-27 comparison data give one radial family; the joint
continuity of `(x, y, s) ↦ radialC e Φ x y s` and compactness of `[0,1]` put the whole same radial
in `C` once the two shortened ends are close to the join, and the frozen SG-28 strict corner
comparison at the join gives the strict length improvement.  The reparametrised radial is then glued
between the original prefix and suffix with the actual `C²` affine reparametrisation of
`SG29Reparam`, giving a competitor on the **original** `[a,b]`, with the original endpoints, all of
`C`, and the strict length improvement.

Nothing here is assumed: the chart, the comparison data, the shortened parameters `a'`, `b'`, the
radial `r` and the `C`-containment of the radial are all outputs.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- §4 **the actual corner surgery inside an arbitrary open set `C`**. -/
theorem cornerSurgeryProps (S : LorentzSpacetimeC2 E X) : CornerSurgeryProps S := by
  intro C hC σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin hC₀ hC₁ hnot α β haα hαm hmβ hβb
  -- the chart at the join and the frozen SG-27/SG-28 comparison data
  let e : OpenPartialHomeomorph X E := chartAt E (σ₀ m)
  let z : X := σ₀ m
  obtain ⟨ρ, κ, ro, ri, Φ, hLC⟩ :=
    localComparisonAt_exists S e (chart_mem_atlas E z) (mem_chart_source E z)
  obtain ⟨-, hκ, hri, hriro, -, hD, -, hL, -, -, -, hUopen, hpU, hUR, -, -⟩ := hLC.1
  let U : Set X := chartBallSet e (e z) ri
  let R : Set X := chartBallSet e (e z) ro
  have hUo : IsOpen U := hUopen
  have hRo : IsOpen R := by
    have h := hLC.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, -, -, -, -, -⟩ := hLC.1
    exact hr
  have hUR' : U ⊆ R := hUR
  have hzU : z ∈ U := hpU
  -- joint continuity of the radial family on `U × U × Ioo (-κ) (1+κ)`
  let F : (X × X) × ℝ → X := fun p => S.radialC e Φ p.1.1 p.1.2 p.2
  have hcontF : ContinuousOn F ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) := by
    show ContinuousOn (fun p : (X × X) × ℝ =>
      (fun q : ℝ × (E × E) => S.expCurve e q.2.1 q.2.2 q.1)
        (p.2, (e p.1.1, Φ (e p.1.1) (e p.1.2)))) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ))
    have hpin1 : ContinuousOn (fun p : (X × X) × ℝ => p.1.1) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      (continuous_fst.comp continuous_fst).continuousOn
    have hpin2 : ContinuousOn (fun p : (X × X) × ℝ => p.1.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      (continuous_snd.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun p : (X × X) × ℝ => p.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      continuous_snd.continuousOn
    have he1 : ContinuousOn (fun p : (X × X) × ℝ => e p.1.1) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      e.continuousOn.comp hpin1 (fun p hp => hp.1.1.1)
    have he2 : ContinuousOn (fun p : (X × X) × ℝ => e p.1.2) ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      e.continuousOn.comp hpin2 (fun p hp => hp.1.2.1)
    have hΦcont : ContinuousOn (fun p : (X × X) × ℝ => Φ (e p.1.1) (e p.1.2))
        ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      hL.2.2.2.2.1.continuousOn.comp (he1.prodMk he2)
        (fun p hp => ⟨Metric.ball_subset_ball hriro hp.1.1.2,
          Metric.ball_subset_ball hriro hp.1.2.2⟩)
    have hH : ContinuousOn (fun p : (X × X) × ℝ => (p.2, (e p.1.1, Φ (e p.1.1) (e p.1.2))))
        ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
      hs2.prodMk (he1.prodMk hΦcont)
    exact hD.2.2.2.1.comp hH (fun p hp =>
      ⟨hp.2, ⟨ball_r_sub hL (Metric.ball_subset_ball hriro hp.1.1.2),
        log_mem hL (Metric.ball_subset_ball hriro hp.1.1.2)
          (Metric.ball_subset_ball hriro hp.1.2.2)⟩⟩)
  -- the diagonal is constantly the join, and the join is in `C`
  have hzC : z ∈ C := hC₀ m ⟨ham.le, le_rfl⟩
  have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ z z s = z := by
    have hwz : logVec e Φ z z = 0 := by
      show Φ (e z) (e z) = 0
      exact log_self hL (Metric.ball_subset_ball hriro hpU.2)
    have hrel0zz : S.logRel0 e (chart_mem_atlas E z) Φ z z := by
      show S.coneC0 e (chart_mem_atlas E z) (e z) (Φ (e z) (e z))
      rw [show Φ (e z) (e z) = 0 from hwz]
      refine ⟨?_, ?_⟩ <;> simp [ContinuousLinearMap.map_zero]
    exact ((hLC.2.2.2.2.2.2.2.2 z hzU z hzU hrel0zz).2.2.2.2.2.2.1 hwz).2.1
  -- the tube around the diagonal
  have hKcomp : IsCompact (({z} ×ˢ {z}) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_singleton.prod isCompact_singleton).prod isCompact_Icc
  have hKsub : (({z} ×ˢ {z}) ×ˢ Icc (0 : ℝ) 1) ⊆
      (((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) ∩ F ⁻¹' C) := by
    rintro ⟨⟨p1, p2⟩, s⟩ ⟨hp12, hs1⟩
    obtain ⟨hp1, hp2⟩ := hp12
    subst hp1; subst hp2
    refine ⟨⟨⟨hzU, hzU⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · linarith [hκ, hs1.1]
    · linarith [hκ, hs1.2]
    · show S.radialC e Φ z z s ∈ C
      rw [hdiag s hs1]; exact hzC
  have hDomOpen : IsOpen ((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) :=
    (hUo.prod hUo).prod isOpen_Ioo
  have hOpenSet : IsOpen (((U ×ˢ U) ×ˢ Ioo (-κ) (1 + κ)) ∩ F ⁻¹' C) :=
    hcontF.isOpen_inter_preimage hDomOpen hC
  obtain ⟨u, v, huO, hvO, hzu, hIccv, huvsub⟩ :=
    generalized_tube_lemma (isCompact_singleton.prod isCompact_singleton) isCompact_Icc hOpenSet hKsub
  have huNhds : u ∈ 𝓝 ((z, z) : X × X) := huO.mem_nhds (hzu ⟨rfl, rfl⟩)
  rw [nhds_prod_eq] at huNhds
  obtain ⟨u₀, hu₀, u₁, hu₁, hu₀u₁⟩ := Filter.mem_prod_iff.1 huNhds
  have hV₀ : u₀ ∩ U ∈ 𝓝 z := inter_mem hu₀ (hUo.mem_nhds hzU)
  have hV₁ : u₁ ∩ U ∈ 𝓝 z := inter_mem hu₁ (hUo.mem_nhds hzU)
  have hσ₀cont : ContinuousAt σ₀ m := (hσ₀.2 m ⟨ham.le, le_rfl⟩).1
  have hσ₁cont : ContinuousAt σ₁ m := (hσ₁.2 m ⟨le_rfl, hmb.le⟩).1
  have hpre₀ : σ₀ ⁻¹' (u₀ ∩ U) ∈ 𝓝 m := hσ₀cont.preimage_mem_nhds hV₀
  have hV₁' : u₁ ∩ U ∈ 𝓝 (σ₁ m) := by rw [← hjoin]; exact hV₁
  have hpre₁ : σ₁ ⁻¹' (u₁ ∩ U) ∈ 𝓝 m := hσ₁cont.preimage_mem_nhds hV₁' 
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.eventually_nhds_iff.mp hpre₀
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hpre₁
  have hδmin : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  -- shortened left end, distinct from the join
  have ha'ex : ∃ a' ∈ Ioo (max α (m - min δ₀ δ₁)) m, σ₀ a' ≠ σ₀ m := by
    by_contra hcon
    push Not at hcon
    have hLm : max α (m - min δ₀ δ₁) < m := max_lt hαm (by linarith)
    have hev : (fun s => chartAt E (σ₀ m) (σ₀ s)) =ᶠ[𝓝[<] m]
        (fun _ => chartAt E (σ₀ m) (σ₀ m)) := by
      filter_upwards [Ioo_mem_nhdsLT hLm] with s hs
      exact congrArg (chartAt E (σ₀ m)) (hcon s hs)
    have hconst : HasDerivWithinAt (fun _ : ℝ => chartAt E (σ₀ m) (σ₀ m)) 0 (Iio m) m :=
      hasDerivWithinAt_const (x := m) (s := Iio m) (c := chartAt E (σ₀ m) (σ₀ m))
    have hg0 : HasDerivWithinAt (fun s => chartAt E (σ₀ m) (σ₀ s)) 0 (Iio m) m :=
      hconst.congr_of_eventuallyEq hev rfl
    have hdw : HasDerivWithinAt (fun s => chartAt E (σ₀ m) (σ₀ s))
        (deriv (fun s => chartAt E (σ₀ m) (σ₀ s)) m) (Iio m) m :=
      ((hσ₀.2 m ⟨ham.le, le_rfl⟩).2.1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    exact (hσ₀.2 m ⟨ham.le, le_rfl⟩).2.2.1
      ((uniqueDiffWithinAt_Iio m).eq_deriv (Iio m) hdw hg0)
  have hb'ex : ∃ b' ∈ Ioo m (min β (m + min δ₀ δ₁)), σ₁ m ≠ σ₁ b' := by
    by_contra hcon
    push Not at hcon
    have hmM : m < min β (m + min δ₀ δ₁) := lt_min hmβ (by linarith)
    have hev : (fun s => chartAt E (σ₁ m) (σ₁ s)) =ᶠ[𝓝[>] m]
        (fun _ => chartAt E (σ₁ m) (σ₁ m)) := by
      filter_upwards [Ioo_mem_nhdsGT hmM] with s hs
      exact congrArg (chartAt E (σ₁ m)) (hcon s hs).symm
    have hconst : HasDerivWithinAt (fun _ : ℝ => chartAt E (σ₁ m) (σ₁ m)) 0 (Ioi m) m :=
      hasDerivWithinAt_const (x := m) (s := Ioi m) (c := chartAt E (σ₁ m) (σ₁ m))
    have hg0 : HasDerivWithinAt (fun s => chartAt E (σ₁ m) (σ₁ s)) 0 (Ioi m) m :=
      hconst.congr_of_eventuallyEq hev rfl
    have hdw : HasDerivWithinAt (fun s => chartAt E (σ₁ m) (σ₁ s))
        (deriv (fun s => chartAt E (σ₁ m) (σ₁ s)) m) (Ioi m) m :=
      ((hσ₁.2 m ⟨le_rfl, hmb.le⟩).2.1.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    exact (hσ₁.2 m ⟨le_rfl, hmb.le⟩).2.2.1
      ((uniqueDiffWithinAt_Ioi m).eq_deriv (Ioi m) hdw hg0)
  obtain ⟨a', ha'I, ha'ne⟩ := ha'ex
  obtain ⟨b', hb'I, hb'ne⟩ := hb'ex
  have hαa' : α < a' := lt_of_le_of_lt (le_max_left α (m - min δ₀ δ₁)) ha'I.1
  have ha'm : a' < m := ha'I.2
  have hmb' : m < b' := hb'I.1
  have hβb' : b' < β := lt_of_lt_of_le hb'I.2 (min_le_left β (m + min δ₀ δ₁))
  have haa' : a < a' := lt_trans haα hαa'
  have hb'b : b' < b := lt_trans hβb' hβb
  have ha'b' : a' < b' := lt_trans ha'm hmb'
  -- distances from the join
  have hdistL : ∀ t ∈ Icc a' m, dist t m < δ₀ := by
    intro t ht
    have hdt : dist t m = m - t := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2]), neg_sub]
    have h1 : m - t ≤ m - a' := by linarith [ht.1]
    have h2 : m - a' < min δ₀ δ₁ := by
      have := lt_of_le_of_lt (le_max_right α (m - min δ₀ δ₁)) ha'I.1
      linarith
    rw [hdt]; linarith [min_le_left δ₀ δ₁]
  have hdistR : ∀ t ∈ Icc m b', dist t m < δ₁ := by
    intro t ht
    have hdt : dist t m = t - m := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    have h1 : t - m ≤ b' - m := by linarith [ht.2]
    have h2 : b' - m < min δ₀ δ₁ := by
      have := lt_of_lt_of_le hb'I.2 (min_le_right β (m + min δ₀ δ₁))
      linarith
    rw [hdt]; linarith [min_le_right δ₀ δ₁]
  have ha'U₀ : σ₀ a' ∈ u₀ ∩ U := hb₀ (hdistL a' ⟨le_refl a', ha'm.le⟩)
  have hb'U₁ : σ₁ b' ∈ u₁ ∩ U := hb₁ (hdistR b' ⟨hmb'.le, le_refl b'⟩)
  have ha'U : σ₀ a' ∈ U := ha'U₀.2
  have hb'U : σ₁ b' ∈ U := hb'U₁.2
  have ha'R : σ₀ a' ∈ R := hUR' ha'U
  have hb'R : σ₁ b' ∈ R := hUR' hb'U
  have hpair_u : (σ₀ a', σ₁ b') ∈ u := hu₀u₁ ⟨ha'U₀.1, hb'U₁.1⟩
  -- contained in the frozen SG-27 inner/outer balls on the shortened intervals
  have hR0 : ∀ t ∈ Icc a' m, σ₀ t ∈ R := fun t ht => hUR' (hb₀ (hdistL t ht)).2
  have hR1 : ∀ t ∈ Icc m b', σ₁ t ∈ R := fun t ht => hUR' (hb₁ (hdistR t ht)).2
  have hσ₀' : S.CCPiece σ₀ a' m :=
    ⟨ha'm, fun t ht => hσ₀.2 t ⟨le_trans haa'.le ht.1, ht.2⟩⟩
  have hσ₁' : S.CCPiece σ₁ m b' :=
    ⟨hmb', fun t ht => hσ₁.2 t ⟨ht.1, le_trans ht.2 hb'b.le⟩⟩
  -- the frozen SG-28 strict corner at the same join
  have hstrict := cornerStrictProps (S := S) (e := e) (he := chart_mem_atlas E z) (p := z)
    (ρ := ρ) (κ := κ) (ro := ro) (ri := ri) (Φ := Φ)
    hLC.1 hLC.2.2.2.2.2.1 hLC.2.2.2.2.2.2.2.2 σ₀ σ₁ a' m b' ha'm hmb'
    hσ₀' hσ₁' hjoin hR0 hR1 ha'U hb'U ha'ne hb'ne hnot
  -- the actual radial `r` and its `C`-containment
  let r : ℝ → X := S.radialC e Φ (σ₀ a') (σ₁ b')
  have hTLr : S.TLPiece r 0 1 := hstrict.2.2.2.2.1
  have hr_end : r 0 = σ₀ a' ∧ r 1 = σ₁ b' := radial_ends hD hL ha'R hb'R
  have hPTr : S.properTimeC2 r 0 1 = S.logRho e (chart_mem_atlas E z) Φ (σ₀ a') (σ₁ b') :=
    hstrict.2.2.2.2.2.1
  have hsum : S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' < S.properTimeC2 r 0 1 := by
    rw [← hstrict.2.1, hPTr]
    exact hstrict.2.2.1
  have hrinC : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ C := by
    intro t ht
    have hmem : ((σ₀ a', σ₁ b'), t) ∈ u ×ˢ v := ⟨hpair_u, hIccv ht⟩
    exact (huvsub hmem).2
  -- the three-piece splice
  let s0 : ℝ → X := threeSplice σ₀ r σ₁ a' b'
  let Rmid : ℝ → X := fun t => r ((t - a') / (b' - a'))
  have hTLR : S.TLPiece Rmid a' b' := by
    have h := TLPiece.comp_div hTLr ha'b'
    simpa [Rmid] using h
  have hRPT : S.properTimeC2 Rmid a' b' = S.properTimeC2 r 0 1 := by
    have h : S.properTimeC2 (fun t => r ((t - a') / (b' - a'))) a' b'
        = S.properTimeC2 r 0 1 :=
      properTimeC2_comp_div (S := S) r ha'b'
    simpa [Rmid] using h
  have hCCmid : S.CCPiece Rmid a' b' := hTLR.cc
  have hCC0 : S.CCPiece σ₀ a a' :=
    ⟨haa', fun t ht => hσ₀.2 t ⟨ht.1, le_trans ht.2 ha'm.le⟩⟩
  have hCC2 : S.CCPiece σ₁ b' b :=
    ⟨hb'b, fun t ht => hσ₁.2 t ⟨le_trans hmb'.le ht.1, ht.2⟩⟩
  have heq0 : EqOn s0 σ₀ (Icc a a') := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) = σ₀ t
    rw [if_pos ht.2]
  have heq1 : EqOn s0 Rmid (Icc a' b') := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t)
      = r ((t - a') / (b' - a'))
    by_cases h₁ : t ≤ a'
    · rw [if_pos h₁]
      have ht_eq : t = a' := le_antisymm h₁ ht.1
      subst ht_eq
      simp only [sub_self, zero_div]
      exact hr_end.1.symm
    · rw [if_neg h₁]
      by_cases h₂ : t ≤ b'
      · rw [if_pos h₂]
      · exfalso; linarith [ht.2, h₂]
  have heq2 : EqOn s0 σ₁ (Icc b' b) := fun t ht => by
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) = σ₁ t
    have h₁ : ¬ t ≤ a' := not_le.2 (lt_of_lt_of_le ha'm (le_trans hmb'.le ht.1))
    rw [if_neg h₁]
    by_cases h₂ : t ≤ b'
    · rw [if_pos h₂]
      have ht_eq : t = b' := le_antisymm h₂ ht.1
      subst ht_eq
      simp only [div_self (ne_of_gt (sub_pos.mpr ha'b'))]
      exact hr_end.2
    · rw [if_neg h₂]
  have hPW0 : S.IsPWFutureCausalC2 s0 a b' :=
    PWC2.trans (PWC2.piece σ₀ hCC0 heq0) (PWC2.piece Rmid hCCmid heq1)
  have hPW : S.IsPWFutureCausalC2 s0 a b :=
    PWC2.trans hPW0 (PWC2.piece σ₁ hCC2 heq2)
  have hCim : ∀ t ∈ Icc a b, s0 t ∈ C := by
    intro t ht
    show (if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t) ∈ C
    by_cases h₁ : t ≤ a'
    · rw [if_pos h₁]
      exact hC₀ t ⟨ht.1, le_trans h₁ ha'm.le⟩
    · rw [if_neg h₁]
      by_cases h₂ : t ≤ b'
      · rw [if_pos h₂]
        exact hrinC ((t - a') / (b' - a'))
          ⟨(div_pos (sub_pos.mpr (not_le.1 h₁)) (sub_pos.mpr ha'b')).le,
           (div_le_one (sub_pos.mpr ha'b')).2 (sub_le_sub_right h₂ a')⟩
      · rw [if_neg h₂]
        exact hC₁ t ⟨le_trans hmb'.le (not_le.1 h₂).le, ht.2⟩
  have hs0a : s0 a = σ₀ a := by
    show (if a ≤ a' then σ₀ a else if a ≤ b' then r ((a - a') / (b' - a')) else σ₁ a) = σ₀ a
    rw [if_pos haa'.le]
  have hs0b : s0 b = σ₁ b := by
    show (if b ≤ a' then σ₀ b else if b ≤ b' then r ((b - a') / (b' - a')) else σ₁ b) = σ₁ b
    have h₁ : ¬ b ≤ a' := not_le.2 (lt_of_lt_of_le ha'm (le_trans hmb'.le hb'b.le))
    rw [if_neg h₁, if_neg (not_le.2 hb'b)]
  -- lengths
  have hPWaa : S.IsPWFutureCausalC2 s0 a a' := PWC2.piece σ₀ hCC0 heq0
  have hPWa'b' : S.IsPWFutureCausalC2 s0 a' b' := PWC2.piece Rmid hCCmid heq1
  have hPWb'b : S.IsPWFutureCausalC2 s0 b' b := PWC2.piece σ₁ hCC2 heq2
  have hPT01 : S.properTimeC2 s0 a b' = S.properTimeC2 s0 a a' + S.properTimeC2 s0 a' b' :=
    pw_properTime_add hPWaa hPWa'b'
  have hPT : S.properTimeC2 s0 a b
      = S.properTimeC2 s0 a a' + S.properTimeC2 s0 a' b' + S.properTimeC2 s0 b' b := by
    rw [pw_properTime_add hPW0 hPWb'b, hPT01]
  have hPTsub : S.properTimeC2 s0 a b
      = S.properTimeC2 σ₀ a a' + S.properTimeC2 r 0 1 + S.properTimeC2 σ₁ b' b := by
    rw [hPT, properTime_congr_piece haa'.le heq0, properTime_congr_piece ha'b'.le heq1,
      properTime_congr_piece hb'b.le heq2]
    rw [hRPT]
  -- the strict improvement of the original splice
  have hSpl : S.properTimeC2 (splice σ₀ σ₁ m) a b
      = S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b :=
    spliceProps S σ₀ σ₁ a m b ham hmb hσ₀ hσ₁ hjoin |>.2.2.2.2.2
  have hSplit0 : S.properTimeC2 σ₀ a m = S.properTimeC2 σ₀ a a' + S.properTimeC2 σ₀ a' m :=
    pw_properTime_add (c := σ₀) (PWC2.piece σ₀ hCC0 (fun _ _ => rfl))
      (PWC2.piece σ₀ hσ₀' (fun _ _ => rfl))
  have hSplit1 : S.properTimeC2 σ₁ m b = S.properTimeC2 σ₁ m b' + S.properTimeC2 σ₁ b' b :=
    pw_properTime_add (c := σ₁) (PWC2.piece σ₁ hσ₁' (fun _ _ => rfl))
      (PWC2.piece σ₁ hCC2 (fun _ _ => rfl))
  have hstrict_total : S.properTimeC2 (splice σ₀ σ₁ m) a b < S.properTimeC2 s0 a b := by
    rw [hSpl, hSplit0, hSplit1, hPTsub]
    linarith [hsum]
  exact ⟨a', b', r, hαa', ha'm, hmb', hβb', hTLr, hr_end.1, hr_end.2, hrinC, hsum,
    hPW, hCim, hs0a, hs0b, heq0, heq2, hPTsub, hstrict_total⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
