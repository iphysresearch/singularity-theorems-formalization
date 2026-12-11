import SingularityLab.Geometry.SG28Radial

/-!
# SG-28 §6a: internal shortening at an arbitrary actual corner

For arbitrary actual `C¹` future causal pieces `σ₀` on `[a,m]` and `σ₁` on `[m,b]` with a common
join `σ₀ m = σ₁ m` and any parameter window `a < α < m < β < b`, the chart `chartAt E (σ₀ m)` at
the join and the frozen SG-27 comparison data at its centre give an open inner ball `U` and an
outer ball `R` around the join.  By continuity both pieces lie in `U` on a small two-sided window
around `m`.  A piece cannot be constantly equal to the join on a one-sided interval inside that
window: its chart reading would be locally constant there, the one-sided derivative at `m` would
be `0` by uniqueness of the one-sided derivative, and the actual velocity `vel σ m` would vanish,
which contradicts the actual `C¹` causal piece.  Hence some `α < a' < m < b' < β` has both
shortened ends distinct from the join, both shortened pieces still lie in `R`, and the §4
strict-corner conclusion transfers to the shortened splice.

The chart, the point `p`, the data `ρ, κ, ro, ri, Φ` and the shortened parameters `a'`, `b'` are
all constructed here; `CornerShrinkProps` takes none of them as hypotheses.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- §6a: internal shortening at an arbitrary actual corner. -/
theorem shrinkProps (S : LorentzSpacetimeC2 E X) : CornerShrinkProps S := by
  intro σ₀ σ₁ a m b α β ham hmb haα hαm hmβ hβb hσ₀ hσ₁ hjoin hnot
  obtain ⟨ρ, κ, ro, ri, Φ, hLC⟩ :=
    localComparisonAt_exists S (chartAt E (σ₀ m)) (chart_mem_atlas E (σ₀ m))
      (mem_chart_source E (σ₀ m))
  obtain ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG, hRopen, hUopen, hpU, hUR, hT₀, hrad⟩ :=
    hLC.1
  let U : Set X := chartBallSet (chartAt E (σ₀ m)) (chartAt E (σ₀ m) (σ₀ m)) ri
  let R : Set X := chartBallSet (chartAt E (σ₀ m)) (chartAt E (σ₀ m) (σ₀ m)) ro
  have hpU' : σ₀ m ∈ U := hpU
  have hUo : IsOpen U := hUopen
  have hUR' : U ⊆ R := hUR
  have hcont0 : ContinuousAt σ₀ m := (hσ₀.2 m ⟨ham.le, le_rfl⟩).1
  have hcont1 : ContinuousAt σ₁ m := (hσ₁.2 m ⟨le_rfl, hmb.le⟩).1
  have hU0 : ∀ᶠ t in 𝓝 m, σ₀ t ∈ U := hcont0.preimage_mem_nhds (hUo.mem_nhds hpU')
  have hU1 : ∀ᶠ t in 𝓝 m, σ₁ t ∈ U :=
    hcont1.preimage_mem_nhds (hUo.mem_nhds (hjoin ▸ hpU'))
  obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.eventually_nhds_iff.mp hU0
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hU1
  have hpos : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  have ha'ex : ∃ a' ∈ Ioo (max α (m - min δ₀ δ₁)) m, σ₀ a' ≠ σ₀ m := by
    by_contra hcon
    push Not at hcon
    have hLm : max α (m - min δ₀ δ₁) < m :=
      max_lt hαm (by linarith)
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
    have hmM : m < min β (m + min δ₀ δ₁) :=
      lt_min hmβ (by linarith)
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
  have hβb' : b' < β := lt_of_lt_of_le hb'I.2 (min_le_left β (m + min δ₀ δ₁))
  have hleft : m - a' < min δ₀ δ₁ := by
    have h3 : m - min δ₀ δ₁ ≤ max α (m - min δ₀ δ₁) := le_max_right _ _
    linarith [ha'I.1]
  have hright : b' - m < min δ₀ δ₁ := by
    have h3 : min β (m + min δ₀ δ₁) ≤ m + min δ₀ δ₁ := min_le_right _ _
    linarith [hb'I.2]
  have hdistL : ∀ t ∈ Icc a' m, dist t m < δ₀ := by
    intro t ht
    have hdt : dist t m = m - t := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2]), neg_sub]
    rw [hdt]
    linarith [min_le_left δ₀ δ₁, ht.1]
  have hdistR : ∀ t ∈ Icc m b', dist t m < δ₁ := by
    intro t ht
    have hdt : dist t m = t - m := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    rw [hdt]
    linarith [min_le_right δ₀ δ₁, ht.2]
  have hxU : σ₀ a' ∈ U := hb₀ (hdistL a' ⟨le_rfl, ha'I.2.le⟩)
  have hyU : σ₁ b' ∈ U := hb₁ (hdistR b' ⟨hb'I.1.le, le_rfl⟩)
  have hR₀' : ∀ t ∈ Icc a' m, σ₀ t ∈ R := fun t ht => hUR' (hb₀ (hdistL t ht))
  have hR₁' : ∀ t ∈ Icc m b', σ₁ t ∈ R := fun t ht => hUR' (hb₁ (hdistR t ht))
  have hσ₀' : S.CCPiece σ₀ a' m :=
    ⟨ha'I.2, fun t ht =>
      hσ₀.2 t ⟨le_trans (le_of_lt (lt_trans haα hαa')) ht.1, ht.2⟩⟩
  have hσ₁' : S.CCPiece σ₁ m b' :=
    ⟨hb'I.1, fun t ht =>
      hσ₁.2 t ⟨ht.1, le_trans ht.2 (le_of_lt (lt_trans hβb' hβb))⟩⟩
  have hstrict := cornerStrictProps (S := S) (e := chartAt E (σ₀ m))
    (he := chart_mem_atlas E (σ₀ m)) (p := σ₀ m) (ρ := ρ) (κ := κ) (ro := ro) (ri := ri)
    (Φ := Φ) hLC.1 hLC.2.2.2.2.2.1 hLC.2.2.2.2.2.2.2.2 σ₀ σ₁ a' m b' ha'I.2 hb'I.1
    hσ₀' hσ₁' hjoin hR₀' hR₁' hxU hyU ha'ne hb'ne hnot
  refine ⟨chartAt E (σ₀ m), chart_mem_atlas E (σ₀ m), σ₀ m, ρ, κ, ro, ri, Φ, a', b', ?_⟩

  exact ⟨mem_chart_source E (σ₀ m), hLC, hαa', ha'I.2, hb'I.1, hβb', hσ₀', hσ₁', ha'ne, hb'ne,
    hxU, hyU, hR₀', hR₁', hstrict.2.1, hstrict.2.2.1, hstrict.2.2.2.1,
    hstrict.2.2.2.2.1, hstrict.2.2.2.2.2.1, hstrict.2.2.2.2.2.2⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
