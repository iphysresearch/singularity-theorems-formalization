import SingularityLab.Geometry.C2CausalSets
import SingularityLab.Geometry.C2PastCausalRay

/-!
# An actual C² causal ray in a future boundary

For a closed source set, a point in the closure of its actual causal future which is
not actually causally reachable admits a past causal ray entirely in the boundary of
the chronological future. This is a boundary causal ray, not yet a null geodesic.
NoPastEnd means exactly absence of a topological past limit.
-/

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

/-- Two points on the chronological future boundary cannot be chronologically related. -/
theorem not_c2Chron_of_mem_frontier {A : Set X} {x y : X}
    (hx : x ∈ frontier (S.C2IFut A)) (hy : y ∈ frontier (S.C2IFut A)) :
    ¬ S.C2Chron x y := by
  rw [(S.isOpen_c2IFut A).frontier_eq] at hx hy
  intro hxy
  have hxJ : x ∈ closure (S.C2JFut A) := by
    rw [S.closure_c2JFut_eq_closure_c2IFut A]
    exact hx.1
  exact hy.2 (S.mem_c2IFut_of_closure_c2JFut_chron hxJ hxy)

/-- The non-reachable branch of a closed source's future boundary contains an actual
past causal ray with no topological past endpoint. All finite suffixes retain the
original future time orientation. This theorem makes no geodesic assertion. -/
theorem exists_c2PastGenerator {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ β : ℝ → X, β 0 = z ∧ S.C2PastCausalRay β ∧ C2NoPastEnd β ∧
      (∀ s ≤ 0, β s ∈ frontier (S.C2IFut A)) ∧
      (∀ s ≤ 0, S.C2Caus (β s) z) := by
  classical
  have hzI : z ∈ closure (S.C2IFut A) := by
    rw [← S.closure_c2JFut_eq_closure_c2IFut A]
    exact hz
  obtain ⟨𝒰, h𝒰I, h𝒰z⟩ := mem_closure_iff_ultrafilter.1 hzI
  have hcurve : ∀ w : X, ∃ (c : ℝ → X) (a b : ℝ), w ∈ S.C2IFut A →
      S.IsPWFutureTimelikeC2 c a b ∧ c a ∈ A ∧ c b = w := by
    intro w
    by_cases hw : w ∈ S.C2IFut A
    · obtain ⟨x, hx, c, a, b, hc, hca, hcb, _⟩ := hw
      exact ⟨c, a, b, fun _ => ⟨hc, hca ▸ hx, hcb⟩⟩
    · exact ⟨fun _ => w, 0, 1, fun h => absurd h hw⟩
  choose c a b hc using hcurve
  have hcausal : ∀ᶠ w in 𝒰, S.IsPWFutureCausalC2 (c w) (a w) (b w) := by
    filter_upwards [h𝒰I] with w hw using pw_timelike_causal (hc w hw).1
  have hfinal : Tendsto (fun w => c w (b w)) 𝒰 (𝓝 z) := by
    have heq : (fun w => c w (b w)) =ᶠ[(𝒰 : Filter X)] id := by
      filter_upwards [h𝒰I] with w hw using (hc w hw).2.2
    exact (tendsto_id.mono_left h𝒰z).congr' heq.symm
  rcases pastQuasiLimit 𝒰 c a b hcausal hfinal with hfinite | hchain
  · obtain ⟨x, hx, hxz⟩ := hfinite
    have hxA : x ∈ A := hA.mem_of_tendsto hx (by
      filter_upwards [h𝒰I] with w hw using (hc w hw).2.1)
    exact (hzJ ⟨x, hxA, hxz⟩).elim
  · obtain ⟨y, t, q, L, r, hy0, _, _, hlim, hbd, hlinks, _, hno⟩ := hchain
    have hyJ : ∀ j, y j ∈ closure (S.C2JFut A) := by
      intro j
      refine mem_closure_of_tendsto (hlim j) ?_
      filter_upwards [h𝒰I, hbd j] with w hw hb
      have hprefix : S.C2Caus (c w (a w)) (c w (t j w)) := by
        rcases eq_or_lt_of_le (hb.1.trans hb.2.1.le) with heq | hlt
        · exact Or.inl (congrArg (c w) heq)
        · exact Or.inr ⟨c w, a w, t j w,
            (pw_timelike_causal (hc w hw).1).restrict le_rfl hlt hb.2.2.1,
            rfl, rfl, fun _ _ => mem_univ _⟩
      exact ⟨c w (a w), (hc w hw).2.1, hprefix⟩
    have hcaus : ∀ j, S.C2Caus (y (j + 1)) (y j) := by
      intro j
      rcases (hlinks j).2.2.1 with heq | ⟨d, u, v, hd, hdu, hdv, _⟩
      · exact Or.inl heq
      · exact Or.inr ⟨d, u, v, hd, hdu, hdv, fun _ _ => mem_univ _⟩
    obtain ⟨β, hβnat, hβray, hβend⟩ := exists_c2PastCausalRay_of_vertices y hcaus
      (fun j => (hlinks j).2.2.2) hno
    have hβ0 : β 0 = z := by simpa using (hβnat 0).trans hy0
    have hβz : ∀ s ≤ 0, S.C2Caus (β s) z := by
      intro s hs
      rcases eq_or_lt_of_le hs with heq | hlt
      · subst s
        exact Or.inl hβ0
      · exact Or.inr ⟨β, s, 0, hβray s hlt, rfl, hβ0, fun _ _ => mem_univ _⟩
    refine ⟨β, hβ0, hβray, hβend, ?_, hβz⟩
    intro s hs
    have hsJ : β s ∈ closure (S.C2JFut A) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (-s)
      have hns : -(n : ℝ) < s := by linarith
      have hn0 : -(n : ℝ) < 0 := hns.trans_le hs
      have hlink : S.C2Caus (y n) (β s) := by
        rw [← hβnat n]
        exact Or.inr ⟨β, -(n : ℝ), s, (hβray _ hn0).restrict le_rfl hns hs,
          rfl, rfl, fun _ _ => mem_univ _⟩
      exact S.mem_closure_c2JFut_of_caus (hyJ n) hlink
    rw [(S.isOpen_c2IFut A).frontier_eq]
    refine ⟨?_, ?_⟩
    · rw [← S.closure_c2JFut_eq_closure_c2IFut A]
      exact hsJ
    · rintro ⟨x, hxA, hxβ⟩
      exact hzJ (S.c2IFut_subset_c2JFut A ⟨x, hxA, hxβ.trans_caus (hβz s hs)⟩)

end LorentzSpacetimeC2
end SingularityLab.Geometry
