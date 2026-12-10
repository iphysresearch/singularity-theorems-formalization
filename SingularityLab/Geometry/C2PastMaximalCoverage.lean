import SingularityLab.Geometry.C2PastNullDevelopment
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The entire maximal past trace lies on the actual C² boundary

A missing parameter inside the maximal past domain would bound the scalar
below. Its monotone limit is still inside the actual maximal domain, so
actual geodesic continuity would give a forbidden original past endpoint.
Only the maximal past part is asserted to stay on the boundary.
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

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {A : Set X} {c : ℝ → X}

/-- Absence of an original topological past endpoint forces the developing
scalar to cover the entire actual maximal past affine domain. -/
theorem c2_past_development_maximal_image {p₀ : X} {v₀ : E} {Θ : ℝ → ℝ}
    (hno : C2NoPastEnd c) (hcont : ContinuousOn Θ (Iic 0))
    (hmono : MonotoneOn Θ (Iic 0)) (h0 : Θ 0 = 0)
    (htrace : ∀ s ≤ 0, Θ s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (Θ s)) :
    Θ '' Iic 0 = S.maxDom p₀ v₀ 0 ∩ Iic 0 := by
  apply Subset.antisymm
  · rintro r ⟨s, hs, rfl⟩
    refine ⟨(htrace s hs).1, ?_⟩
    simpa only [h0, mem_Iic] using hmono hs (show (0 : ℝ) ≤ 0 by norm_num) hs
  · intro r hr
    by_contra hmiss
    let F : ℝ → ℝ := fun t => Θ (min t 0)
    have hFmono : Monotone F := by
      intro s t hst
      exact hmono (min_le_right s 0) (min_le_right t 0) (min_le_min hst le_rfl)
    have hbound : ∀ t : ℝ, r ≤ F t := by
      intro t
      by_contra hlt
      have hFr : F t < r := lt_of_not_ge hlt
      have hI : ContinuousOn Θ (Icc (min t 0) 0) := hcont.mono (fun s hs => hs.2)
      have hrI : r ∈ Icc (Θ (min t 0)) (Θ 0) := ⟨hFr.le, by simpa only [h0, mem_Iic] using hr.2⟩
      obtain ⟨s, hs, heq⟩ := intermediate_value_Icc (min_le_right t 0) hI hrI
      exact hmiss ⟨s, hs.2, heq⟩
    have hbdd : BddBelow (range F) := by
      refine ⟨r, ?_⟩
      rintro y ⟨t, rfl⟩
      exact hbound t
    let a : ℝ := ⨅ t, F t
    have hlim : Tendsto F atBot (𝓝 a) := tendsto_atBot_ciInf hFmono hbdd
    have hra : r ≤ a := le_ciInf hbound
    have ha0 : a ≤ 0 := by simpa only [F, min_self, h0] using ciInf_le hbdd (0 : ℝ)
    obtain ⟨h0D, hp, hv, hmax, hext⟩ := S.maxGeo_spec p₀ v₀ 0
    have haD : a ∈ S.maxDom p₀ v₀ 0 := hmax.1.2.1.Icc_subset hr.1 h0D ⟨hra, ha0⟩
    have hlimG := (hmax.1.continuousAt S haD).tendsto.comp hlim
    have heq : c =ᶠ[atBot] fun t => S.maxGeo p₀ v₀ 0 (F t) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      simpa only [F, min_eq_left ht] using (htrace t ht).2
    exact hno ⟨S.maxGeo p₀ v₀ 0 a, (tendsto_congr' heq).2 hlimG⟩

/-- An actual original past boundary ray with no past endpoint traces the
entire maximal past part of one actual null maximal geodesic. Initial
velocity is nonzero and future; null norm holds on its whole maximal domain.
Full-domain future orientation is not assumed or asserted here. -/
theorem exists_c2_maximalPastBoundaryTrace
    (hray : S.C2PastCausalRay c) (hno : C2NoPastEnd c)
    (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (v₀ : E) (Θ : ℝ → ℝ), v₀ ≠ 0 ∧ S.IsFutureVecC2 (c 0) v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo (c 0) v₀ 0) (S.maxDom (c 0) v₀ 0) ∧
      (∀ t ∈ S.maxDom (c 0) v₀ 0,
        S.gA (S.maxGeo (c 0) v₀ 0) (vel (S.maxGeo (c 0) v₀ 0)) (vel (S.maxGeo (c 0) v₀ 0)) t = 0) ∧
      ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧ Θ 0 = 0 ∧
      Θ '' Iic 0 = S.maxDom (c 0) v₀ 0 ∩ Iic 0 ∧
      S.maxGeo (c 0) v₀ 0 '' (S.maxDom (c 0) v₀ 0 ∩ Iic 0) = c '' Iic 0 ∧
      ∀ t ∈ S.maxDom (c 0) v₀ 0, t ≤ 0 → S.maxGeo (c 0) v₀ 0 t ∈ frontier (S.C2IFut A) := by
  obtain ⟨q₀, v₀, Θ, h0q, hv₀, hcont, hmono, h0, htrace⟩ :=
    exists_c2_past_boundary_development hray hfront
  have h0I := q₀.mem_interval h0q (show (0 : ℝ) ≤ 0 by norm_num)
  have hgraph := q₀.graph 0 h0I
  have hcausal := q₀.causal.2 (q₀.θ 0) hgraph.1
  have hvne : v₀ ≠ 0 := by rw [hv₀]; exact hcausal.2.2.1
  have hvfuture : S.IsFutureVecC2 (c 0) v₀ := by
    rw [hv₀, hgraph.2]
    exact hcausal.2.2.2.2
  obtain ⟨h0D, hp, hv, hmax, hext⟩ := S.maxGeo_spec (c 0) v₀ 0
  have hnull0 : S.gA (S.maxGeo (c 0) v₀ 0) (vel (S.maxGeo (c 0) v₀ 0))
      (vel (S.maxGeo (c 0) v₀ 0)) 0 = 0 := by
    unfold gA
    rw [hp, hv, hv₀, hgraph.2]
    exact q₀.null (q₀.θ 0) hgraph.1
  have himg := c2_past_development_maximal_image hno hcont hmono.monotoneOn h0 htrace
  refine ⟨v₀, Θ, hvne, hvfuture, hmax, ?_, hcont, hmono, h0, himg, ?_, ?_⟩
  · intro t ht
    exact (hmax.1.gA_vel_const S ht h0D).trans hnull0
  · apply Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      have htimg : t ∈ Θ '' Iic 0 := by rw [himg]; exact ht
      obtain ⟨s, hs, hst⟩ := htimg
      exact ⟨s, hs, (htrace s hs).2.trans (congrArg (S.maxGeo (c 0) v₀ 0) hst)⟩
    · rintro x ⟨s, hs, rfl⟩
      refine ⟨Θ s, ?_, (htrace s hs).2.symm⟩
      rw [← himg]
      exact ⟨s, hs, rfl⟩
  · intro t ht ht0
    have htimg : t ∈ Θ '' Iic 0 := by rw [himg]; exact ⟨ht, ht0⟩
    obtain ⟨s, hs, rfl⟩ := htimg
    rw [← (htrace s hs).2]
    exact hfront s hs

/-- Internally construct the original ray from a nonreachable boundary point
of a closed source, then obtain the actual entire maximal past boundary trace. -/
theorem exists_c2PastMaximalBoundaryTrace_of_closed {A : Set X} (hA : IsClosed A) {z : X}
    (hz : z ∈ closure (S.C2JFut A)) (hzJ : z ∉ S.C2JFut A) :
    ∃ v₀ : E, v₀ ≠ 0 ∧ S.IsFutureVecC2 z v₀ ∧
      S.IsMaximalSpacetimeGeodesic (S.maxGeo z v₀ 0) (S.maxDom z v₀ 0) ∧
      (∀ t ∈ S.maxDom z v₀ 0,
        S.gA (S.maxGeo z v₀ 0) (vel (S.maxGeo z v₀ 0)) (vel (S.maxGeo z v₀ 0)) t = 0) ∧
      ∀ t ∈ S.maxDom z v₀ 0, t ≤ 0 → S.maxGeo z v₀ 0 t ∈ frontier (S.C2IFut A) := by
  obtain ⟨c, hc0, hray, hno, hfront, hcaus⟩ := exists_c2PastGenerator hA hz hzJ
  obtain ⟨v₀, Θ, hvne, hvfuture, hmax, hnull, hcont, hmono, h0, himg, htraceimg, hmaxfront⟩ :=
    exists_c2_maximalPastBoundaryTrace hray hno hfront
  exact ⟨v₀, hvne, by simpa only [hc0] using hvfuture,
    by simpa only [hc0] using hmax, by simpa only [hc0] using hnull,
    by simpa only [hc0] using hmaxfront⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
