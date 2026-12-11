import SingularityLab.Geometry.C2GreedyCausalCover
import SingularityLab.Geometry.C2CausalCoreHelpers

/-!
Source-backed actual local C² log-length readings and
finite SC causal covers of a compact set. Every cover field is constructed from
actual LocalComparisonAt and actual SC; there is NO global length-bound field.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

namespace C2LocalChart
variable {p : X} (L : S.C2LocalChart p)

/-- The actual outer SG27 comparison set, not an independently supplied region. -/
abbrev outerSet : Set X := chartBallSet L.e (L.e p) L.ro

/-- The actual local radial proper-time reading. -/
noncomputable abbrev logLength (x y : X) : ℝ := S.logRho L.e L.he L.Φ x y

theorem outerSet_mem_nhds : L.outerSet ∈ 𝓝 p := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  exact hRO.mem_nhds (hUR hpU)

/-- Actual C² metric and C¹ local log regularity give joint continuity of length. -/
theorem continuousOn_logLength :
    ContinuousOn (fun q : X × X => L.logLength q.1 q.2)
      (L.outerSet ×ˢ L.outerSet) := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  intro q hq
  have hx := hq.1
  have hy := hq.2
  have hfirst : ContinuousAt (fun z : X × X => L.e z.1) q :=
    (L.e.continuousAt hx.1).comp continuousAt_fst
  have hsecond : ContinuousAt (fun z : X × X => L.e z.2) q :=
    (L.e.continuousAt hy.1).comp continuousAt_snd
  have hlog : ContinuousAt (fun z : X × X => L.Φ (L.e z.1) (L.e z.2)) q :=
    (contDiffAt_log hLog hx.2 hy.2).continuousAt.comp
      (f := fun z : X × X => (L.e z.1, L.e z.2)) (x := q)
      (hfirst.prodMk hsecond)
  have hxU : L.e q.1 ∈ (S.metric L.e L.he).U := by
    rw [S.domain]
    exact hD.1 (ball_r_sub hLog hx.2)
  have hg : ContinuousAt (fun z : X × X => (S.metric L.e L.he).g (L.e z.1)) q :=
    ((S.metric L.e L.he).contDiffAt_g hxU).continuousAt.comp
      (f := fun z : X × X => L.e z.1) (x := q) hfirst
  show ContinuousWithinAt (fun z : X × X => Real.sqrt
    (-((S.metric L.e L.he).g (L.e z.1) (L.Φ (L.e z.1) (L.e z.2))
      (L.Φ (L.e z.1) (L.e z.2))))) (L.outerSet ×ˢ L.outerSet) q
  exact (((hg.clm_apply hlog).clm_apply hlog).neg.sqrt).continuousWithinAt

/-- EVERY actual finite PW connector staying in the actual comparison region
has length bounded by the actual radial log reading of its endpoints. -/
theorem properTimeC2_le_logLength {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b)
    (htrace : ∀ t ∈ Icc a b, c t ∈ L.outerSet) :
    S.properTimeC2 c a b ≤ L.logLength (c a) (c b) := by
  rcases L.hcmp with ⟨hdata,hRad,hQ,hPC,hPT,hPWC,hPWT,hconn,hmax⟩
  rcases hdata with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hca := htrace a ⟨le_rfl, (hc.lt (fun _ _ _ h => h.1)).le⟩
  have hcmp := hPWC (c a) hca c a b hc htrace (logRel0_self hLog hca)
  have hlen := hcmp.2.2.1
  rw [logRho_self hLog hca, sub_zero] at hlen
  exact hlen

end C2LocalChart

/-- A transparent finite actual SC cover, all of whose fields are constructed
below. It stores no global length estimate, limit curve or maximizing conclusion. -/
structure C2CausalCover (S : LorentzSpacetimeC2 E X) (K : Set X) where
  L : ∀ x : X, S.C2LocalChart x
  V : X → Set X
  V' : X → Set X
  F : Finset X
  hFK : ∀ i ∈ F, i ∈ K
  hcov : K ⊆ ⋃ i ∈ F, V i
  hVo : ∀ i ∈ F, IsOpen (V i)
  hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i
  hVc : ∀ i ∈ F, IsCompact (closure (V i))
  hV'R : ∀ i ∈ F, V' i ⊆ (L i).outerSet
  hsc : ∀ i ∈ F, ∀ (c : ℝ → X) (a b : ℝ),
    S.IsPWFutureCausalC2 c a b → c a ∈ V' i → c b ∈ V' i →
      ∀ t ∈ Icc a b, c t ∈ (L i).outerSet

/-- The finite actual cover is DERIVED from compactness and actual SC at K. -/
theorem exists_c2CausalCover (S : LorentzSpacetimeC2 E X) {K : Set X}
    (hK : IsCompact K) (hsc : ∀ x ∈ K, S.C2StronglyCausalAt x) :
    Nonempty (C2CausalCover S K) := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let L : ∀ x : X, S.C2LocalChart x :=
    fun x => Classical.choice (S.exists_c2LocalChart x)
  have h1 : ∀ x : X, ∃ V' : Set X, x ∈ K →
      V' ∈ 𝓝 x ∧ V' ⊆ (L x).outerSet ∧
      ∀ (c : ℝ → X) (a b : ℝ), S.IsPWFutureCausalC2 c a b →
        c a ∈ V' → c b ∈ V' → ∀ t ∈ Icc a b, c t ∈ (L x).outerSet := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨V', hV', hV'R, hprop⟩ := hsc x hx _ (L x).outerSet_mem_nhds
      refine ⟨V', fun _ => ⟨hV', hV'R, ?_⟩⟩
      intro c a b hc hca hcb
      exact hprop c a b ⟨(hc.lt (fun _ _ _ h => h.1)).le, hc⟩ hca hcb
    · exact ⟨univ, fun h => absurd h hx⟩
  choose V' hV' using h1
  have h2 : ∀ x : X, ∃ V : Set X, x ∈ K →
      IsOpen V ∧ x ∈ V ∧ closure V ⊆ V' x ∧ IsCompact (closure V) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨V, hVo, hxV, hcl, hcomp⟩ := exists_open_between_and_isCompact_closure
        (isCompact_singleton (x := x)) isOpen_interior
        (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (hV' x hx).1))
      exact ⟨V, fun _ => ⟨hVo, singleton_subset_iff.1 hxV,
        hcl.trans interior_subset, hcomp⟩⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose V hV using h2
  obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover V
    (fun x hx => (hV x hx).1.mem_nhds (hV x hx).2.1)
  exact ⟨⟨L, V, V', F, hFK, hcov, fun i hi => (hV i (hFK i hi)).1,
    fun i hi => (hV i (hFK i hi)).2.2.1,
    fun i hi => (hV i (hFK i hi)).2.2.2,
    fun i hi => (hV' i (hFK i hi)).2.1,
    fun i hi => (hV' i (hFK i hi)).2.2⟩⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
