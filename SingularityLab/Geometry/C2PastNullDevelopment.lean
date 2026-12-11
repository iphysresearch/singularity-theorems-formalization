import SingularityLab.Geometry.C2CompactNullDevelopment
import Mathlib.Topology.ContinuousMap.Basic

/-!
# One global past scalar in one actual C² maximal geodesic

Actual compact suffixes are extended with exact old-suffix preservation.
A compatible sequence on an exhaustion of Iic 0 is glued by a neighborhood
cover. The initialized theorem chooses its actual right arc and maxGeo
internally. Maximal past domain coverage is a separate conclusion.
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

/-- Established finite suffix data used as the induction state. Every
geometric field is an actual conclusion already supplied by compact development. -/
structure C2BoundarySuffixDevelopment (S : LorentzSpacetimeC2 E X) (A : Set X)
    (c : ℝ → X) (p₀ : X) (v₀ : E) (a : ℝ) where
  nonpos : a ≤ 0
  f : ℝ → ℝ
  q : C2BoundaryArcChart S A c
  realization : q.Realization p₀ v₀
  left_mem : a ∈ q.window
  continuous : ContinuousOn f (Icc a 0)
  mono : StrictMonoOn f (Icc a 0)
  trace : ∀ s ∈ Icc a 0, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s)
  germ : f =ᶠ[𝓝[Iic (0 : ℝ)] a] realization.scalar

/-- Scalar pasting also retains both endpoint germs, including repeated nodes. -/
private theorem paste_suffix_scalars {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hb0 : b ≤ 0)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g (Icc m b))
    (hmf : StrictMonoOn f (Icc a m)) (hmg : StrictMonoOn g (Icc m b))
    (hfg : f =ᶠ[𝓝[Iic (0 : ℝ)] m] g) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc a b) ∧ StrictMonoOn h (Icc a b) ∧
      EqOn h f (Icc a m) ∧ EqOn h g (Icc m b) ∧
      h =ᶠ[𝓝[Iic (0 : ℝ)] a] f ∧ h =ᶠ[𝓝[Iic (0 : ℝ)] b] g := by
  let h : ℝ → ℝ := fun s => if s ≤ m then f s else g s
  have hfm : f m = g m := hfg.eq_of_nhdsWithin (hmb.trans hb0)
  have hleft : EqOn h f (Icc a m) := fun s hs => if_pos hs.2
  have hright : EqOn h g (Icc m b) := by
    intro s hs
    by_cases hsm : s ≤ m
    · have hsm' : s = m := le_antisymm hsm hs.1
      subst s
      exact (if_pos le_rfl).trans hfm
    · exact if_neg hsm
  have hcontL := hf.congr hleft
  have hcontR := hg.congr hright
  have hmonoL : StrictMonoOn h (Icc a m) := by
    intro s hs t ht hst
    rw [hleft hs, hleft ht]
    exact hmf hs ht hst
  have hmonoR : StrictMonoOn h (Icc m b) := by
    intro s hs t ht hst
    rw [hright hs, hright ht]
    exact hmg hs ht hst
  refine ⟨h, ?_, ?_, hleft, hright, ?_, ?_⟩
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hcontL.union_of_isClosed hcontR isClosed_Icc isClosed_Icc
  · simpa only [Icc_union_Icc_eq_Icc ham hmb] using
      hmonoL.union hmonoR (isGreatest_Icc ham) (isLeast_Icc hmb)
  · rcases ham.lt_or_eq with ham' | rfl
    · filter_upwards [(eventually_lt_nhds ham').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_pos hs.le
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · rfl
      · exact hs.symm
  · rcases hmb.lt_or_eq with hmb' | rfl
    · filter_upwards [(eventually_gt_nhds hmb').filter_mono nhdsWithin_le_nhds] with s hs
      exact if_neg (not_le.mpr hs)
    · filter_upwards [hfg] with s hs
      dsimp only [h]
      split_ifs
      · exact hs
      · rfl

/-- Extend an actual developed suffix to the left, preserving its entire
old scalar exactly. No new maximal geodesic is chosen. -/
theorem C2BoundarySuffixDevelopment.extend_left
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    {p₀ : X} {v₀ : E} {a b : ℝ} (d : C2BoundarySuffixDevelopment S A c p₀ v₀ b)
    (hab : a ≤ b) :
    ∃ d' : C2BoundarySuffixDevelopment S A c p₀ v₀ a,
      EqOn d'.f d.f (Icc b 0) := by
  obtain ⟨fL, qL, RL, haL, hfL, hmL, htraceL, hgermL, hgermR⟩ :=
    c2_past_boundary_compact_development hray hfront hab d.nonpos d.q d.realization d.left_mem
  have hjoin : fL =ᶠ[𝓝[Iic (0 : ℝ)] b] d.f := hgermR.trans d.germ.symm
  obtain ⟨f, hf, hm, heqL, heqR, hga, hg0⟩ := paste_suffix_scalars hab d.nonpos le_rfl
    hfL d.continuous hmL d.mono hjoin
  have htrace : ∀ s ∈ Icc a 0, f s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (f s) := by
    intro s hs
    by_cases hsb : s ≤ b
    · rw [heqL ⟨hs.1, hsb⟩]
      exact htraceL s ⟨hs.1, hsb⟩
    · rw [heqR ⟨(not_le.mp hsb).le, hs.2⟩]
      exact d.trace s ⟨(not_le.mp hsb).le, hs.2⟩
  exact ⟨⟨hab.trans d.nonpos, f, qL, RL, haL, hf, hm, htrace, hga.trans hgermL⟩, heqR⟩

/-- Construct one continuous strictly increasing scalar on the whole past
half-line, exactly preserving a given actual developed initial suffix. -/
theorem c2_boundary_development_exhaust
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A))
    {p₀ : X} {v₀ : E} (d₀ : C2BoundarySuffixDevelopment S A c p₀ v₀ (-1)) :
    ∃ Θ : ℝ → ℝ, ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧
      EqOn Θ d₀.f (Icc (-1) 0) ∧
      ∀ s ≤ 0, Θ s ∈ S.maxDom p₀ v₀ 0 ∧ c s = S.maxGeo p₀ v₀ 0 (Θ s) := by
  classical
  let lo : ℕ → ℝ := Nat.rec (-1) (fun _ r => r - 1)
  have hlo_formula : ∀ n, lo n = -((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num [lo]
    | succ n ih =>
      change lo n - 1 = -(((n + 1 : ℕ) : ℝ) + 1)
      rw [ih, Nat.cast_add, Nat.cast_one]
      ring
  have hlo : Antitone lo := by
    intro n m hnm
    rw [hlo_formula, hlo_formula]
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  have hext : ∀ n (d : C2BoundarySuffixDevelopment S A c p₀ v₀ (lo n)),
      ∃ d' : C2BoundarySuffixDevelopment S A c p₀ v₀ (lo (n + 1)),
        EqOn d'.f d.f (Icc (lo n) 0) := by
    intro n d
    exact d.extend_left hray hfront (hlo (Nat.le_succ n))
  choose next hnext using hext
  let ds : (n : ℕ) → C2BoundarySuffixDevelopment S A c p₀ v₀ (lo n) :=
    Nat.rec d₀ (fun n d => next n d)
  have hds : ∀ n, EqOn (ds (n + 1)).f (ds n).f (Icc (lo n) 0) := fun n => hnext n (ds n)
  have hcompat : ∀ n m, n ≤ m → EqOn (ds m).f (ds n).f (Icc (lo n) 0) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun s hs => rfl
    | succ m hnm ih =>
      intro s hs
      exact (hds m ⟨(hlo hnm).trans hs.1, hs.2⟩).trans (ih hs)
  let T := Iic (0 : ℝ)
  let K : ℕ → Set T := fun n => {x | lo n ≤ (x : ℝ)}
  let φ : (n : ℕ) → C(K n, ℝ) := fun n =>
    { toFun := fun x => (ds n).f x.1.1
      continuous_toFun := by
        let j : K n → Icc (lo n) 0 := fun x => ⟨x.1.1, x.2, x.1.2⟩
        exact (ds n).continuous.domRestrict.comp (show Continuous j by fun_prop) }
  have hKcover : ∀ x : T, ∃ n, K n ∈ 𝓝 x := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (-(x : ℝ))
    have hx : lo n < (x : ℝ) := by rw [hlo_formula]; linarith
    have hopen : IsOpen {y : T | lo n < (y : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    refine ⟨n, mem_of_superset (hopen.mem_nhds hx) ?_⟩
    intro y hy
    change lo n ≤ (y : ℝ)
    exact le_of_lt hy
  have hφ : ∀ i j (x : T) (hi : x ∈ K i) (hj : x ∈ K j),
      φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ := by
    intro i j x hi hj
    rcases le_total i j with hij | hji
    · exact (hcompat i j hij ⟨hi, x.property⟩).symm
    · exact hcompat j i hji ⟨hj, x.property⟩
  let F : C(T, ℝ) := ContinuousMap.liftCover K φ hφ hKcover
  let Θ : ℝ → ℝ := fun t => if ht : t ≤ 0 then F ⟨t, ht⟩ else 0
  have hΘsuffix : ∀ n, EqOn Θ (ds n).f (Icc (lo n) 0) := by
    intro n s hs
    dsimp only [Θ]
    rw [dif_pos hs.2]
    exact ContinuousMap.liftCover_coe (S := K) (φ := φ) (hφ := hφ) (hS := hKcover)
      (⟨⟨s, hs.2⟩, hs.1⟩ : K n)
  have hΘcont : ContinuousOn Θ (Iic 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Iic (0 : ℝ)).domRestrict Θ = (F : T → ℝ) := by
      funext t
      exact dif_pos t.property
    rw [heq]
    exact F.continuous
  refine ⟨Θ, hΘcont, ?_, hΘsuffix 0, ?_⟩
  · intro s hs t ht hst
    obtain ⟨n, hn⟩ := exists_nat_gt (-s)
    have hslo : lo n ≤ s := by rw [hlo_formula]; linarith
    have htlo : lo n ≤ t := hslo.trans hst.le
    rw [hΘsuffix n ⟨hslo, hs⟩, hΘsuffix n ⟨htlo, ht⟩]
    exact (ds n).mono ⟨hslo, hs⟩ ⟨htlo, ht⟩ hst
  · intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt (-s)
    have hslo : lo n ≤ s := by rw [hlo_formula]; linarith
    rw [hΘsuffix n ⟨hslo, hs⟩]
    exact (ds n).trace s ⟨hslo, hs⟩

/-- Internally choose an actual endpoint arc and its actual initial velocity,
then develop the whole original past ray in that single actual maxGeo.
The original parameter need only be continuous and strictly increasing in
its local arc charts. Maximal past domain coverage is not asserted here. -/
theorem exists_c2_past_boundary_development
    (hray : S.C2PastCausalRay c) (hfront : ∀ s ≤ 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (q₀ : C2BoundaryArcChart S A c) (v₀ : E) (Θ : ℝ → ℝ),
      0 ∈ q₀.window ∧ v₀ = vel (E := E) q₀.γ (q₀.θ 0) ∧
      ContinuousOn Θ (Iic 0) ∧ StrictMonoOn Θ (Iic 0) ∧ Θ 0 = 0 ∧
      ∀ s ≤ 0, Θ s ∈ S.maxDom (c 0) v₀ 0 ∧ c s = S.maxGeo (c 0) v₀ 0 (Θ s) := by
  obtain ⟨q₀, h0q⟩ := c2_boundary_arc_chart_cover hray hfront 0 le_rfl
  have h0I := q₀.mem_interval h0q le_rfl
  have hr := (q₀.graph 0 h0I).1
  have hrI : q₀.θ 0 ∈ Ioo (-q₀.κ) (1 + q₀.κ) := by
    constructor <;> linarith [q₀.κ_pos, hr.1, hr.2]
  let v₀ := vel (E := E) q₀.γ (q₀.θ 0)
  have hinit := c2_geodesic_into_maxGeo q₀.geo hrI
  rw [← (q₀.graph 0 h0I).2] at hinit
  have hinto : ∀ r ∈ Ioo (-q₀.κ) (1 + q₀.κ),
      1 * r + -q₀.θ 0 ∈ S.maxDom (c 0) v₀ 0 ∧
        q₀.γ r = S.maxGeo (c 0) v₀ 0 (1 * r + -q₀.θ 0) := by
    simpa only [one_mul, sub_eq_add_neg] using hinit
  let R₀ : q₀.Realization (c 0) v₀ := ⟨1, -q₀.θ 0, zero_lt_one, hinto⟩
  obtain ⟨f, qL, RL, haL, hf, hm, htrace, hleft, hright⟩ :=
    c2_past_boundary_compact_development hray hfront (show (-1 : ℝ) ≤ 0 by norm_num)
      le_rfl q₀ R₀ h0q
  let d₀ : C2BoundarySuffixDevelopment S A c (c 0) v₀ (-1) :=
    ⟨by norm_num, f, qL, RL, haL, hf, hm, htrace, hleft⟩
  obtain ⟨Θ, hΘcont, hΘmono, hΘf, hΘtrace⟩ := c2_boundary_development_exhaust hray hfront d₀
  refine ⟨q₀, v₀, Θ, h0q, rfl, hΘcont, hΘmono, ?_, hΘtrace⟩
  rw [hΘf (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)]
  have heq := hright.eq_of_nhdsWithin (show (0 : ℝ) ≤ 0 by norm_num)
  simpa only [C2BoundaryArcChart.Realization.scalar, R₀, one_mul, add_neg_cancel] using heq

end LorentzSpacetimeC2
end SingularityLab.Geometry
