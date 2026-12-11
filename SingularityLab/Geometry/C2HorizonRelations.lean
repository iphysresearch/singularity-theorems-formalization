import SingularityLab.Geometry.C2PastTimelikeExistence
import SingularityLab.Geometry.C2FollowingRay

/-!
Actual C² development relation algebra. Intended
C2PastFollowing import is the root's in-progress actual c2_exists_following API.
Every curve below remains the original finite PW timelike/causal class. No GH,
Cauchy surface, trapped-existence or causal-disconnection provider is used.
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

/-- Pure topology: a nearby right-hand parameter remains in a prescribed neighbourhood. -/
theorem c2_exists_near_right {c : ℝ → X} {a b τ : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hτ : τ ∈ Icc a b) (hτb : τ < b)
    {W : Set X} (hW : W ∈ 𝓝 (c τ)) : ∃ u ∈ Ioo τ b, c u ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc τ hτ).preimage_mem_nhdsWithin hW)
  let u := min (τ + δ / 2) ((τ + b) / 2)
  have hu1 : τ < u := lt_min (by linarith) (by linarith)
  have hu2 : u ≤ τ + δ / 2 := min_le_left _ _
  have hu3 : u ≤ (τ + b) / 2 := min_le_right _ _
  refine ⟨u, ⟨hu1, by linarith⟩, hball ⟨?_, ⟨by linarith [hτ.1], by linarith⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Pure topology: the corresponding nearby left-hand parameter. -/
theorem c2_exists_near_left {c : ℝ → X} {a b τ : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hτ : τ ∈ Icc a b) (haτ : a < τ)
    {W : Set X} (hW : W ∈ 𝓝 (c τ)) : ∃ u ∈ Ioo a τ, c u ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc τ hτ).preimage_mem_nhdsWithin hW)
  let u := max (τ - δ / 2) ((τ + a) / 2)
  have hu1 : u < τ := max_lt (by linarith) (by linarith)
  have hu2 : τ - δ / 2 ≤ u := le_max_left _ _
  have hu3 : (τ + a) / 2 ≤ u := le_max_right _ _
  refine ⟨u, ⟨by linarith, hu1⟩,
    hball ⟨?_, ⟨by linarith, by linarith [hτ.2]⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}

/-- Correspondence of actual causal and timelike developments. -/
theorem mem_c2DPlus_of_chron (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    {y d : X} (hy : y ∈ S.C2IFut Z) (hd : d ∈ S.C2DPlusT (S.C2EFut Z))
    (hyd : S.C2Chron y d) : y ∈ S.C2DPlus (S.C2EFut Z) := by
  intro c hc hc0
  by_contra hno
  push Not at hno
  obtain ⟨ĉ, hĉ, hĉ0, hĉcl⟩ :=
    c2_exists_past_ray_in_closure hZc hy hc hc0 hno
  obtain ⟨c', hc', hc'0, hfol⟩ := c2_exists_following hsc hĉ (hĉ0 ▸ hyd)
  obtain ⟨s, hs, hsA⟩ := hd c' hc' hc'0
  obtain ⟨t, ht, htc⟩ := hfol s hs
  exact hsA.2 (S.mem_c2IFut_of_closure_c2JFut_chron (hĉcl t ht) htc)

/-- An actual open set lies inside the causal development, hence inside its interior. -/
theorem subset_interior_c2DPlus (hsc : S.C2StronglyCausal) (hZc : IsClosed Z) :
    S.C2IFut Z ∩ S.C2IPast (S.C2DPlusT (S.C2EFut Z)) ⊆
      interior (S.C2DPlus (S.C2EFut Z)) :=
  interior_maximal
    (fun _ ⟨hy, _, hd, hyd⟩ => mem_c2DPlus_of_chron hsc hZc hy hd hyd)
    ((S.isOpen_c2IFut Z).inter (isOpen_c2IPast _))

/-- Timelike development is inherited to earlier points that lie in IFut Z. -/
theorem mem_c2DPlusT_of_chron {y d : X} (hy : y ∈ S.C2IFut Z)
    (hd : d ∈ S.C2DPlusT (S.C2EFut Z)) (hyd : S.C2Chron y d) :
    y ∈ S.C2DPlusT (S.C2EFut Z) := by
  intro c hc hc0
  obtain ⟨κ, a, b, hκ, hκa, hκb, hκR⟩ := hyd
  have hab : a < b := hκ.lt (fun _ _ _ h => h.1)
  obtain ⟨t, ht, htA⟩ := hd (c2AppendRay κ a b c)
    ⟨C2PastTimelikeRay.append hκ hc.1 (hκa.trans hc0.symm), hc.2.append κ a b⟩
    (by rw [c2AppendRay_zero hab, hκb])
  rcases le_or_gt t (a - b) with h | h
  · rw [c2AppendRay_of_le h] at htA
    exact ⟨_, by linarith, htA⟩
  · rw [c2AppendRay_of_lt h] at htA
    exfalso
    obtain ⟨z, hz, hzy⟩ := hy
    have hyt : S.C2Chron y (κ (t + b)) := by
      rw [← hκa]
      exact ⟨κ, a, t + b, hκ.restrict le_rfl (by linarith) (by linarith),
        rfl, rfl, fun _ _ => mem_univ _⟩
    exact htA.2 ⟨z, hz, hzy.trans hyt⟩

/-- An actual past-inextendible timelike curve wholly in IFut Z misses closure DPlusT. -/
theorem not_mem_closure_c2DPlusT {γ : ℝ → X}
    (hγ : S.C2IsPastInextTimelike γ) (hγI : ∀ t ≤ 0, γ t ∈ S.C2IFut Z)
    {s : ℝ} (hs : s ≤ 0) : γ s ∉ closure (S.C2DPlusT (S.C2EFut Z)) := by
  intro hcl
  have hw' : S.C2Chron (γ (s - 1)) (γ s) := hγ.1.chron (by linarith) hs
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff_nhds.1 hcl _
    ((S.isOpen_c2ChronFuture _).mem_nhds hw')
  obtain ⟨κ, a, b, hκ, hκa, hκb, hκR⟩ := hdU
  have hab : a < b := hκ.lt (fun _ _ _ h => h.1)
  have hray : S.C2IsPastInextTimelike (fun t => γ (t + (s - 1))) :=
    ⟨hγ.1.shift (by linarith), hγ.2.shift _⟩
  obtain ⟨t, ht, htA⟩ := hdD (c2AppendRay κ a b (fun t => γ (t + (s - 1))))
    ⟨C2PastTimelikeRay.append hκ hray.1 (by rw [hκa]; simp),
      hray.2.append κ a b⟩
    (by rw [c2AppendRay_zero hab, hκb])
  rcases le_or_gt t (a - b) with h | h
  · rw [c2AppendRay_of_le h] at htA
    exact htA.2 (hγI _ (by linarith))
  · rw [c2AppendRay_of_lt h] at htA
    obtain ⟨z, hz, hzw⟩ := hγI (s - 1) (by linarith)
    have hwt : S.C2Chron (γ (s - 1)) (κ (t + b)) := by
      rw [← hκa]
      exact ⟨κ, a, t + b, hκ.restrict le_rfl (by linarith) (by linarith),
        rfl, rfl, fun _ _ => mem_univ _⟩
    exact htA.2 ⟨z, hz, hzw.trans hwt⟩

/-- Actual exit step: outside the development but inside IFut, a whole past
inextendible timelike ray stays inside IFut. -/
theorem exists_c2_good_ray (hsc : S.C2StronglyCausal) (hZc : IsClosed Z)
    {q : X} (hq : q ∈ S.C2IFut Z) (hqD : q ∉ S.C2DPlusT (S.C2EFut Z)) :
    ∃ γ : ℝ → X, S.C2IsPastInextTimelike γ ∧ γ 0 = q ∧
      ∀ t ≤ 0, γ t ∈ S.C2IFut Z := by
  classical
  simp only [C2DPlusT, mem_ofPred_eq, not_forall, not_exists, not_and] at hqD
  obtain ⟨σ, hσ, hσ0, hσA⟩ := hqD
  have hσc : ContinuousOn σ (Icc (-1) 0) := (hσ.1 (-1) (by norm_num)).continuousOn
  obtain ⟨u, hu, huI⟩ := c2_exists_near_left hσc ⟨by norm_num, le_rfl⟩ (by norm_num)
    ((S.isOpen_c2IFut Z).mem_nhds (hσ0 ▸ hq))
  have hray : S.C2IsPastInextCausal (fun t => σ (t + u)) :=
    ⟨hσ.1.causal.shift hu.2.le, hσ.2.shift u⟩
  obtain ⟨ĉ, hĉ, hĉ0, hĉcl⟩ := c2_exists_past_ray_in_closure hZc huI hray (by simp)
    (fun t ht h => hσA (t + u) (by linarith [hu.2]) h)
  have hchr : S.C2Chron (ĉ 0) q := by
    rw [hĉ0, ← hσ0]
    exact hσ.1.chron hu.2 le_rfl
  obtain ⟨γ, hγ, hγ0, hfol⟩ := c2_exists_following hsc hĉ hchr
  refine ⟨γ, hγ, hγ0, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := hfol s hs
  exact S.mem_c2IFut_of_closure_c2JFut_chron (hĉcl t ht) h

/-- Horismos starts in the causal future of its original source. -/
theorem c2JFut_c2EFut_subset (Z : Set X) :
    S.C2JFut (S.C2EFut Z) ⊆ S.C2JFut Z := by
  rintro x ⟨a, ha, hax⟩
  obtain ⟨z, hz, hza⟩ := ha.1
  exact ⟨z, hz, hza.trans hax⟩

/-- This closure inclusion uses actual timelike-ray existence, not a vacuous quantifier. -/
theorem closure_c2DPlusT_subset (Z : Set X) :
    closure (S.C2DPlusT (S.C2EFut Z)) ⊆ closure (S.C2JFut Z) :=
  closure_mono fun _ hx => c2JFut_c2EFut_subset Z (c2DPlusT_subset_c2JFut _ hx)

end LorentzSpacetimeC2
end SingularityLab.Geometry
