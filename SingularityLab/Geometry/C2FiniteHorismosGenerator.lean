import SingularityLab.Geometry.C2FiniteNullDevelopment
import SingularityLab.Geometry.C2BoundaryInitialNullArc
import SingularityLab.Geometry.C2HorismosCausalWitness

/-!
Finite original PW boundary witnesses are developed in ONE
actual maxGeo, anchored at the original initial point via the actual initial null arc.
Only a finite local arc cover is used. No past-ray extension, initial normality, completeness,
strong causality or GH is assumed. Import names above are the intended production names.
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
variable {S : LorentzSpacetimeC2 E X}

/-- A finite boundary curve ending at original parameter 0 has a genuine increasing affine
development in the actual maxGeo through its INITIAL point. All initial causal facts are
derived from its constructed actual initial null arc. -/
theorem exists_c2_finite_boundary_development {A : Set X} {c : ℝ → X} {a : ℝ}
    (hc : S.IsPWFutureCausalC2 c a 0)
    (hfront : ∀ s ∈ Icc a 0, c s ∈ frontier (S.C2IFut A)) :
    ∃ (v₀ : E) (f : ℝ → ℝ), v₀ ≠ 0 ∧ S.IsFutureVecC2 (c a) v₀ ∧
      (S.met (c a)).g (chartAt E (c a) (c a)) v₀ v₀ = 0 ∧
      ContinuousOn f (Icc a 0) ∧ StrictMonoOn f (Icc a 0) ∧ f a = 0 ∧ 0 < f 0 ∧
      ∀ s ∈ Icc a 0, f s ∈ S.maxDom (c a) v₀ 0 ∧
        c s = S.maxGeo (c a) v₀ 0 (f s) := by
  have ha : a < 0 := hc.lt (fun _ _ _ h => h.1)
  obtain ⟨v, hav, hv0, κ, γ, θ, hκ, huv, hθc, hθm, hθa, hθv,
    hgraph, himage, hgeo, hcc, hnull, hbound⟩ := c2_boundary_initial_null_arc hc hfront
  let q : C2BoundaryArcChart S A c :=
    ⟨a, v, κ, γ, θ, hκ, huv, hv0, hθc, hθm, hgraph, hgeo, hcc, hnull, hbound⟩
  have haI : a ∈ Icc a v := ⟨le_rfl, hav.le⟩
  have hγ0 : γ 0 = c a := by
    have h := (hgraph a haI).2
    rw [hθa] at h
    exact h.symm
  let v₀ := vel (E := E) γ 0
  have hzero : (0 : ℝ) ∈ Ioo (-κ) (1 + κ) := by constructor <;> linarith
  have hinit := c2_geodesic_into_maxGeo hgeo hzero
  rw [hγ0] at hinit
  have hinto : ∀ r ∈ Ioo (-q.κ) (1 + q.κ),
      1 * r + 0 ∈ S.maxDom (c a) v₀ 0 ∧
        q.γ r = S.maxGeo (c a) v₀ 0 (1 * r + 0) := by
    simpa only [one_mul, add_zero, sub_zero] using hinit
  let R : q.Realization (c a) v₀ := ⟨1, 0, zero_lt_one, hinto⟩
  have hRa : R.scalar a = 0 := by
    change 1 * θ a + 0 = 0
    rw [hθa]
    ring
  let m : ℝ := (a + v) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmv : m < v := by dsimp only [m]; linarith
  have hm0 : m ≤ 0 := hmv.le.trans hv0
  have hmq : m ∈ q.window := by
    refine ⟨ham, ?_⟩
    change m < if v = 0 then 1 else v
    split_ifs with hv
    · linarith
    · exact hmv
  have hcover : ∀ t ∈ Icc m 0, ∃ q : C2BoundaryArcChart S A c, t ∈ q.window := by
    intro t ht
    have hta : a < t := ham.trans_le ht.1
    obtain ⟨u, v, hau, hut, htv, hv0, htv', κ, γ, θ, hκ, huv,
      hcont, hmono, hθu, hθv, hgraph, himage, hgeo, hcc, hnull, hbound⟩ :=
      c2_boundary_local_null_arc hc hfront ⟨hta, ht.2⟩
    let q' : C2BoundaryArcChart S A c :=
      ⟨u, v, κ, γ, θ, hκ, huv, hv0, hcont, hmono, hgraph, hgeo, hcc, hnull, hbound⟩
    refine ⟨q', hut, ?_⟩
    change t < if v = 0 then 1 else v
    by_cases hv : v = 0
    · simpa only [if_pos hv] using (show t < 1 by linarith [ht.2])
    · rw [if_neg hv]
      exact htv' (htv.trans_lt (lt_of_le_of_ne hv0 hv))
  obtain ⟨fR, qR, RR, hqR, hfR, hmR, htraceR, hleft, hright⟩ :=
    c2_boundary_compact_development_forward_on hcover hm0 le_rfl q R hmq
  have hsub : Icc a m ⊆ Icc q.u q.v := fun s hs => ⟨hs.1, hs.2.trans hmv.le⟩
  obtain ⟨f, hf, hm, heqL, heqR, hga, hgb⟩ := c2_boundary_scalar_paste
    ham.le hm0 le_rfl (R.continuous.mono hsub) hfR
    (R.strictMono.mono hsub) hmR hleft.symm
  have hfa : f a = 0 := (heqL ⟨le_rfl, ham.le⟩).trans hRa
  have hf0 : 0 < f 0 := by
    have hlt := hm ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
    simpa only [hfa] using hlt
  have hcc0 := hcc.2 0 ⟨le_rfl, zero_le_one⟩
  have hvne : v₀ ≠ 0 := hcc0.2.2.1
  have hvfuture : S.IsFutureVecC2 (c a) v₀ := by
    rw [← hγ0]
    exact hcc0.2.2.2.2
  have hvnull : (S.met (c a)).g (chartAt E (c a) (c a)) v₀ v₀ = 0 := by
    have h := hnull 0 ⟨le_rfl, zero_le_one⟩
    change (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) v₀ v₀ = 0 at h
    simpa only [hγ0] using h
  refine ⟨v₀, f, hvne, hvfuture, hvnull, hf, hm, hfa, hf0, ?_⟩
  intro s hs
  by_cases hsm : s ≤ m
  · rw [heqL ⟨hs.1, hsm⟩]
    exact R.trace (hsub ⟨hs.1, hsm⟩)
  · rw [heqR ⟨(not_le.mp hsm).le, hs.2⟩]
    exact htraceR s ⟨(not_le.mp hsm).le, hs.2⟩

/-- Every actual horismos point outside its source lies on an actual maximal future null
geodesic from a point of that SAME source. This is geodesic coverage, not yet normal coverage
or bounded compact development. -/
theorem exists_c2_future_null_maxGeo_to_efut {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (p : X), p ∈ A ∧ ∃ (v₀ : E) (T : ℝ),
      v₀ ≠ 0 ∧ S.IsFutureVecC2 p v₀ ∧
      (S.met p).g (chartAt E p p) v₀ v₀ = 0 ∧
      0 < T ∧ T ∈ S.maxDom p v₀ 0 ∧ y = S.maxGeo p v₀ 0 T := by
  obtain ⟨p, hpA, c, a, b, hc, hca, hcb, hach, htrace⟩ :=
    exists_c2_efut_achronal_curve hy hyA
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  let d : ℝ → X := fun t => c (t + b)
  have hd : S.IsPWFutureCausalC2 d (a - b) 0 := by
    simpa only [d, one_mul, div_one, sub_self] using
      hc.comp_affine (l := 1) (m := b) one_pos
  have hdfront : ∀ t ∈ Icc (a - b) 0, d t ∈ frontier (S.C2IFut A) := by
    intro t ht
    exact (htrace (t + b) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have hda : d (a - b) = p := by simp only [d, sub_add_cancel, hca]
  have hd0 : d 0 = y := by simp only [d, zero_add, hcb]
  obtain ⟨v₀, f, hvne, hvfuture, hvnull, hf, hm, hfa, hf0, hdev⟩ :=
    exists_c2_finite_boundary_development hd hdfront
  have hdev0 := hdev 0 ⟨by linarith, le_rfl⟩
  refine ⟨p, hpA, v₀, f 0, hvne, ?_, ?_, hf0, ?_, ?_⟩
  · simpa only [hda] using hvfuture
  · simpa only [hda] using hvnull
  · simpa only [hda] using hdev0.1
  · simpa only [hda, hd0] using hdev0.2

end LorentzSpacetimeC2
end SingularityLab.Geometry
