import SingularityLab.Geometry.C2StrongFailureSphere
import SingularityLab.Geometry.C2FiniteHorismosGenerator

/-!
Actual jbar_initial, using the constructed finite affine
development instead of a supplied null-line or alignment field. Finite PW pasting retains
the exact physical midpoint. The original closed trace need not have distinct physical
endpoints: a chronological spacetime may still have a closed null curve.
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

/-- Two genuine nonreflexive actual causal links give ONE original PW curve retaining the
exact physical junction at an interior parameter. -/
theorem c2_caus_caus_exists_midpoint {x p y : X}
    (hxp : S.C2Caus x p) (hpy : S.C2Caus p y) (hxpne : x ≠ p) (hpyne : p ≠ y) :
    ∃ (q : ℝ → X) (a m b : ℝ), a < m ∧ m < b ∧
      S.IsPWFutureCausalC2 q a b ∧ q a = x ∧ q m = p ∧ q b = y := by
  classical
  rcases hxp with hx | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact (hxpne hx).elim
  rcases hpy with hy | ⟨d, u, v, hd, hdu, hdv, _⟩
  · exact (hpyne hy).elim
  have hab := hc.lt (fun _ _ _ h => h.1)
  have huv := hd.lt (fun _ _ _ h => h.1)
  have hd' := hd.comp_affine (l := 1) (m := u - b) one_pos
  simp only [one_mul, div_one] at hd'
  have e1 : u - (u - b) = b := by ring
  have e2 : v - (u - b) = b + (v - u) := by ring
  rw [e1, e2] at hd'
  let q : ℝ → X := fun t => if t ≤ b then c t else d (t + (u - b))
  have hmatch : c b = d (b + (u - b)) := by
    rw [show b + (u - b) = u by ring]
    exact hcb.trans hdu.symm
  have hleft : EqOn c q (Icc a b) := fun t ht => by simp [q, ht.2]
  have hright : EqOn (fun t => d (t + (u - b))) q (Icc b (b + (v - u))) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [q, hmatch]
    · simp [q, not_le.2 h]
  have hp1 : S.IsPWFutureCausalC2 q a b :=
    PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hc hleft
  have hp2 : S.IsPWFutureCausalC2 q b (b + (v - u)) :=
    PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hd' hright
  have hbB : b < b + (v - u) := by linarith
  refine ⟨q, a, b, b + (v - u), hab, hbB, PWC2.trans hp1 hp2, ?_, ?_, ?_⟩
  · simpa only [q, if_pos hab.le] using hca
  · simpa only [q, if_pos le_rfl] using hcb
  · have harg : b + (v - u) + (u - b) = v := by ring
    simpa only [q, if_neg (not_le.mpr hbB), harg] using hdv

/-- Develop an actual nonchronological causal trace and reanchor at its ACTUAL interior
physical point. Every velocity property is proved over the new actual maximal domain. -/
theorem c2_maximal_null_through_nonchron_midpoint {c : ℝ → X} {a m b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hnot : ¬ S.C2Chron (c a) (c b))
    (ham : a < m) (hmb : m < b) :
    ∃ (k : E) (ts tr : ℝ),
      S.IsMaximalSpacetimeGeodesic (S.maxGeo (c m) k 0) (S.maxDom (c m) k 0) ∧
      (∀ t ∈ S.maxDom (c m) k 0, S.C2ConeAt (S.maxGeo (c m) k 0 t)
        (vel (E := E) (S.maxGeo (c m) k 0) t)) ∧
      (∀ t ∈ S.maxDom (c m) k 0, S.gA (S.maxGeo (c m) k 0)
        (vel (S.maxGeo (c m) k 0)) (vel (S.maxGeo (c m) k 0)) t = 0) ∧
      ts ∈ S.maxDom (c m) k 0 ∧ tr ∈ S.maxDom (c m) k 0 ∧ ts < 0 ∧ 0 < tr ∧
      S.maxGeo (c m) k 0 0 = c m ∧
      S.maxGeo (c m) k 0 ts = c a ∧ S.maxGeo (c m) k 0 tr = c b := by
  have hab : a < b := ham.trans hmb
  have hE : c b ∈ S.C2EFut {c a} := by
    refine ⟨⟨c a, mem_singleton _, Or.inr ⟨c, a, b, hc, rfl, rfl,
      fun _ _ => mem_univ _⟩⟩, ?_⟩
    rintro ⟨x, hx, hxb⟩
    have hx' : x = c a := mem_singleton_iff.mp hx
    exact hnot (hx' ▸ hxb)
  have htraceE := hc.image_subset_efut (mem_singleton (c a)) hE
  let d : ℝ → X := fun t => c (t + b)
  have hd : S.IsPWFutureCausalC2 d (a - b) 0 := by
    simpa only [d, one_mul, div_one, sub_self] using hc.comp_affine (l := 1) (m := b) one_pos
  have hdfront : ∀ t ∈ Icc (a - b) 0, d t ∈ frontier (S.C2IFut {c a}) := by
    intro t ht
    apply c2EFut_subset_frontier_c2IFut (S := S) {c a}
    exact htraceE ⟨t + b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  obtain ⟨v, f, hvne, hvfuture, hvnull, hf, hfm, hfa, hf0, hdev⟩ :=
    exists_c2_finite_boundary_development hd hdfront
  have haI : a - b ∈ Icc (a - b) 0 := ⟨le_rfl, by linarith⟩
  have hmI : m - b ∈ Icc (a - b) 0 := ⟨by linarith, by linarith⟩
  have hbI : (0 : ℝ) ∈ Icc (a - b) 0 := ⟨by linarith, le_rfl⟩
  have hda : d (a - b) = c a := by simp only [d, sub_add_cancel]
  have hdm : d (m - b) = c m := by simp only [d, sub_add_cancel]
  have hd0 : d 0 = c b := by simp only [d, zero_add]
  let H := S.maxGeo (d (a - b)) v 0
  let I := S.maxDom (d (a - b)) v 0
  obtain ⟨hH0, hHp, hHv, hHm, _⟩ := S.maxGeo_spec (d (a - b)) v 0
  change (0 : ℝ) ∈ I at hH0
  change S.IsMaximalSpacetimeGeodesic H I at hHm
  change H 0 = d (a - b) at hHp
  change vel (E := E) H 0 = v at hHv
  have hnormH0 : S.gA H (vel H) (vel H) 0 = 0 := by
    change (S.met (H 0)).g (chartAt E (H 0) (H 0)) (vel H 0) (vel H 0) = 0
    rw [hHp, hHv]
    exact hvnull
  have hprop := hHm.1.future_causal_of_initial hH0
    (by rw [hHv]; exact hvne) hnormH0.le (by rw [hHp, hHv]; exact hvfuture)
  have hfmd : f (m - b) ∈ I := (hdev (m - b) hmI).1
  have hmid : H (f (m - b)) = c m := (hdev (m - b) hmI).2.symm.trans hdm
  let k := vel (E := E) H (f (m - b))
  have hkne : k ≠ 0 := (hprop _ hfmd).1
  have hkfuture : S.IsFutureVecC2 (c m) k := by
    rw [← hmid]
    exact (hprop _ hfmd).2.2
  have hknull : (S.met (c m)).g (chartAt E (c m) (c m)) k k = 0 := by
    rw [← hmid]
    change S.gA H (vel H) (vel H) (f (m - b)) = 0
    rw [hHm.1.gA_vel_const S hfmd hH0]
    exact hnormH0
  have hinto := c2_geodesic_into_maxGeo hHm.1 hfmd
  rw [hmid] at hinto
  let ts := f (a - b) - f (m - b)
  let tr := f 0 - f (m - b)
  have hts := hinto (f (a - b)) (hdev (a - b) haI).1
  have htr := hinto (f 0) (hdev 0 hbI).1
  have hts0 : ts < 0 := sub_neg.mpr (hfm haI hmI (by linarith))
  have htr0 : 0 < tr := sub_pos.mpr (hfm hmI hbI (by linarith))
  obtain ⟨hG0, hGp, hGv, hGm, _⟩ := S.maxGeo_spec (c m) k 0
  have hnormG0 : S.gA (S.maxGeo (c m) k 0) (vel (S.maxGeo (c m) k 0))
      (vel (S.maxGeo (c m) k 0)) 0 = 0 := by
    change (S.met (S.maxGeo (c m) k 0 0)).g
      (chartAt E (S.maxGeo (c m) k 0 0) (S.maxGeo (c m) k 0 0))
      (vel (S.maxGeo (c m) k 0) 0) (vel (S.maxGeo (c m) k 0) 0) = 0
    rw [hGp, hGv]
    exact hknull
  have hGprop := hGm.1.future_causal_of_initial hG0
    (by rw [hGv]; exact hkne) hnormG0.le (by rw [hGp, hGv]; exact hkfuture)
  refine ⟨k, ts, tr, hGm, hGprop, ?_, hts.1, htr.1, hts0, htr0, hGp, ?_, ?_⟩
  · intro t ht
    rw [hGm.1.gA_vel_const S ht hG0]
    exact hnormG0
  · exact hts.2.symm.trans ((hdev (a - b) haI).2.symm.trans hda)
  · exact htr.2.symm.trans ((hdev 0 hbI).2.symm.trans hd0)

/-- Actual C² analogue of smooth ChronStrong.jbar_initial. The null maximal geodesic and
its two marked times are constructed; no null-line/limit-curve provider is assumed. -/
theorem c2_jbar_initial (hchr : S.C2IsChronological) {p : X}
    (hfail : ¬ S.C2StronglyCausalAt p) :
    ∃ (G : ℝ → X) (D : Set ℝ) (ts tr : ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      (∀ t ∈ D, S.gA G (vel G) (vel G) t = 0) ∧
      ts ∈ D ∧ tr ∈ D ∧ ts < 0 ∧ 0 < tr ∧ G 0 = p ∧ (G tr, G ts) ∈ S.C2JBar := by
  obtain ⟨e, he, ρ, κ, ro, ri, Φ, hcmp, r, hr0, hrri, x, y, hxS, hyS,
    hpx, hyp, hJ, hxne, hyne⟩ := c2_strongFailure_sphere_return hfail
  have hxp : S.C2Caus y p := by
    rcases hyp with h | ⟨c, a, b, hc, hca, hcb, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun _ _ => mem_univ _⟩
  have hpy : S.C2Caus p x := by
    rcases hpx with h | ⟨c, a, b, hc, hca, hcb, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, a, b, hc, hca, hcb, fun _ _ => mem_univ _⟩
  obtain ⟨c, a, m, b, ham, hmb, hc, hca, hcm, hcb⟩ :=
    c2_caus_caus_exists_midpoint hxp hpy hyne hxne.symm
  have hnot : ¬ S.C2Chron (c a) (c b) := by
    rw [hca, hcb]
    exact fun h => not_c2Chronological_of_jbar h hJ hchr
  obtain ⟨k, ts, tr, hmax, hC, hnull, hts, htr, hts0, htr0, hp0, hpa, hpb⟩ :=
    c2_maximal_null_through_nonchron_midpoint hc hnot ham hmb
  refine ⟨S.maxGeo (c m) k 0, S.maxDom (c m) k 0, ts, tr, hmax, hC, hnull,
    hts, htr, hts0, htr0, hp0.trans hcm, ?_⟩
  rw [hpa, hpb, hca, hcb]
  exact hJ

end LorentzSpacetimeC2
end SingularityLab.Geometry
