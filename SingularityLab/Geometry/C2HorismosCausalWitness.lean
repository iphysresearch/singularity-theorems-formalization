import SingularityLab.Geometry.C2BoundaryLocalNull

/-!
Actual horismos causal witnesses are achronal and stay on the
same horismos/frontier; existing actual local-null arc machinery then applies. No global
geodesic image, normality, compactness or completeness is inferred here.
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

theorem IsPWFutureCausalC2.caus_between {c : ℝ → X} {a b s t : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : S.C2Caus (c s) (c t) := by
  rcases hst.lt_or_eq with hst | rfl
  · exact Or.inr ⟨c, s, t, hc.restrict hs.1 hst ht.2, rfl, rfl, fun _ _ => mem_univ _⟩
  · exact C2Caus.refl _

/-- Nonchronological endpoints of ONE actual finite causal curve force its WHOLE image
to be achronal. No global chronology assumption or ordering of the two chosen image points
is needed: push-up with a prefix and suffix would make the original endpoints chronological. -/
theorem IsPWFutureCausalC2.achronal_image_of_not_chron {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (hnot : ¬ S.C2Chron (c a) (c b)) :
    S.C2IsAchronal (c '' Icc a b) := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
  exact hnot (((hc.caus_between ha hs hs.1).trans_chron hst).trans_caus
    (hc.caus_between ht hb ht.2))

theorem c2EFut_subset_frontier_c2IFut (A : Set X) :
    S.C2EFut A ⊆ frontier (S.C2IFut A) := by
  intro y hy
  rw [(S.isOpen_c2IFut A).frontier_eq]
  exact ⟨S.c2JFut_subset_closure_c2IFut A hy.1, hy.2⟩

/-- Every point of an actual causal witness from A to its future horismos remains on that
same future horismos. The mixed causal/chronological push-up uses the ORIGINAL curve class. -/
theorem IsPWFutureCausalC2.image_subset_efut {A : Set X} {c : ℝ → X} {a b : ℝ}
    (hc : S.IsPWFutureCausalC2 c a b) (haA : c a ∈ A) (hbE : c b ∈ S.C2EFut A) :
    c '' Icc a b ⊆ S.C2EFut A := by
  have hab : a < b := hc.lt (fun _ _ _ h => h.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨⟨c a, haA, hc.caus_between ha ht ht.1⟩, ?_⟩
  rintro ⟨x, hx, hxt⟩
  exact hbE.2 ⟨x, hx, hxt.trans_caus (hc.caus_between ht hb ht.2)⟩

/-- Every horismos point outside the source has an ACTUAL finite causal witness whose
entire original image is achronal and in the same horismos/frontier. Reflexive source
points are handled separately; no fictitious nonzero constant causal curve is supplied. -/
theorem exists_c2_efut_achronal_curve {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (x : X), x ∈ A ∧ ∃ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
      S.C2IsAchronal (c '' Icc a b) ∧
      (∀ t ∈ Icc a b, c t ∈ S.C2EFut A ∧ c t ∈ frontier (S.C2IFut A)) := by
  obtain ⟨x, hx, hxy⟩ := hy.1
  rcases hxy with heq | ⟨c, a, b, hc, hca, hcb, _⟩
  · exact (hyA (heq ▸ hx)).elim
  · have hcaA : c a ∈ A := by rw [hca]; exact hx
    have hcbE : c b ∈ S.C2EFut A := by rw [hcb]; exact hy
    have hnot : ¬ S.C2Chron (c a) (c b) := by
      intro h
      exact hy.2 ⟨x, hx, by simpa only [hca, hcb] using h⟩
    have himage := hc.image_subset_efut hcaA hcbE
    refine ⟨x, hx, c, a, b, hc, hca, hcb, hc.achronal_image_of_not_chron hnot, ?_⟩
    intro t ht
    have hE : c t ∈ S.C2EFut A := himage ⟨t, ht, rfl⟩
    exact ⟨hE, c2EFut_subset_frontier_c2IFut (S := S) A hE⟩

/-- Existing local-null machinery is now fed by the actual EFut witness. This covers every
NONINITIAL curve point, including y. Global affine development through the source and
initial surface normality remain separate tasks. -/
theorem exists_c2_efut_curve_local_null_arcs {A : Set X} {y : X}
    (hy : y ∈ S.C2EFut A) (hyA : y ∉ A) :
    ∃ (x : X), x ∈ A ∧ ∃ (c : ℝ → X) (a b : ℝ),
      S.IsPWFutureCausalC2 c a b ∧ c a = x ∧ c b = y ∧
      S.C2IsAchronal (c '' Icc a b) ∧
      ∀ t ∈ Ioc a b, ∃ u v : ℝ, a ≤ u ∧ u < t ∧ t ≤ v ∧ v ≤ b ∧ (t < b → t < v) ∧
        S.C2BoundaryNullArc A c u v := by
  obtain ⟨x, hx, c, a, b, hc, hca, hcb, hach, htrace⟩ := exists_c2_efut_achronal_curve hy hyA
  exact ⟨x, hx, c, a, b, hc, hca, hcb, hach, fun t ht =>
    c2_boundary_local_null_arc hc (fun s hs => (htrace s hs).2) ht⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
