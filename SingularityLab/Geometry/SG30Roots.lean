import SingularityLab.Geometry.SG30PW
import SingularityLab.Geometry.C2ConjMain
import SingularityLab.Geometry.C2NullMain

/-!
# SG-30 §5: the two constructive roots (no maximality hypothesis)

**Unit timelike.**  The frozen SG-24 root `conjugateLonger` returns three actual `C1Along` fields
`V₀, V₁, V₂`, strictly equal junction values of the actual radial family for every `s`, and one
`ε` below which the three actual radial slices are `C¹` future timelike with total length `> b − a`.
For each `Vᵢ` the frozen SG-25 common-family root (applied with the zero correction field, whose
corrected family is the radial family itself) gives actual joint continuity on an open box around
`{0} × [a,b]`; the tube lemma `familyStayIn` gives one common `δᵢ` keeping the whole slice in the
open `C`.  One actual nonzero `s` below `ε, δ₀, δ₁, δ₂` is fixed, and `pw3Props` joins the three
slices into one actual finite piecewise future timelike curve on the same `[a,b]` with the same outer
endpoints and the additive actual length.

**Null.**  The frozen SG-25 root `nullConjugateConnection` returns the corrected fields and the
corrected slices (`corrSlice`, never the uncorrected null curve as first piece); the same continuity /
compactness / joining argument applies to `corrVar`; the original actual length is `0` (actual norm
`0` on the whole segment by conservation) and the competitor's actual length is strictly positive
(nondegenerate timelike middle piece).
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG30Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- one common small parameter keeping the whole actual corrected slice in the open `C`. -/
theorem corr_stayIn (S : LorentzSpacetimeC2 E X) {C : Set X} (hC : IsOpen C) {γ : ℝ → X}
    {I : Set ℝ} {V Z : ℝ → E} {a b : ℝ} (hγ : S.IsSpacetimeGeodesic γ I) (hab : a ≤ b)
    (hI : Icc a b ⊆ I) (hV : C1Along γ V I) (hZ : C1Along γ Z I)
    (hCγ : ∀ t ∈ Icc a b, γ t ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b, S.corrVar γ V Z s t ∈ C := by
  obtain ⟨η, L, R, hη, hLa, hbR, -, -, -, hCF⟩ := corrCommonFamily S γ I V Z a b hγ hab hI hV hZ
  obtain ⟨δ, hδ, -, hstay⟩ := familyStayIn C (fun s t => S.corrVar γ V Z s t) η L R a b hC hη hLa
    hab hbR hCF.2.2.1 (fun t ht => by
      rw [hCF.2.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hCγ t ht)
  exact ⟨δ, hδ, hstay⟩

/-- the corrected family with the zero correction field is the radial family. -/
theorem corrVar_zero_field (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) :
    S.corrVar γ V (fun _ => (0 : E)) s t = S.radialVar γ V s t := by
  simp [corrVar]

/-- §5 **unit timelike constructive root**. -/
theorem unitTLConjugateLongerIn (S : LorentzSpacetimeC2 E X) : UnitTLConjugateLongerIn S := by
  intro C hC γ I a b t₀ t₁ hγ hI hat₀ ht₁b hconj hunit hfut hCγ
  have ht01 : t₀ < t₁ := hconj.2.2.2.1
  have hab : a ≤ b := by linarith
  obtain ⟨V₀, V₁, V₂, hV₀, hV₁, hV₂, -, -, -, -, -, -, -, -, hjunc, -, ε, hε, hlong⟩ :=
    conjugateLonger S γ I a b t₀ t₁ hγ hI hat₀ ht₁b hconj hunit hfut
  have hstay : ∀ V : ℝ → E, C1Along γ V I →
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a b, S.radialVar γ V s t ∈ C := by
    intro V hV
    obtain ⟨δ, hδ, h⟩ := corr_stayIn S hC hγ hab hI hV c1Along_zero_field hCγ
    exact ⟨δ, hδ, fun s hs t ht => by rw [← corrVar_zero_field]; exact h s hs t ht⟩
  obtain ⟨δ₀, hδ₀, hs₀⟩ := hstay V₀ hV₀
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hstay V₁ hV₁
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hstay V₂ hV₂
  set δ : ℝ := min ε (min δ₀ (min δ₁ δ₂)) with hδdef
  have hδ : 0 < δ := lt_min hε (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  set s : ℝ := δ / 2 with hsdef
  have hs0 : s ≠ 0 := by rw [hsdef]; positivity
  have habs : |s| = s := abs_of_pos (by rw [hsdef]; positivity)
  have hsδ : |s| < δ := by rw [habs, hsdef]; linarith
  have hsε : |s| < ε := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hsδ₀ : |s| < δ₀ := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_left _ _))
  have hsδ₁ : |s| < δ₁ :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsδ₂ : |s| < δ₂ :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hTL₀, hTL₁, hTL₂, hlen⟩ := hlong s hs0 hsε
  obtain ⟨hja, hj0, hj1, hjb⟩ := hjunc s
  obtain ⟨hPW, hPWc, hda, hdb, heq0, heq1, heq2, hPT, -, -, -⟩ :=
    pw3Props S (S.radialSlice γ V₀ s) (S.radialSlice γ V₁ s) (S.radialSlice γ V₂ s)
      a t₀ t₁ b hat₀ ht01 ht₁b hTL₀ hTL₁ hTL₂ hj0 hj1
  refine ⟨pw3 (S.radialSlice γ V₀ s) (S.radialSlice γ V₁ s) (S.radialSlice γ V₂ s) t₀ t₁,
    hPW, hPWc, hda.trans hja, hdb.trans hjb, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h0 : t ≤ t₀
    · rw [heq0 ⟨ht.1, h0⟩]; exact hs₀ s hsδ₀ t ht
    · by_cases h1 : t ≤ t₁
      · rw [heq1 ⟨(not_le.1 h0).le, h1⟩]; exact hs₁ s hsδ₁ t ht
      · rw [heq2 ⟨(not_le.1 h1).le, ht.2⟩]; exact hs₂ s hsδ₂ t ht
  · exact properTimeC2_geodesic S hab hunit
  · rw [properTimeC2_geodesic S hab hunit, hPT]
    exact hlen

/-- §5 **null constructive root**. -/
theorem nullConjugateLongerIn (S : LorentzSpacetimeC2 E X) : NullConjugateLongerIn S := by
  intro C hC γ I a b t₀ t₁ hγ hI hat₀ ht₁b hconj hvel0 hnull hfut hCγ
  have ht01 : t₀ < t₁ := hconj.2.2.2.1
  have ht₀I : t₀ ∈ I := hconj.2.1
  have hab : a ≤ b := by linarith
  obtain ⟨V₀, V₁, V₂, Lp, hV₀z, hV₁, hV₂, -, -, -, -, -, -, -, -, hNC⟩ :=
    nullConjugateConnection S γ I a b t₀ t₁ hγ hI hat₀ ht₁b hconj hvel0 hnull hfut
  obtain ⟨-, -, hZ0, hZ1, hZ2, -, -, -, -, -, -, hjunc, δc, hδc, hTL⟩ := hNC
  have hV₀ : C1Along γ V₀ I := by
    have : V₀ = fun _ => (0 : E) := funext hV₀z
    rw [this]; exact c1Along_zero_field
  obtain ⟨δ₀, hδ₀, hs₀⟩ := corr_stayIn S hC hγ hab hI hV₀ hZ0 hCγ
  obtain ⟨δ₁, hδ₁, hs₁⟩ := corr_stayIn S hC hγ hab hI hV₁ hZ1 hCγ
  obtain ⟨δ₂, hδ₂, hs₂⟩ := corr_stayIn S hC hγ hab hI hV₂ hZ2 hCγ
  set δ : ℝ := min δc (min δ₀ (min δ₁ δ₂)) with hδdef
  have hδ : 0 < δ := lt_min hδc (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  set s : ℝ := δ / 2 with hsdef
  have hs0 : s ≠ 0 := by rw [hsdef]; positivity
  have habs : |s| = s := abs_of_pos (by rw [hsdef]; positivity)
  have hsδ : |s| < δ := by rw [habs, hsdef]; linarith
  have hsc : |s| < δc := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hsδ₀ : |s| < δ₀ := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_left _ _))
  have hsδ₁ : |s| < δ₁ :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsδ₂ : |s| < δ₂ :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨-, -, -, hTL₀, hTL₁, hTL₂⟩ := hTL s hs0 hsc
  obtain ⟨hja, hj0, hj1, hjb⟩ := hjunc s
  obtain ⟨hPW, hPWc, hda, hdb, heq0, heq1, heq2, hPT, hpos1, hnn0, hnn2⟩ :=
    pw3Props S _ _ _ a t₀ t₁ b hat₀ ht01 ht₁b hTL₀ hTL₁ hTL₂ hj0 hj1
  refine ⟨_, hPW, hPWc, hda.trans hja, hdb.trans hjb, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h0 : t ≤ t₀
    · rw [heq0 ⟨ht.1, h0⟩]; exact hs₀ s hsδ₀ t ht
    · by_cases h1 : t ≤ t₁
      · rw [heq1 ⟨(not_le.1 h0).le, h1⟩]; exact hs₁ s hsδ₁ t ht
      · rw [heq2 ⟨(not_le.1 h1).le, ht.2⟩]; exact hs₂ s hsδ₂ t ht
  · -- the original actual length is `0`: actual norm `0` on the whole segment (conservation)
    unfold properTimeC2
    have hz : ∀ t ∈ uIcc a b, Real.sqrt (-(S.gA γ (vel γ) (vel γ) t)) = 0 := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      rw [hγ.gA_vel_const S (hI ht) ht₀I, hnull]
      simp
    rw [intervalIntegral.integral_congr hz]
    simp
  · rw [hPT]
    linarith

end LorentzSpacetimeC2

end SingularityLab.Geometry
