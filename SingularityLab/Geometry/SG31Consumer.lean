import SingularityLab.Geometry.SG31Budget
import SingularityLab.Geometry.SG31Focus
import SingularityLab.Geometry.SG30Main
import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-31 §5 (M3, M4): the actual consumer and the SG-30 combination

`C2ActualFocusingConsumer`: on the **maximal** affine domain `D` of an actual null geodesic `G`,
actual reconverging data at `t₁ > 0` (point-source screen tensor non-degenerate with
`θ(t₁) = θ₁ < 0`) and `Ric(G',G') ≥ 0` on `D ∩ [t₁,∞)` give an actual conjugate pair `(0,b)` with
`b ≤ t₁ + d/(−θ₁)` and `[0,b] ⊆ D` (budget focusing with `α ≡ 0`, `κ = −θ₁/d`), and then — SG-30's
`MaximalCausalNoInteriorConjugate` — **no** segment `[0,c]`, `c > b`, is length-maximal in any open
set containing it; alternatively the maximal domain contains no parameter `≥ t₁ + d/(−θ₁)`, i.e.
the maximal geodesic `G` is future affinely incomplete (`D` is its full affine domain).

`CompleteFocusNoMax`: complete causal focusing (M1/M2) consumed by SG-30.  Closes
`C2ActualFocusingConsumer` and `CompleteFocusNoMax`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- **`C2ActualFocusingConsumer`** (HP (3.23)(ii) data, maximal affine domain). -/
theorem c2ActualFocusingConsumer : C2ActualFocusingConsumer S := by
  intro d hdim hd G D t₁ θ₁ hmax h0 hnull hrec hric
  obtain ⟨l, f, J, hF, hJ, hJ0, hDJ0, ht₁D, ht₁, hdet, hθ, hθneg⟩ := hrec
  have hdne : ((d : ℝ)) ≠ 0 := by exact_mod_cast hd.ne'
  have hθpos : 0 < -θ₁ := by linarith
  by_cases hfar : ∃ t ∈ D, t₁ + d / (-θ₁) ≤ t
  · left
    obtain ⟨t₂, ht₂D, ht₂le⟩ := hfar
    set κ : ℝ := -θ₁ / d with hκdef
    have hκ : 0 < κ := div_pos hθpos (by exact_mod_cast hd)
    have hsub : Icc t₁ (t₁ + d / (-θ₁)) ⊆ D :=
      (Icc_subset_Icc le_rfl ht₂le).trans (hmax.1.2.1.Icc_subset ht₁D ht₂D)
    obtain ⟨b, hb, hconj, J', hJ', hJ'a, hJ'b, htan⟩ :=
      S.budgetFocusingNull_of_along (κ := κ) hF hdim hd hJ h0 ht₁ hsub hJ0 hDJ0 hdet (by
          rw [hθ, hκdef, neg_div]
          field_simp)
        continuousOn_const (fun _ _ => le_rfl)
        (fun t ht => by simpa using hric t (hsub ⟨ht.1, ht.2⟩) ht.1)
        (by rw [intervalIntegral.integral_zero]; exact hκ) (by
          rw [intervalIntegral.integral_zero, sub_zero,
            show t₁ + (↑d : ℝ) / (-θ₁) - t₁ = (↑d : ℝ) / (-θ₁) by ring, hκdef]
          have h : (-θ₁ / (d : ℝ)) * ((d : ℝ) / (-θ₁)) = 1 := by
            rw [div_mul_div_comm, mul_comm (-θ₁) (↑d)]
            exact div_self (mul_ne_zero hdne (by linarith : (-θ₁) ≠ 0))
          exact h.ge)
    have hsub0 : Icc 0 b ⊆ D := hmax.1.2.1.Icc_subset h0 (hsub ⟨hb.1.le, hb.2⟩)
    have h0b : 0 < b := lt_of_lt_of_le ht₁ hb.1.le
    refine ⟨b, hsub ⟨hb.1.le, hb.2⟩, hb.1, hb.2, hsub0, hconj, ?_⟩
    intro c hcD hbc hcc C hC hCmem hLM
    exact S.maximalCausalNoInteriorConjugate C hC G D 0 c hmax.1
      (hmax.1.2.1.Icc_subset h0 hcD) hcc hLM (t₀ := 0) (t₁ := b) le_rfl h0b hbc hconj
  · right
    push Not at hfar
    exact fun t ht => hfar t ht

/-- **`CompleteFocusNoMax`**: complete causal focusing consumed by SG-30. -/
theorem completeFocusNoMax : CompleteFocusNoMax S := by
  intro d hdim γ hγ hcaus hne hav hgen
  have hconst : ∀ t, S.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) 0 := fun t =>
    hγ.gA_vel_const S (mem_univ t) (mem_univ 0)
  rcases lt_or_eq_of_le (hcaus 0) with hlt | heq
  · obtain ⟨-, a, b, hab, hconj⟩ := S.c2ActualTimelikeFocusing (d := d + 1) hdim γ hγ
      (fun t => by rw [hconst t]; exact hlt) hav hgen
    refine ⟨a, b, hab, hconj, fun a' c ha' hbc hcc C hC hCmem hLM => ?_⟩
    exact S.maximalCausalNoInteriorConjugate C hC γ univ a' c hγ (subset_univ _) hcc hLM
      (t₀ := a) (t₁ := b) ha' hab hbc hconj
  · have hnull : ∀ t, S.gA γ (vel γ) (vel γ) t = 0 := fun t => by rw [hconst t, heq]
    obtain ⟨-, a, b, hab, hconj, -⟩ :=
      S.c2ActualNullFocusing d hdim γ hγ hnull hne hav hgen
    refine ⟨a, b, hab, hconj, fun a' c ha' hbc hcc C hC hCmem hLM => ?_⟩
    exact S.maximalCausalNoInteriorConjugate C hC γ univ a' c hγ (subset_univ _) hcc hLM
      (t₀ := a) (t₁ := b) ha' hab hbc hconj

end LorentzSpacetimeC2

end SingularityLab.Geometry
