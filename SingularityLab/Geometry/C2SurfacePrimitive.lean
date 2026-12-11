import SingularityLab.Geometry.SG40Q2

/-!
Extraction of the ACTUAL global coefficient primitive from
SG39; no affine chart splice and no whole-ray one/two-chart source premise are used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG36Spec SG38Spec SG39Spec SG40Spec

/-- A single negative total coefficient gives the EXPLICIT global primitive, zero at both
ends. Local branch profiles use this one function only for values/integral differences. -/
theorem c2_negative_global_coefficient_primitive {Q : ℝ → ℝ} {total b : ℝ}
    (hb : 0 < b) (hQ : IntervalIntegrable Q volume 0 b)
    (hQt : (∫ t in (0 : ℝ)..b, Q t) = total) (htotal : total < 0) :
    ∃ ν : ℝ → ℝ,
      (∀ t : ℝ, ν t = 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - total / b)) ∧
      total / b < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
      ∀ a ∈ Icc 0 b, ∀ t ∈ Icc a b,
        ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - total / b) := by
  let avg : ℝ := total / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  have hQi : IntervalIntegrable (fun x => Q x - avg) volume 0 b :=
    hQ.sub intervalIntegrable_const
  have hQi' : ∀ a ∈ Icc 0 b, IntervalIntegrable (fun x => Q x - avg) volume 0 a :=
    fun a ha => hQi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le hb.le]
      exact ha))
  have hν0 : ν 0 = 0 := by simp [ν]
  have hνb : ν b = 0 := by
    dsimp only [ν]
    rw [intervalIntegral.integral_sub hQ intervalIntegrable_const, hQt,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [avg]
    field_simp [hb.ne']
    ring
  have hνc : ContinuousOn ν (Icc 0 b) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hQi left_mem_uIcc
    rw [uIcc_of_le hb.le] at hc
    exact continuousOn_const.mul hc
  refine ⟨ν, fun _ => rfl, div_neg_of_neg_of_pos htotal hb, hν0, hνb, hνc, ?_⟩
  intro a ha t ht
  dsimp only [ν]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hQi' a ha)
    (hQi.mono_set (by
      rw [uIcc_of_le hb.le, uIcc_of_le ht.1]
      exact Icc_subset_Icc ha.1 ht.2))]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual SG39 surface-family total and the three genuine branch coefficients, with
the EXPLICIT global primitive. The only source assumption is the genuinely small head
cell; radial cells can subsequently use ANY finite atlas subdivision. -/
theorem c2_surface_negative_coefficient_primitive (S : LorentzSpacetimeC2 E X)
    {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ℓ u₀) V₁ (normalDom S σ ℓ u₀))
    (hV₂ : C1Along (normalGeo S σ ℓ u₀) V₂ (normalDom S σ ℓ u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ℓ u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc0 : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b < 0) :
    let Q : ℝ → ℝ := famSecond S (surfFam S σ ℓ u₀ w V₁ V₂ τ t₁)
    let total : ℝ := 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b
    IntervalIntegrable Q volume 0 b ∧
      (∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ℓ u₀ w V₁ τ s t) t) ∧
      (∀ t ∈ Ioo τ t₁, Q t = famSecond S (radialFam S (normalGeo S σ ℓ u₀) V₁) t) ∧
      (∀ t ∈ Ioo t₁ b, Q t = famSecond S (radialFam S (normalGeo S σ ℓ u₀) V₂) t) ∧
      ∃ ν : ℝ → ℝ,
        (∀ t : ℝ, ν t = 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - total / b)) ∧
        total / b < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
        ∀ a ∈ Icc 0 b, ∀ t ∈ Icc a b,
          ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - total / b) := by
  dsimp only
  let F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁
  let Q : ℝ → ℝ := famSecond S F
  let total : ℝ := 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b
  obtain ⟨-, -, -, -, -, -, -, -, hQint, -, hQtot, -⟩ :=
    surfaceDensityIndex S d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt hbt hbD
      hV0 hV12 hV2b hsrc0
  have hhead : ∀ t ∈ Ioo 0 τ,
      Q t = famSecond S (fun s r => headVar S σ ℓ u₀ w V₁ τ s r) t := by
    intro t ht
    unfold Q famSecond
    have hd : ∀ s, famDensity S F s t =
        famDensity S (fun s r => headVar S σ ℓ u₀ w V₁ τ s r) s t :=
      famDensity_eq_of_local S (F := F)
        (G := fun s r => headVar S σ ℓ u₀ w V₁ τ s r) (a := t - 1) (c := τ) ⟨by linarith, ht.2⟩
        (fun s r hr => surfFam_eq_head S σ ℓ u₀ w V₁ V₂ hr.2.le s)
    rw [funext hd]
  have hrad₁ : ∀ t ∈ Ioo τ t₁,
      Q t = famSecond S (radialFam S (normalGeo S σ ℓ u₀) V₁) t := by
    intro t ht
    unfold Q famSecond
    rw [funext (famDensity_eq_of_local S (F := F)
      (G := radialFam S (normalGeo S σ ℓ u₀) V₁) ht
      (fun s r hr => surfFam_eq_rad₁ S σ ℓ u₀ w V₁ V₂ hr.1 hr.2.le s))]
  have hrad₂ : ∀ t ∈ Ioo t₁ b,
      Q t = famSecond S (radialFam S (normalGeo S σ ℓ u₀) V₂) t := by
    intro t ht
    unfold Q famSecond
    rw [funext (famDensity_eq_of_local S (F := F)
      (G := radialFam S (normalGeo S σ ℓ u₀) V₂) (a := t₁) (c := b + 1)
      ⟨ht.1, by linarith [ht.2]⟩
      (fun s r hr => surfFam_eq_rad₂ S σ ℓ u₀ w V₁ V₂ hτt hr.1 s))]
  exact ⟨hQint, hhead, hrad₁, hrad₂,
    c2_negative_global_coefficient_primitive (by linarith) hQint hQtot (by linarith)⟩

end SingularityLab.Geometry
