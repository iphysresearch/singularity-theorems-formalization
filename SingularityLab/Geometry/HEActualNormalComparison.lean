-- Promoted HE literal length candidate; scoped kernel acceptance is separate.
import SingularityLab.Geometry.RadialWarpHEContinuousSRay
import SingularityLab.Geometry.HEWithinC1SRay
import SingularityLab.Geometry.NormalFK44ActualPastConsumer

/-!
Production HE length layer. Notes-only same-G/D public consumer, 2026-11-26.
The first import is the intended promotion name of the adjacent draft.
The ACTUAL 2026-11-26 production type of
same_actual_maximal_normal_all_comparisons was read before writing this file;
its strengthened noEnd/AC/locLip tuple order is retained below.

No second maximal geodesic, no D=R, no arbitrary rho extension, no desired
continuous-S-ray provider, no Cauchy development restriction. Every pre-existing
GS/FG/FK31/FK44 failure predicate is retained for this SAME G/D.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
open Set Filter Topology MeasureTheory
open Minkowski (E4)
open ControlledTube Gate
attribute [local instance] gateCarrier_nonempty G2Strict.carrier_nonempty

/-- The original simultaneous comparison theorem, with the literal H&E
inf--sup length bound for ALL continuous ambient competitors, same-normal
attainment, and a nonempty family of ACTUAL legal past segments.
All density, QEI, improper limit, past, and threshold quantifiers are exactly
those of the existing production comparison theorem; this wrapper adds no
external geometric or analytic hypothesis. -/
theorem same_actual_maximal_normal_all_comparisons_he_envelope :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧ EqOn halfNormal G positiveNormalDomain ∧
      ActualFutureUnitNormal G D ∧ AmbientPWSRayMaximizing G ∧
      (¬ ∃ p : G2Strict.Carrier, Tendsto (fun t : D => G (t : ℝ)) atTop (𝓝 p)) ∧
      (∀ s  ≥  0, G2Strict.spacetime.properTime G 0 s = s ∧
        sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawACCausLen G2Strict.radius x (G s) l} = s ∧
        sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawLocLipCausLen G2Strict.radius x (G s) l} = s) ∧
      (∀ s  ≥  0, s ∈ D ∧
        HEEnvelopeLength G2Strict.radius G 0 s = ENNReal.ofReal s ∧
        (∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ), ContinuousOn c (Icc a b) →
          c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier → c b = G s →
          HEEnvelopeLength G2Strict.radius c a b  ≤  ENNReal.ofReal s) ∧
        HEContinuousEnvelopeSDistance G2Strict.radius
          (gateEmbeddedUnitSlice G2Strict.radius).carrier (G s) = ENNReal.ofReal s) ∧
      (∃ tau tau0 : ℝ, 0 < tau ∧ 0 < tau0 ∧ Icc (-tau0) tau ⊆ D) ∧
      ∃ e : Fin 3 → E4,
        (∀ i, edot (G 0 : E4) (e i) = 0) ∧
        (∀ i j, (G2Strict.spacetime.met (G 0)).g
          (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) ∧
        actualRadialMean (G 0) e = 0 ∧
        G2Strict.spacetime.ricA G 0 = -12 ∧
        (∀ s  ≥  0, G2Strict.spacetime.ricA G s < 0) ∧
        ¬ SingularityLab.LiteratureNormalScalar.GSProp2ImproperAbove
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FG51LineCriterion
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FK31LineCriterion
          (fun s => -G2Strict.spacetime.ricA G s) 0 ∧
        (¬ ∃ rho0 : ℝ, rho0  ≤  0 ∧ ∃ tau0 : ℝ, 0 < tau0 ∧
          ∀ t ∈ Icc 0 tau0, -G2Strict.spacetime.ricA G t  ≤  rho0) ∧
        ¬ FK44ActualPastTrigger G D e := by
  obtain ⟨G, D, hmax, hSub, heq, hData, hPW, hEnd, hLengths, hComparisons⟩ :=
    same_actual_maximal_normal_all_comparisons
  have hHE := positiveNormalHalf_same_extension_heContinuous_SRay
    G2Strict.radius G2Strict.radius_pos G D hSub heq
  refine ⟨G, D, hmax, hSub, heq, hData, hPW, hEnd, hLengths, ?_,
    normalDomain_has_legal_past_segment D hSub, hComparisons⟩
  intro s hs
  obtain ⟨hsD, _, hEnvelope, hUpper, hDistance⟩ := hHE.2 s hs
  exact ⟨hsD, hEnvelope, hUpper, hDistance⟩

/-- The same actual maximal normal and all literature failures, now also
with intrinsic closed-interval C1 approximants and all continuous traces. -/
theorem same_actual_maximal_normal_all_comparisons_he_withinC1 :
    ∃ (G : ℝ → G2Strict.Carrier) (D : Set ℝ),
      G2Strict.spacetime.toC2.IsMaximalSpacetimeGeodesic G D ∧
      positiveNormalDomain ⊆ D ∧ EqOn halfNormal G positiveNormalDomain ∧
      ActualFutureUnitNormal G D ∧ AmbientPWSRayMaximizing G ∧
      (¬ ∃ p : G2Strict.Carrier, Tendsto (fun t : D => G (t : ℝ)) atTop (𝓝 p)) ∧
      (∀ s  ≥  0, G2Strict.spacetime.properTime G 0 s = s ∧
        sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawACCausLen G2Strict.radius x (G s) l} = s ∧
        sSup {l : ℝ | ∃ x ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier,
          RawLocLipCausLen G2Strict.radius x (G s) l} = s) ∧
      (∀ s  ≥  0, s ∈ D ∧
        HEEnvelopeLength G2Strict.radius G 0 s = ENNReal.ofReal s ∧
        (∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ), ContinuousOn c (Icc a b) →
          c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier → c b = G s →
          HEEnvelopeLength G2Strict.radius c a b  ≤  ENNReal.ofReal s) ∧
        HEContinuousEnvelopeSDistance G2Strict.radius
          (gateEmbeddedUnitSlice G2Strict.radius).carrier (G s) = ENNReal.ofReal s) ∧
      (∀ s ≥ 0, s ∈ D ∧
        HEWithinC1EnvelopeLength G2Strict.radius G 0 s = ENNReal.ofReal s ∧
        (∀ (c : ℝ → G2Strict.Carrier) (a b : ℝ), ContinuousOn c (Icc a b) →
          c a ∈ (gateEmbeddedUnitSlice G2Strict.radius).carrier → c b = G s →
          HEWithinC1EnvelopeLength G2Strict.radius c a b ≤ ENNReal.ofReal s) ∧
        HEWithinC1ContinuousSDistance G2Strict.radius
          (gateEmbeddedUnitSlice G2Strict.radius).carrier (G s) = ENNReal.ofReal s) ∧
      (∃ tau tau0 : ℝ, 0 < tau ∧ 0 < tau0 ∧ Icc (-tau0) tau ⊆ D) ∧
      ∃ e : Fin 3 → E4,
        (∀ i, edot (G 0 : E4) (e i) = 0) ∧
        (∀ i j, (G2Strict.spacetime.met (G 0)).g
          (chartAt E4 (G 0) (G 0)) (e i) (e j) = if i = j then 1 else 0) ∧
        actualRadialMean (G 0) e = 0 ∧
        G2Strict.spacetime.ricA G 0 = -12 ∧
        (∀ s  ≥  0, G2Strict.spacetime.ricA G s < 0) ∧
        ¬ SingularityLab.LiteratureNormalScalar.GSProp2ImproperAbove
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FG51LineCriterion
          (G2Strict.spacetime.ricA G) 0 ∧
        ¬ SingularityLab.LiteratureNormalScalar.FK31LineCriterion
          (fun s => -G2Strict.spacetime.ricA G s) 0 ∧
        (¬ ∃ rho0 : ℝ, rho0  ≤  0 ∧ ∃ tau0 : ℝ, 0 < tau0 ∧
          ∀ t ∈ Icc 0 tau0, -G2Strict.spacetime.ricA G t  ≤  rho0) ∧
        ¬ FK44ActualPastTrigger G D e := by
  obtain ⟨G, D, hmax, hSub, heq, hData, hPW, hEnd, hLengths, hHE, hPast, hComparisons⟩ :=
    same_actual_maximal_normal_all_comparisons_he_envelope
  have hWithin := positiveNormalHalf_same_extension_heWithinC1_SRay
    G2Strict.radius G2Strict.radius_pos G D hmax hSub heq
  refine ⟨G, D, hmax, hSub, heq, hData, hPW, hEnd, hLengths, hHE, ?_, hPast,
    hComparisons⟩
  intro s hs
  obtain ⟨hsD, _, hEnvelope, hUpper, hDistance⟩ := hWithin.2.2 s hs
  exact ⟨hsD, hEnvelope, hUpper, hDistance⟩

end SingularityLab.Geometry.RadialWarp.G2Strict.LiteratureNormal
