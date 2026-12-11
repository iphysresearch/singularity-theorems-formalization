import SingularityLab.Geometry.BounceWindowSpacetime
import SingularityLab.Geometry.LorentzFrameAlg

/-!
# Actual general-energy conservation and causal genericity

The proofs retain arbitrary actual nonempty open affine domains:
neither completeness nor a preassigned ODE or curvature certificate occurs as an input.
The draft uses the actual checked metric, connection, Ricci tensor and frozen genericity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap

namespace LorentzMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Pure trace obstruction: nonzero actual Ricci on a unit timelike direction is generic. -/
theorem generic_of_unit_ricci_ne_zero (M : LorentzMetric E) {x T : E} {d : ℕ}
    (hx : x ∈ M.U) (hT : M.g x T T = -1)
    (hdim : Module.finrank ℝ E = d + 1) (hRic : M.ricci x T T ≠ 0) :
    M.IsGenericVec x T := by
  classical
  have hT0 : T ≠ 0 := by
    intro h
    simp [h] at hT
  obtain ⟨e, hTe, hee⟩ :=
    FormAlg.exists_orthonormal_perp_timelike (M.lorentz x hx) hT hdim
  by_contra hgen
  have hzero : ∀ i, M.tidalForm x T (e i) (e i) = 0 := by
    intro i
    by_contra hi
    exact hgen ((M.isGenericVec_iff hx hT0).2 ⟨e i, e i, hTe i, hTe i, hi⟩)
  apply hRic
  rw [M.ricci_timelike hx hT hTe hee hdim]
  apply Finset.sum_eq_zero
  intro i _
  rw [M.symm hx]
  simpa only [tidalForm, Rm] using hzero i

/-- The same trace obstruction for an actual nonzero null direction and its constructed screen. -/
theorem generic_of_null_ricci_ne_zero (M : LorentzMetric E) {x T : E} {d : ℕ}
    (hx : x ∈ M.U) (hT : M.g x T T = 0) (hT0 : T ≠ 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) (hRic : M.ricci x T T ≠ 0) :
    M.IsGenericVec x T := by
  classical
  obtain ⟨l, e, hl, hTl, hTe, hle, hee⟩ :=
    FormAlg.exists_null_frame (M.lorentz x hx) hT hT0 hdim
  by_contra hgen
  have hzero : ∀ i, M.tidalForm x T (e i) (e i) = 0 := by
    intro i
    by_contra hi
    exact hgen ((M.isGenericVec_iff hx hT0).2 ⟨e i, e i, hTe i, hTe i, hi⟩)
  apply hRic
  rw [M.ricci_null hx hT hl hTl hTe hle hee hdim]
  apply Finset.sum_eq_zero
  intro i _
  rw [M.symm hx]
  simpa only [tidalForm, Rm] using hzero i

theorem ricci_smul_both (M : LorentzMetric E) (x T : E) (a : ℝ) :
    M.ricci x (a • T) (a • T) = (a * a) * M.ricci x T T := by
  have hop : M.riemOp x (a • T) (a • T) = (a * a) • M.riemOp x T T := by
    ext u
    exact M.riem_smul_smul x u T T a
  simp only [ricci, hop, map_smul, smul_eq_mul]

/-- The pointwise implication needed by the frozen maximal-causal-curve genericity target. -/
theorem generic_of_causal_ricci_ne_zero (M : LorentzMetric E) {x T : E}
    (hx : x ∈ M.U) (hT : M.g x T T ≤ 0) (hT0 : T ≠ 0)
    (hdim : Module.finrank ℝ E = 4) (hRic : M.ricci x T T ≠ 0) :
    M.IsGenericVec x T := by
  rcases lt_or_eq_of_le hT with hneg | hnull
  · let μ := Real.sqrt (-M.g x T T)
    have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
    have hμ2 : μ ^ 2 = -M.g x T T := Real.sq_sqrt (by linarith)
    have ha : μ⁻¹ ≠ 0 := inv_ne_zero hμ.ne'
    have hunit : M.g x (μ⁻¹ • T) (μ⁻¹ • T) = -1 := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      field_simp [hμ.ne']
      nlinarith
    have hRic' : M.ricci x (μ⁻¹ • T) (μ⁻¹ • T) ≠ 0 := by
      rw [ricci_smul_both]
      exact mul_ne_zero (mul_ne_zero ha ha) hRic
    have hgen := M.generic_of_unit_ricci_ne_zero hx hunit
      (d := 3) (by omega) hRic'
    exact (M.isGenericVec_smul ha).1 hgen
  · exact M.generic_of_null_ricci_ne_zero hx hnull hT0
      (d := 2) (by omega) hRic

end LorentzMetric

namespace BounceWindow

open Minkowski (E4)
open Flrw (sdot)

/-- The general affine first integral; `c` is actual constant metric energy, not its negation. -/
noncomputable def energyMomentumSquared (c : ℝ) (γ : ℝ → E4) (s : ℝ) : ℝ :=
  (1 + (γ s 0) ^ 2) * ((deriv γ s 0) ^ 2 + c)

/-- Actual energy constancy is already metric compatibility, with no completeness assumption. -/
theorem energy_eq_at {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I) {a s : ℝ} (ha : a ∈ I) (hs : s ∈ I) :
    g (γ s) (deriv γ s) (deriv γ s) = g (γ a) (deriv γ a) (deriv γ a) :=
  hγ.g_velocity_const hs ha

theorem energy_spatial_identity {z v : E4} {c : ℝ} (hc : g z v v = c) :
    spatialCoefficient z * sdot v v = (v 0) ^ 2 + c := by
  rw [g_apply] at hc
  nlinarith

/-- Generalization of the checked unit first integral to arbitrary actual affine energy. -/
theorem hasDerivAt_energyMomentumSquared_zero {γ : ℝ → E4} {I : Set ℝ} {c : ℝ}
    (hγ : metric.IsGeodesic γ I)
    (henergy : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = c)
    {s : ℝ} (hs : s ∈ I) : HasDerivAt (energyMomentumSquared c γ) 0 s := by
  have hc := hasDerivAt_time_coordinate hγ hs
  have hv := hasDerivAt_time_velocity hγ hs
  have hu := energy_spatial_identity (henergy s hs)
  have hbalance :
      (1 + (γ s 0) ^ 2) *
          (4 * γ s 0 / (1 + spatialSquare (γ s)) ^ 2 *
            sdot (deriv γ s) (deriv γ s)) =
        γ s 0 * ((deriv γ s 0) ^ 2 + c) := by
    calc
      _ = γ s 0 * (spatialCoefficient (γ s) *
          sdot (deriv γ s) (deriv γ s)) := by
        dsimp [spatialCoefficient]
        ring
      _ = _ := by rw [hu]
  have hd : HasDerivAt (energyMomentumSquared c γ)
      ((2 * γ s 0 * deriv γ s 0) * ((deriv γ s 0) ^ 2 + c) +
        (1 + (γ s 0) ^ 2) *
          (2 * deriv γ s 0 *
            (-(4 * γ s 0 / (1 + spatialSquare (γ s)) ^ 2 *
              sdot (deriv γ s) (deriv γ s))))) s := by
    convert ((hc.pow 2).const_add 1).mul ((hv.pow 2).add_const c) using 1 <;>
      first | rfl | norm_num
  refine hd.congr_deriv ?_
  linear_combination -(2 * deriv γ s 0) * hbalance

theorem energyMomentumSquared_const {γ : ℝ → E4} {I : Set ℝ} {c : ℝ}
    (hγ : metric.IsGeodesic γ I)
    (henergy : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = c)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    energyMomentumSquared c γ a = energyMomentumSquared c γ b := by
  have hd : ∀ s ∈ I, HasDerivAt (energyMomentumSquared c γ) 0 s :=
    fun _ hs => hasDerivAt_energyMomentumSquared_zero hγ henergy hs
  exact hγ.isOpen.is_const_of_deriv_eq_zero hγ.isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ha hb

/-- The polynomial numerator comes from the actual checked Ricci tensor and first integral. -/
theorem ricci_energyMomentum_eq {γ : ℝ → E4} {I : Set ℝ} {c : ℝ}
    (hγ : metric.IsGeodesic γ I)
    (henergy : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = c)
    {s : ℝ} (hs : s ∈ I) :
    metric.ricci (γ s) (deriv γ s) (deriv γ s) =
      (3 * c + (3 * c + 4 * energyMomentumSquared c γ s) * (γ s 0) ^ 2) /
        (1 + (γ s 0) ^ 2) ^ 3 := by
  rw [ricci_eq_g (hγ.mem_U s hs), henergy s hs]
  dsimp [energyMomentumSquared]
  field_simp [(timeDenominator_pos (γ s)).ne']
  ring

/-- Every actual positive-clock affine geodesic, even on a short open interval, has nonzero
actual Ricci somewhere. No causal sign, maximality or completeness is needed for this lemma. -/
theorem exists_ricci_ne_zero_of_positive_clock {γ : ℝ → E4} {I : Set ℝ}
    (hγ : metric.IsGeodesic γ I) (hfuture : ∀ s ∈ I, 0 < deriv γ s 0) :
    ∃ s ∈ I, metric.ricci (γ s) (deriv γ s) (deriv γ s) ≠ 0 := by
  obtain ⟨a, ha⟩ := hγ.nonempty
  let c := g (γ a) (deriv γ a) (deriv γ a)
  have henergy : ∀ s ∈ I, g (γ s) (deriv γ s) (deriv γ s) = c :=
    fun s hs => hγ.g_velocity_const hs ha
  let P := energyMomentumSquared c γ a
  let B := 3 * c + 4 * P
  by_contra h
  push Not at h
  have hpoly : ∀ s ∈ I, 3 * c + B * (γ s 0) ^ 2 = 0 := by
    intro s hs
    have hr := h s hs
    rw [ricci_energyMomentum_eq hγ henergy hs,
      energyMomentumSquared_const hγ henergy hs ha] at hr
    exact (div_eq_zero_iff.1 hr).resolve_right
      (pow_ne_zero 3 (timeDenominator_pos (γ s)).ne')
  have hpolyDeriv : ∀ s ∈ I, B * (2 * γ s 0 * deriv γ s 0) = 0 := by
    intro s hs
    have hd : HasDerivAt (fun u => 3 * c + B * (γ u 0) ^ 2)
        (B * (2 * γ s 0 * deriv γ s 0)) s := by
      convert (((hasDerivAt_time_coordinate hγ hs).pow 2).const_mul B).const_add
        (3 * c) using 1 <;> first | rfl | norm_num
    have heq : (fun u => 3 * c + B * (γ u 0) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [hγ.isOpen.mem_nhds hs] with u hu
      exact hpoly u hu
    exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq heq)
  by_cases hB : B = 0
  · have hc : c = 0 := by nlinarith [hpoly a ha]
    have hP : P = 0 := by dsimp [B] at hB; nlinarith
    have hPa : (1 + (γ a 0) ^ 2) * (deriv γ a 0) ^ 2 = 0 := by
      have hp : energyMomentumSquared c γ a = 0 := hP
      simpa only [energyMomentumSquared, hc, add_zero] using hp
    exact (ne_of_gt (mul_pos (timeDenominator_pos (γ a))
      (sq_pos_of_pos (hfuture a ha)))) hPa
  · have htime : ∀ s ∈ I, γ s 0 = 0 := by
      intro s hs
      have hp : 2 * γ s 0 * deriv γ s 0 = 0 :=
        (mul_eq_zero.1 (hpolyDeriv s hs)).resolve_left hB
      have hp' : 2 * γ s 0 = 0 :=
        (mul_eq_zero.1 hp).resolve_right (ne_of_gt (hfuture s hs))
      linarith
    have heq : (fun s => γ s 0) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [hγ.isOpen.mem_nhds ha] with s hs
      exact htime s hs
    have hv : deriv γ a 0 = 0 := (hasDerivAt_time_coordinate hγ ha).unique
      ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq heq)
    exact (ne_of_gt (hfuture a ha)) hv

/-- Every actual future causal geodesic on its own actual nonempty open affine domain has
a generic point. This is stronger than the maximal-domain target and assumes no completeness. -/
theorem exists_genericAt_of_causal_geodesic {G : ℝ → Window} {D : Set ℝ}
    (hG : spacetime.IsSpacetimeGeodesic G D)
    (hC : ∀ s ∈ D, spacetime.CCone (G s) (vel (E := E4) G s)) :
    ∃ s ∈ D, spacetime.IsGenericAt (G s) (vel (E := E4) G s) := by
  let γ : ℝ → E4 := fun s => (G s : E4)
  have hγ : metric.IsGeodesic γ D := spacetime_geodesic_iff.1 hG
  have hfuture : ∀ s ∈ D, 0 < deriv γ s 0 := by
    intro s hs
    have hf := (spacetime_isFutureVec_iff (G s) (vel (E := E4) G s)).1 (hC s hs).2.2
    simpa only [spacetime_vel] using hf
  obtain ⟨s, hs, hRic⟩ := exists_ricci_ne_zero_of_positive_clock hγ hfuture
  have hv0 : deriv γ s ≠ 0 := by
    simpa only [spacetime_vel] using (hC s hs).1
  have hcausal : g (γ s) (deriv γ s) (deriv γ s) ≤ 0 := by
    simpa only [spacetime_g, spacetime_vel] using (hC s hs).2.1
  have hgen : metric.IsGenericVec (γ s) (deriv γ s) :=
    LorentzMetric.generic_of_causal_ricci_ne_zero metric (hγ.mem_U s hs) hcausal hv0
      (by simp [Minkowski.E4]) hRic
  refine ⟨s, hs, ?_⟩
  change metric.IsGenericVec (G s : E4) (deriv γ s)
  exact hgen

/-- The exact frozen target, preserving the actual maximal affine domain quantifier. -/
theorem spacetime_causalGeneric : spacetime.CausalGeneric := by
  intro G D hG hC
  exact exists_genericAt_of_causal_geodesic hG.1 hC

end BounceWindow
end SingularityLab.Geometry
