import SingularityLab.Geometry.BounceWindowTrappedSphere

/-!
# Actual null-normal traces and the original smooth trapped-surface predicate

All metric, connection and secondFF identities below are for the actual bounce-window metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot)
open LorentzSpacetime (F2)

noncomputable def sphereKOut (z : E4) : E4 := ![Real.sqrt 5, z 1, z 2, z 3]
noncomputable def sphereKIn (z : E4) : E4 :=
  ![Real.sqrt 5 / 10, -z 1 / 10, -z 2 / 10, -z 3 / 10]

theorem sdot_sphereKOut (z V : E4) : sdot (sphereKOut z) V = sdot z V := by
  simp [sphereKOut, sdot]

theorem sdot_sphereKIn (z V : E4) : sdot (sphereKIn z) V = -sdot z V / 10 := by
  simp [sphereKIn, sdot]
  ring

theorem sphereKOut_null {z : E4} (hz : z ∈ sphereAmbient) : g z (sphereKOut z) (sphereKOut z) = 0 := by
  have hr := (sphereAmbient_constraints hz).2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [g_on_sphere hz]
  simp [sphereKOut, sdot]
  dsimp [spatialSquare, sdot] at hr
  nlinarith

theorem sphereKIn_null {z : E4} (hz : z ∈ sphereAmbient) : g z (sphereKIn z) (sphereKIn z) = 0 := by
  have hr := (sphereAmbient_constraints hz).2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [g_on_sphere hz]
  simp [sphereKIn, sdot]
  dsimp [spatialSquare, sdot] at hr
  nlinarith

theorem sphereKOut_KIn {z : E4} (hz : z ∈ sphereAmbient) : g z (sphereKOut z) (sphereKIn z) = -1 := by
  have hr := (sphereAmbient_constraints hz).2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  rw [g_on_sphere hz]
  simp [sphereKOut, sphereKIn, sdot]
  dsimp [spatialSquare, sdot] at hr
  nlinarith

theorem sphereKOut_normal (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    g (spherePhi σ y) (sphereKOut (spherePhi σ y)) (fderiv ℝ (spherePhi σ) y u) = 0 := by
  rw [g_on_sphere (spherePhi_mem_ambient σ hσ y), spherePhi_d0, mul_zero, neg_zero, zero_add,
    sdot_sphereKOut, spherePhi_sdot_d σ hσ, mul_zero]

theorem sphereKIn_normal (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    g (spherePhi σ y) (sphereKIn (spherePhi σ y)) (fderiv ℝ (spherePhi σ) y u) = 0 := by
  rw [g_on_sphere (spherePhi_mem_ambient σ hσ y), spherePhi_d0, mul_zero, neg_zero, zero_add,
    sdot_sphereKIn, spherePhi_sdot_d σ hσ]
  norm_num

theorem spherePhi_derivative_injective (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    Function.Injective (fderiv ℝ (spherePhi σ) y) := by
  intro a b hab
  by_contra hne
  have h := spherePhi_spacelike σ hσ y (a - b) (sub_ne_zero.2 hne)
  rw [map_sub, hab, sub_self] at h
  simp at h

/-- All actual null normals to the actual sphere tangent plane are covered. -/
theorem sphere_null_normal_cases (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) {k : E4}
    (hkk : g (spherePhi σ y) k k = 0)
    (hkD : ∀ w, g (spherePhi σ y) k (fderiv ℝ (spherePhi σ) y w) = 0) :
    (∃ α : ℝ, k = α • sphereKOut (spherePhi σ y)) ∨
      ∃ β : ℝ, k = β • sphereKIn (spherePhi σ y) :=
  IsLorentzian.null_normal_dichotomy (isLorentzian_g _) Minkowski.finrank_E4
    finrank_euclideanSpace_fin (D := fderiv ℝ (spherePhi σ) y)
    (spherePhi_derivative_injective σ hσ y)
    (sphereKOut_null (spherePhi_mem_ambient σ hσ y))
    (sphereKIn_null (spherePhi_mem_ambient σ hσ y))
    (sphereKOut_KIn (spherePhi_mem_ambient σ hσ y))
    (sphereKOut_normal σ hσ y) (sphereKIn_normal σ hσ y) hkD hkk

theorem sphere_null_normal_spatial_parallel (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) {k : E4}
    (hkk : g (spherePhi σ y) k k = 0)
    (hkD : ∀ w, g (spherePhi σ y) k (fderiv ℝ (spherePhi σ) y w) = 0) (V : E4) :
    sdot k V = sdot k (spherePhi σ y) * sdot (spherePhi σ y) V := by
  have hrad : sdot (spherePhi σ y) (spherePhi σ y) = 1 := spherePhi_spatialSquare σ hσ y
  rcases sphere_null_normal_cases σ hσ y hkk hkD with ⟨α, rfl⟩ | ⟨β, rfl⟩
  · have he (W : E4) : sdot (α • sphereKOut (spherePhi σ y)) W =
        α * sdot (sphereKOut (spherePhi σ y)) W := by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, he, sdot_sphereKOut, sdot_sphereKOut, hrad]
    ring
  · have he (W : E4) : sdot (β • sphereKIn (spherePhi σ y)) W =
        β * sdot (sphereKIn (spherePhi σ y)) W := by
      simp only [sdot, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, he, sdot_sphereKIn, sdot_sphereKIn, hrad]
    ring

/-- Actual Γ, not an independently specified extrinsic curvature. -/
theorem sphere_Γ_zero (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    metric.Γ (spherePhi σ y) (fderiv ℝ (spherePhi σ) y u)
      (fderiv ℝ (spherePhi σ) y u) 0 =
        -2 * sdot (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) := by
  rw [Γ_apply_zero (spherePhi_mem_window σ hσ y), spherePhi_time, spherePhi_spatialSquare σ hσ]
  norm_num

theorem sphere_Γ_succ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) (i : Fin 3) :
    metric.Γ (spherePhi σ y) (fderiv ℝ (spherePhi σ) y u)
      (fderiv ℝ (spherePhi σ) y u) i.succ =
        sdot (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) * spherePhi σ y i.succ := by
  rw [Γ_apply_succ (spherePhi_mem_window σ hσ y), spherePhi_time, spherePhi_spatialSquare σ hσ,
    spherePhi_d0, spherePhi_sdot_d σ hσ]
  norm_num

theorem sphere_secondFF_diag (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) (k : E4) (u : F2) :
    spacetime.secondFFv (he := windowChart_mem_atlas) (spherePhi σ) y k u u =
      2 * k 0 * sdot (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) +
        5 * sdot k (fderiv ℝ (fderiv ℝ (spherePhi σ)) y u u) +
        5 * sdot (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) *
          sdot k (spherePhi σ y) := by
  let D := fderiv ℝ (spherePhi σ) y u
  let H := fderiv ℝ (fderiv ℝ (spherePhi σ)) y u u
  have hΓ0 : metric.Γ (spherePhi σ y) D D 0 = -2 * sdot D D := sphere_Γ_zero σ hσ y u
  have hΓi : ∀ i : Fin 3, metric.Γ (spherePhi σ y) D D i.succ =
      sdot D D * spherePhi σ y i.succ := sphere_Γ_succ σ hσ y u
  have hΓ1 : metric.Γ (spherePhi σ y) D D 1 = sdot D D * spherePhi σ y 1 := by
    simpa using hΓi 0
  have hΓ2 : metric.Γ (spherePhi σ y) D D 2 = sdot D D * spherePhi σ y 2 := by
    simpa using hΓi 1
  have hΓ3 : metric.Γ (spherePhi σ y) D D 3 = sdot D D * spherePhi σ y 3 := by
    simpa using hΓi 2
  have hΓdot : sdot k (metric.Γ (spherePhi σ y) D D) = sdot D D * sdot k (spherePhi σ y) := by
    dsimp [sdot]
    rw [hΓ1, hΓ2, hΓ3]
    dsimp [sdot]
    ring
  have hH0 : H 0 = 0 := spherePhi_dd0 σ hσ y u u
  have hadd : sdot k (H + metric.Γ (spherePhi σ y) D D) =
      sdot k H + sdot k (metric.Γ (spherePhi σ y) D D) := by
    simp only [sdot, Pi.add_apply]
    ring
  change g (spherePhi σ y) k (H + metric.Γ (spherePhi σ y) D D) = _
  rw [g_on_sphere (spherePhi_mem_ambient σ hσ y)]
  simp only [Pi.add_apply]
  rw [hH0, hΓ0, hadd, hΓdot]
  dsimp [D, H]
  ring

/-- Every actual null normal and every actual induced-orthonormal frame has this trace. -/
theorem sphere_normal_trace (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) (k : E4)
    (hkk : g (spherePhi σ y) k k = 0)
    (hkD : ∀ w, g (spherePhi σ y) k (fderiv ℝ (spherePhi σ) y w) = 0)
    (u : Fin 2 → F2)
    (hu : ∀ i j, g (spherePhi σ y) (fderiv ℝ (spherePhi σ) y (u i))
      (fderiv ℝ (spherePhi σ) y (u j)) = if i = j then 1 else 0) :
    ∑ i, spacetime.secondFFv (he := windowChart_mem_atlas) (spherePhi σ) y k (u i) (u i) =
      (4 / 5 : ℝ) * k 0 := by
  have hpar := sphere_null_normal_spatial_parallel σ hσ y hkk hkD
  have hone : ∀ i, sdot (fderiv ℝ (spherePhi σ) y (u i))
      (fderiv ℝ (spherePhi σ) y (u i)) = (1 / 5 : ℝ) := by
    intro i
    have h := hu i i
    rw [if_pos rfl, g_on_sphere (spherePhi_mem_ambient σ hσ y), spherePhi_d0,
      mul_zero, neg_zero, zero_add] at h
    linarith
  have hterm : ∀ i, spacetime.secondFFv (he := windowChart_mem_atlas)
      (spherePhi σ) y k (u i) (u i) = (2 / 5 : ℝ) * k 0 := by
    intro i
    rw [sphere_secondFF_diag σ hσ, hpar, spherePhi_sdot_dd σ hσ, hone]
    ring
  rw [Fin.sum_univ_two, hterm, hterm]
  ring

theorem spherePatch_isTrapped (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (spherePatch σ hσ).IsTrappedPatch := by
  intro y hy k hkk hkD hfut u hu
  have hfuture : g (spherePhi σ y) (ev 0) k < 0 := hfut
  have hk0 : 0 < k 0 := by
    rw [g_apply] at hfuture
    simpa [ev, sdot] using hfuture
  change 0 < ∑ i, spacetime.secondFFv (he := windowChart_mem_atlas)
    (spherePhi σ) y k (u i) (u i)
  rw [sphere_normal_trace σ hσ y k hkk hkD u hu]
  positivity

/-- The original smooth predicate on the same actual Window carrier. -/
theorem spacetime_isClosedTrappedSurface : spacetime.IsClosedTrappedSurface trappedSphere := by
  refine ⟨trappedSphere_nonempty, isCompact_trappedSphere, fun x hx => ?_⟩
  obtain ⟨σ, hσ, hxU⟩ := spherePatch_cover hx
  exact ⟨spherePatch σ hσ, hxU, spherePatch_isTrapped σ hσ⟩

theorem spacetime_hpTrappingCondition : spacetime.HPTrappingCondition :=
  Or.inl ⟨trappedSphere, spacetime_isClosedTrappedSurface⟩

end SingularityLab.Geometry.BounceWindow
