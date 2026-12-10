import SingularityLab.Geometry.BounceWindowSpacetime
import SingularityLab.Geometry.FlrwTrapped

/-!
# The actual compact embedded sphere at time minus two

Only pure coordinate sphere facts are reused from FlrwTrapped: compactness,
stereographic inverse/image/smoothness and differentiated coordinate constraints.
No Flrw trapped-surface theorem or old metric/connection identity is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.BounceWindow

open Set Filter Topology ContinuousLinearMap
open Minkowski (E4 ev)
open Flrw (sdot)
open LorentzSpacetime (F2)

noncomputable def sphereShift (z : E4) : E4 := (-2 : ℝ) • ev 0 + z
noncomputable def sphereUnshift (z : E4) : E4 := (2 : ℝ) • ev 0 + z

theorem sphereUnshift_shift (z : E4) : sphereUnshift (sphereShift z) = z := by
  ext i
  fin_cases i <;> simp [sphereUnshift, sphereShift, ev]

theorem sphereShift_unshift (z : E4) : sphereShift (sphereUnshift z) = z := by
  ext i
  fin_cases i <;> simp [sphereUnshift, sphereShift, ev]

theorem continuous_sphereShift : Continuous sphereShift := continuous_const.add continuous_id
theorem continuous_sphereUnshift : Continuous sphereUnshift := continuous_const.add continuous_id

def sphereAmbient : Set E4 := sphereShift '' Flrw.sphere 1
def trappedSphere : Set Window := (Subtype.val : Window → E4) ⁻¹' sphereAmbient

theorem sphereAmbient_constraints {z : E4} (hz : z ∈ sphereAmbient) :
    z 0 = -2 ∧ spatialSquare z = 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  constructor
  · simp [sphereShift, ev, hw.1]
  · simpa [spatialSquare, sdot, sphereShift, ev, pow_two] using hw.2

theorem sphereAmbient_subset_windowDomain : sphereAmbient ⊆ windowDomain := by
  intro z hz
  have ht := (sphereAmbient_constraints hz).1
  constructor <;> left <;> rw [ht] <;> norm_num [windowTime]

theorem trappedSphere_image_val : (Subtype.val : Window → E4) '' trappedSphere = sphereAmbient := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, sphereAmbient_subset_windowDomain hz⟩, hz, rfl⟩

theorem isCompact_trappedSphere : IsCompact trappedSphere := by
  apply windowVal_isOpenEmbedding.isEmbedding.isCompact_iff.2
  rw [trappedSphere_image_val]
  exact (Flrw.isCompact_sphere 1).image continuous_sphereShift

theorem trappedSphere_nonempty : trappedSphere.Nonempty := by
  obtain ⟨z, hz⟩ := Flrw.sphere_nonempty 1 zero_le_one
  have hshift : sphereShift z ∈ sphereAmbient := ⟨z, hz, rfl⟩
  exact ⟨⟨sphereShift z, sphereAmbient_subset_windowDomain hshift⟩, hshift⟩

noncomputable def spherePhi (σ : ℝ) (y : F2) : E4 := sphereShift (Flrw.stPhi σ 1 y)
noncomputable def spherePsi (σ : ℝ) (z : E4) : F2 := Flrw.stPsi σ 1 (sphereUnshift z)
def spherePatchDomain (σ : ℝ) : Set Window :=
  (fun x => sphereUnshift (x : E4)) ⁻¹' Flrw.stU σ 1

theorem contDiff_spherePhi (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (spherePhi σ) :=
  contDiff_const.add (Flrw.contDiff_stPhi σ 1)

theorem fderiv_spherePhi (σ : ℝ) (y : F2) :
    fderiv ℝ (spherePhi σ) y = fderiv ℝ (Flrw.stPhi σ 1) y := by
  unfold spherePhi sphereShift
  exact fderiv_const_add _

theorem fderiv2_spherePhi (σ : ℝ) (y : F2) :
    fderiv ℝ (fderiv ℝ (spherePhi σ)) y = fderiv ℝ (fderiv ℝ (Flrw.stPhi σ 1)) y := by
  rw [show fderiv ℝ (spherePhi σ) = fderiv ℝ (Flrw.stPhi σ 1) from
    funext (fderiv_spherePhi σ)]

theorem spherePhi_mem_ambient (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    spherePhi σ y ∈ sphereAmbient :=
  ⟨Flrw.stPhi σ 1 y, (Flrw.stPhi_mem σ 1 hσ one_pos y).1, rfl⟩

theorem spherePhi_mem_window (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    spherePhi σ y ∈ windowDomain := sphereAmbient_subset_windowDomain (spherePhi_mem_ambient σ hσ y)

theorem spherePhi_time (σ : ℝ) (y : F2) : spherePhi σ y 0 = -2 := by
  simp [spherePhi, sphereShift, Flrw.stPhi_zero, ev]

theorem spherePhi_spatialSquare (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    spatialSquare (spherePhi σ y) = 1 := (sphereAmbient_constraints (spherePhi_mem_ambient σ hσ y)).2

theorem spherePhi_d0 (σ : ℝ) (y u : F2) : fderiv ℝ (spherePhi σ) y u 0 = 0 := by
  rw [fderiv_spherePhi, Flrw.fderiv_stPhi]
  rfl

theorem spherePhi_dd0 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u v : F2) :
    fderiv ℝ (fderiv ℝ (spherePhi σ)) y v u 0 = 0 := by
  rw [fderiv2_spherePhi]
  exact Flrw.patch_dd0 (Flrw.stPatch σ 1 hσ one_pos) (mem_univ y) u v

theorem spherePhi_sdot_d (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    sdot (spherePhi σ y) (fderiv ℝ (spherePhi σ) y u) = 0 := by
  rw [fderiv_spherePhi]
  have h := Flrw.patch_sdot_d (Flrw.stPatch σ 1 hσ one_pos) (mem_univ y) u
  change sdot (Flrw.stPhi σ 1 y) (fderiv ℝ (Flrw.stPhi σ 1) y u) = 0 at h
  simpa [spherePhi, sphereShift, sdot, ev] using h

theorem spherePhi_sdot_dd (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) :
    sdot (spherePhi σ y) (fderiv ℝ (fderiv ℝ (spherePhi σ)) y u u) =
      -sdot (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) := by
  rw [fderiv_spherePhi, fderiv2_spherePhi]
  have h := Flrw.patch_sdot_dd (Flrw.stPatch σ 1 hσ one_pos) (mem_univ y) u
  change sdot (Flrw.stPhi σ 1 y) (fderiv ℝ (fderiv ℝ (Flrw.stPhi σ 1)) y u u) =
    -sdot (fderiv ℝ (Flrw.stPhi σ 1) y u) (fderiv ℝ (Flrw.stPhi σ 1) y u) at h
  simpa [spherePhi, sphereShift, sdot, ev] using h

/-- This is the actual new metric restricted to the actual new sphere. -/
theorem g_on_sphere {z : E4} (hz : z ∈ sphereAmbient) (V W : E4) :
    g z V W = -(V 0 * W 0) + 5 * sdot V W := by
  obtain ⟨ht, hr⟩ := sphereAmbient_constraints hz
  rw [g_apply]
  norm_num [spatialCoefficient, ht, hr]

theorem spherePhi_spacelike (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y u : F2) (hu : u ≠ 0) :
    0 < g (spherePhi σ y) (fderiv ℝ (spherePhi σ) y u) (fderiv ℝ (spherePhi σ) y u) := by
  rw [g_on_sphere (spherePhi_mem_ambient σ hσ y), spherePhi_d0, mul_zero, neg_zero, zero_add,
    fderiv_spherePhi, Flrw.fderiv_stPhi, Flrw.stD_sq σ 1 hσ]
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hq := Flrw.stQ_pos y
  positivity

theorem spherePhi_spherePsi (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {z : E4}
    (hz : z ∈ sphereAmbient) (hzU : sphereUnshift z ∈ Flrw.stU σ 1) :
    spherePhi σ (spherePsi σ z) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  simp only [sphereUnshift_shift] at hzU
  unfold spherePhi spherePsi
  rw [sphereUnshift_shift, Flrw.stPhi_stPsi σ 1 hσ hw hzU]

theorem spherePsi_spherePhi (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y : F2) :
    spherePsi σ (spherePhi σ y) = y := by
  unfold spherePsi spherePhi
  rw [sphereUnshift_shift]
  exact Flrw.stPsi_stPhi σ 1 hσ one_pos y

theorem spherePsi_continuousOn (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (spherePsi σ) (spherePhi σ '' univ) := by
  apply (Flrw.stPsi_continuousOn σ 1 hσ one_pos).comp continuous_sphereUnshift.continuousOn
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, hy, (sphereUnshift_shift _).symm⟩

theorem spherePatch_image (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    trappedSphere ∩ spherePatchDomain σ = windowChart.symm '' (spherePhi σ '' univ) := by
  ext x
  constructor
  · rintro ⟨hx, hxU⟩
    refine ⟨spherePhi σ (spherePsi σ (x : E4)), ⟨spherePsi σ (x : E4), mem_univ _, rfl⟩, ?_⟩
    rw [spherePhi_spherePsi σ hσ hx hxU]
    exact windowChart.left_inv (by rw [windowChart_source]; exact mem_univ _)
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    have hchart : (windowChart.symm (spherePhi σ y) : E4) = spherePhi σ y :=
      windowChart.right_inv (by rw [windowChart_target]; exact spherePhi_mem_window σ hσ y)
    constructor
    · change (windowChart.symm (spherePhi σ y) : E4) ∈ sphereAmbient
      rw [hchart]
      exact spherePhi_mem_ambient σ hσ y
    · change sphereUnshift (windowChart.symm (spherePhi σ y) : E4) ∈ Flrw.stU σ 1
      rw [hchart]
      change sphereUnshift (sphereShift (Flrw.stPhi σ 1 y)) ∈ _
      rw [sphereUnshift_shift]
      exact (Flrw.stPhi_mem σ 1 hσ one_pos y).2

noncomputable def spherePatch (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    spacetime.SpacelikePatch trappedSphere F2 where
  e := windowChart
  he := windowChart_mem_atlas
  V := univ
  isOpen_V := isOpen_univ
  φ := spherePhi σ
  smooth := (contDiff_spherePhi σ).contDiffOn
  mem_target := fun y _ => by rw [windowChart_target]; exact spherePhi_mem_window σ hσ y
  spacelike := fun y _ u hu => spherePhi_spacelike σ hσ y u hu
  U := spherePatchDomain σ
  isOpen_U := (Flrw.isOpen_stU σ 1).preimage
    (continuous_sphereUnshift.comp continuous_subtype_val)
  image := spherePatch_image σ hσ
  ψ := spherePsi σ
  cont_ψ := spherePsi_continuousOn σ hσ
  left_inv := fun y _ => spherePsi_spherePhi σ hσ y

theorem spherePatch_cover {x : Window} (hx : x ∈ trappedSphere) :
    ∃ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), x ∈ (spherePatch σ hσ).U := by
  obtain ⟨w, hw, heq⟩ := hx
  have hxun : sphereUnshift (x : E4) = w := by rw [← heq, sphereUnshift_shift]
  by_cases h : w 3 < 1
  · refine ⟨1, Or.inl rfl, ?_⟩
    change sphereUnshift (x : E4) ∈ Flrw.stU 1 1
    rw [hxun]
    change (1 : ℝ) * w 3 < 1
    linarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    change sphereUnshift (x : E4) ∈ Flrw.stU (-1) 1
    rw [hxun]
    change (-1 : ℝ) * w 3 < 1
    have hs := Flrw.sphere_sq_le hw (3 : Fin 4)
    nlinarith

end SingularityLab.Geometry.BounceWindow
