import SingularityLab.Geometry.SG36SpecC
import SingularityLab.Geometry.SG36MainB
import SingularityLab.Geometry.SG36Ctl

/-!
# SG-36 C1c proofs: the vertical-correction impossibility is a theorem

* `correctionImpossibility` — a constant-density corrected piece that is pointwise timelike for all
  small `s ≠ 0` has `c ≤ 0` (frozen `corrEnergyUniform` Peano estimate: `corrEnergy ≥ s²(c − ε)`
  contradicts `corrEnergy < 0` for every `ε > 0`).
* `correctionRouteIndexNonpos` — two such pieces with `h₂(b) = 0` force `I₁ + I₂ ≤ 0`.
* `surfaceStartObstruction_impossibility` — in the actual `C²` Minkowski inward sphere the SG-35
  broken field has `I₁ + I₂ = 79/121`, so **no** two-piece corrected family with constant densities,
  the frozen endpoint/junction condition and the fixed end `γ(2)` has both pieces pointwise
  timelike.  This is the round's headline, as a theorem.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **C1c-1**: a constant-density corrected piece that is pointwise timelike for all small `s ≠ 0`
has non-positive density. -/
theorem correctionImpossibility (S : LorentzSpacetimeC2 E X) : CorrectionImpossibility S := by
  intro γ I V Z α β c hγ hαβ habI hV hZ hnull hDV hdens hneg
  by_contra hcon
  push Not at hcon
  have hunif := corrEnergyUniform S γ I V Z α β hγ hαβ habI hV hZ hnull hDV (c / 2) (by linarith)
  obtain ⟨δ, hδ, hδb⟩ := hunif
  have hhalf : (0:ℝ) < δ / 2 := by linarith
  have habs : |δ / 2| = δ / 2 := abs_of_pos hhalf
  have hδ' : |δ / 2| < δ := by rw [habs]; linarith
  have hs0 : (δ / 2 : ℝ) ≠ 0 := ne_of_gt hhalf
  have ht : α ∈ Icc α β := left_mem_Icc.2 hαβ
  have hE := hδb (δ / 2) hδ' α ht
  rw [hdens α ht] at hE
  have hneg' := hneg (δ / 2) hs0 α ht
  have hs2 : 0 < (δ / 2) ^ 2 := by positivity
  have h1 := (abs_le.1 hE).1
  have hlow : (δ / 2) ^ 2 * (c / 2) ≤ S.corrEnergy γ V Z (δ / 2) α := by
    have : (δ / 2) ^ 2 * c - (c / 2) * (δ / 2) ^ 2 = (δ / 2) ^ 2 * (c / 2) := by ring
    linarith [h1, this.symm.le, this.le]
  have hpos : 0 < (δ / 2) ^ 2 * (c / 2) := mul_pos hs2 (by linarith)
  linarith

/-- **C1c-2**: two pointwise-timelike uniform pieces with the fixed end force a non-positive
piece-index sum. -/
theorem correctionRouteIndexNonpos (S : LorentzSpacetimeC2 E X) : CorrectionRouteIndexNonpos S := by
  intro γ I V₁ V₂ Z₁ Z₂ a m b c₁ c₂ hγ ham hmb habI hV₁ hV₂ hZ₁ hZ₂ hnull hDV₁ hDV₂
    hdens₁ hdens₂ hneg₁ hneg₂ hend
  have hamb : a ≤ b := le_trans ham.le hmb.le
  have hsub₁ : Icc a m ⊆ I := fun t ht => habI ⟨ht.1, le_trans ht.2 hmb.le⟩
  have hsub₂ : Icc m b ⊆ I := fun t ht => habI ⟨le_trans ham.le ht.1, ht.2⟩
  have hc₁ : c₁ ≤ 0 :=
    correctionImpossibility S γ I V₁ Z₁ a m c₁ hγ ham.le hsub₁ hV₁ hZ₁
      (fun t ht => hnull t ⟨ht.1, le_trans ht.2 hmb.le⟩)
      (fun t ht => hDV₁ t ⟨ht.1, le_trans ht.2 hmb.le⟩)
      (fun t ht => hdens₁ t ht) (fun s hs t ht => hneg₁ s hs t ht)
  have hc₂ : c₂ ≤ 0 :=
    correctionImpossibility S γ I V₂ Z₂ m b c₂ hγ hmb.le hsub₂ hV₂ hZ₂
      (fun t ht => hnull t ⟨le_trans ham.le ht.1, ht.2⟩)
      (fun t ht => hDV₂ t ⟨le_trans ham.le ht.1, ht.2⟩)
      (fun t ht => hdens₂ t ht) (fun s hs t ht => hneg₂ s hs t ht)
  have hid := correctionWeightedAverageC S γ I V₁ V₂ a m b c₁ c₂ hγ ham hmb habI hV₁ hV₂ hend
  have h1 : c₁ * (m - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc₁ (by linarith)
  have h2 : c₂ * (b - m) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc₂ (by linarith)
  linarith [hid, h1, h2]

end General

/-! ### The concrete consequence in the actual `C²` Minkowski inward sphere -/

/-- The normal geodesic of `ellIn` is the affine line `ellE (-1)`; its tangent is null. -/
theorem smink_normal_null : ∀ t ∈ Icc (0:ℝ) 2,
    Smink.gA (normalGeo Smink sphS ellIn 0) (vel (normalGeo Smink sphS ellIn 0))
      (vel (normalGeo Smink sphS ellIn 0)) t = 0 := by
  intro t ht
  have hline : normalGeo Smink sphS ellIn 0 = lineE (-1) := by
    rw [ellIn_eq']; exact (normal_ellE (-1)).2
  have hvel : vel (E := E4) (normalGeo Smink sphS ellIn 0) t = ![1, 0, 0, -1] := by
    rw [hline, vel_E4, (hasDerivAt_lineE (-1) t).deriv, ellE_zero (-1)]
  rw [smink_gA, hvel]
  simp [Minkowski.eta_apply]

/-- The SG-35 broken fields of the inward sphere are screen fields (`g(D_tV, γ′) = 0`). -/
theorem smink_broken_screen : ∀ t ∈ Icc (0:ℝ) 2,
    Smink.gA (normalGeo Smink sphS ellIn 0) (Smink.covDA (normalGeo Smink sphS ellIn 0) ctlV₁)
      (vel (normalGeo Smink sphS ellIn 0)) t = 0 ∧
    Smink.gA (normalGeo Smink sphS ellIn 0) (Smink.covDA (normalGeo Smink sphS ellIn 0) ctlV₂)
      (vel (normalGeo Smink sphS ellIn 0)) t = 0 := by
  intro t ht
  have hline : normalGeo Smink sphS ellIn 0 = lineE (-1) := by
    rw [ellIn_eq']; exact (normal_ellE (-1)).2
  have hvel : vel (E := E4) (normalGeo Smink sphS ellIn 0) t = ![1, 0, 0, -1] := by
    rw [hline, vel_E4, (hasDerivAt_lineE (-1) t).deriv, ellE_zero (-1)]
  have hzero : ∀ (d : ℝ), Smink.gA (normalGeo Smink sphS ellIn 0)
      (fun _ => d • (![0, 1, 0, 0] : E4)) (vel (normalGeo Smink sphS ellIn 0)) t = 0 := by
    intro d
    rw [smink_gA, hvel, Minkowski.eta_apply]
    simp
  have hV₁ : Smink.covDA (normalGeo Smink sphS ellIn 0) ctlV₁ =
      fun τ => (-1 + 3 / 11 * (2 - 2 * τ)) • (![0, 1, 0, 0] : E4) := by
    rw [ctlV₁_eq]
    exact funext fun τ => covDA_smink ((hd_V₁ τ).smul_const (![0, 1, 0, 0] : E4))
  have hV₂ : Smink.covDA (normalGeo Smink sphS ellIn 0) ctlV₂ =
      fun τ => (3 / 11 * (2 - 2 * τ)) • (![0, 1, 0, 0] : E4) := by
    rw [ctlV₂_eq]
    exact funext fun τ => covDA_smink ((hd_V₂ τ).smul_const (![0, 1, 0, 0] : E4))
  constructor
  · rw [hV₁]
    exact hzero _
  · rw [hV₂]
    exact hzero _

/-- **The round's headline, as a theorem**: for the SG-35 `b = 2` broken field in the actual `C²`
Minkowski inward sphere, no two-piece corrected family with constant densities, `C¹` corrected
fields, the frozen endpoint/junction condition (`h₂(b) = 0`) and the fixed end `γ(2)` has both pieces
pointwise timelike — because the piece-index sum is `79/121 > 0`. -/
theorem surfaceStartObstruction_impossibility :
    ¬ (∃ (Z₁ Z₂ : ℝ → E4) (c₁ c₂ : ℝ),
      C1Along (normalGeo Smink sphS ellIn 0) Z₁ (normalDom Smink sphS ellIn 0) ∧
      C1Along (normalGeo Smink sphS ellIn 0) Z₂ (normalDom Smink sphS ellIn 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Smink.corrDensity (normalGeo Smink sphS ellIn 0) ctlV₁ Z₁ t = c₁) ∧
      (∀ t ∈ Icc (1:ℝ) 2,
        Smink.corrDensity (normalGeo Smink sphS ellIn 0) ctlV₂ Z₂ t = c₂) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
        Smink.corrEnergy (normalGeo Smink sphS ellIn 0) ctlV₁ Z₁ s t < 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ t ∈ Icc (1:ℝ) 2,
        Smink.corrEnergy (normalGeo Smink sphS ellIn 0) ctlV₂ Z₂ s t < 0) ∧
      Smink.corrPrim (normalGeo Smink sphS ellIn 0) ctlV₂ c₂
        (Smink.corrPrim (normalGeo Smink sphS ellIn 0) ctlV₁ c₁ 0 0 1) 1 2 = 0) := by
  rintro ⟨Z₁, Z₂, c₁, c₂, hZ₁, hZ₂, hdens₁, hdens₂, hneg₁, hneg₂, hend⟩
  have hγ : Smink.IsSpacetimeGeodesic (normalGeo Smink sphS ellIn 0) univ := by
    have h := normalGeo_geod (S := Smink) (σ := sphS) (ℓ := ellIn) (u₀ := 0)
    rw [show normalDom Smink sphS ellIn 0 = univ from by
      rw [ellIn_eq']; exact (normal_ellE (-1)).1] at h
    exact h
  have hnull : ∀ t ∈ Icc (0:ℝ) 2,
      Smink.gA (normalGeo Smink sphS ellIn 0) (vel (normalGeo Smink sphS ellIn 0))
        (vel (normalGeo Smink sphS ellIn 0)) t = 0 := smink_normal_null
  have hscr := smink_broken_screen
  -- the frozen fields are `C¹` along the geodesic on `univ`
  have hV₁ : C1Along (normalGeo Smink sphS ellIn 0) ctlV₁ univ := by
    intro t _
    rw [ctlV₁_eq]
    show ContDiffAt ℝ 1 (rep (chartAt E4 (normalGeo Smink sphS ellIn 0 t))
      (normalGeo Smink sphS ellIn 0) (fun τ => ((1 - τ) + 3 / 11 * (2 * τ - τ ^ 2)) • _)) t
    rw [rep_E4]
    fun_prop
  have hV₂ : C1Along (normalGeo Smink sphS ellIn 0) ctlV₂ univ := by
    intro t _
    rw [ctlV₂_eq]
    show ContDiffAt ℝ 1 (rep (chartAt E4 (normalGeo Smink sphS ellIn 0 t))
      (normalGeo Smink sphS ellIn 0) (fun τ => (3 / 11 * (2 * τ - τ ^ 2)) • _)) t
    rw [rep_E4]
    fun_prop
  have hZ₁' : C1Along (normalGeo Smink sphS ellIn 0) Z₁ univ := by
    rw [← show normalDom Smink sphS ellIn 0 = univ from by
      rw [ellIn_eq']; exact (normal_ellE (-1)).1]
    exact hZ₁
  have hZ₂' : C1Along (normalGeo Smink sphS ellIn 0) Z₂ univ := by
    rw [← show normalDom Smink sphS ellIn 0 = univ from by
      rw [ellIn_eq']; exact (normal_ellE (-1)).1]
    exact hZ₂
  have hI := correctionRouteIndexNonpos Smink (normalGeo Smink sphS ellIn 0) univ
    ctlV₁ ctlV₂ Z₁ Z₂ 0 1 2 c₁ c₂ hγ (by norm_num) (by norm_num) (subset_univ _)
    hV₁ hV₂ hZ₁' hZ₂'
    (fun t ht => hnull t ⟨ht.1, le_trans ht.2 (by norm_num)⟩)
    (fun t ht => (hscr t ⟨ht.1, le_trans ht.2 (by norm_num)⟩).1)
    (fun t ht => (hscr t ⟨ht.1, le_trans ht.2 (by norm_num)⟩).2)
    hdens₁ hdens₂ hneg₁ hneg₂ hend
  have hsum : Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₁ 0 1 +
      Smink.indexForm (normalGeo Smink sphS ellIn 0) ctlV₂ 1 2 = 79 / 121 :=
    ctlBoundarySign.2.2.1
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **SG-36 combined root** (C1b targets together with the C1c impossibility of the correction
route). -/
def SG36MainRootC (S : LorentzSpacetimeC2 E X) : Prop :=
  SG36MainRoot S ∧ CorrectionImpossibility S ∧ CorrectionRouteIndexNonpos S

theorem sg36MainRootC (S : LorentzSpacetimeC2 E X) : SG36MainRootC S :=
  ⟨sg36MainRoot S, correctionImpossibility S, correctionRouteIndexNonpos S⟩

theorem sg36MainRootC_iff (S : LorentzSpacetimeC2 E X) :
    SG36MainRootC S ↔ SG36MainRoot S ∧ CorrectionImpossibility S ∧ CorrectionRouteIndexNonpos S :=
  Iff.rfl

end SG36Spec

end SingularityLab.Geometry
