import SingularityLab.Geometry.C2Metric

/-!
# SG-18: `C³` local coordinate maps for a `C²` Lorentz metric — input and transparent objects

For an arbitrary `M : LorentzMetricC2 E` (finite-dimensional `E`, no dimension fixed) a
`M.ChartMapC3` has **only** the data

* an open set `V ⊆ E`,
* a map `φ : E → E`,
* `ContDiffOn ℝ 3 φ V` (exactly `C³`; no `C⁴`/`C^∞`),
* `φ y ∈ M.U` for `y ∈ V`,
* `fderiv ℝ φ y` invertible for every `y ∈ V` (pointwise; no global inverse, no injectivity).

No pulled-back metric, connection, curvature, geodesic transfer or regularity of any of these is a
field.  This file builds the **actual** pulled-back field `g'(y)(u,v) = g(φ y)(Dφ_y u, Dφ_y v)` and
proves the two facts needed to make it a `LorentzMetricC2 E` on `V` (its `C²` regularity, from
`g ∈ C²`, `φ ∈ C³` hence `Dφ ∈ C²`, and its Lorentz signature, from the same `g` and the pointwise
invertibility).  The transparent candidate `chris` for the pulled-back Christoffel map is defined
here; `C2Chart` **proves** that the Koszul connection of `pullback` equals it.

Only the generic algebra of the frozen layer (`IsLorentzian`, `fderiv_apply₂`) and the SG-17
`C²` layer are used; nothing here mentions the frozen smooth `LorentzMetric`.  The bilinear helper
`pullForm` is re-stated (same formula as the frozen `LorentzMetric.ChartMap.pullForm`) so that the
core does not import the smooth chart-change module.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

/-- A `C³` local coordinate map into the domain of the `C²` metric `M`.  Only the open domain,
the map, its `C³` regularity on the domain, the inclusion of the image, and the pointwise
invertibility of the derivative are data. -/
structure ChartMapC3 (M : LorentzMetricC2 E) where
  /-- the domain of the new coordinates -/
  V : Set E
  isOpen_V : IsOpen V
  /-- the coordinate map -/
  φ : E → E
  /-- exactly `C³` regularity on `V` -/
  c3 : ContDiffOn ℝ 3 φ V
  maps : ∀ y ∈ V, φ y ∈ M.U
  invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible

namespace ChartMapC3

/-- Pulled-back bilinear form `B(Lu, Lv)` (pure algebra). -/
noncomputable def pullForm (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip L) ∘L B ∘L L

@[simp] theorem pullForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) (u v : E) :
    pullForm B L u v = B (L u) (L v) := rfl

theorem isLorentzian_pullForm {B : E →L[ℝ] E →L[ℝ] ℝ} {L : E →L[ℝ] E} (hB : IsLorentzian B)
    (hL : L.IsInvertible) : IsLorentzian (pullForm B L) := by
  obtain ⟨e₀, he₀, hpos⟩ := hB.2
  refine ⟨fun u v => by simp [hB.symm], L.inverse e₀, ?_, fun w hw hw0 => ?_⟩
  · simp [hL.self_apply_inverse, he₀]
  · simp only [pullForm_apply, hL.self_apply_inverse] at hw ⊢
    exact hpos _ hw fun h => hw0 (hL.injective (by rw [h, map_zero]))

variable {M : LorentzMetricC2 E} (C : M.ChartMapC3) {y : E}

theorem contDiffAt_φ (hy : y ∈ C.V) : ContDiffAt ℝ 3 C.φ y :=
  C.c3.contDiffAt (C.isOpen_V.mem_nhds hy)

theorem differentiableAt_φ (hy : y ∈ C.V) : DifferentiableAt ℝ C.φ y :=
  (C.contDiffAt_φ hy).differentiableAt (by norm_num)

/-- `Dφ` is `C²` near every point of `V`. -/
theorem contDiffAt_fderiv (hy : y ∈ C.V) : ContDiffAt ℝ 2 (fderiv ℝ C.φ) y :=
  (C.contDiffAt_φ hy).fderiv_right (by norm_num)

theorem contDiffOn_fderiv : ContDiffOn ℝ 2 (fderiv ℝ C.φ) C.V :=
  C.c3.fderiv_of_isOpen C.isOpen_V (by norm_num)

theorem differentiableAt_fderiv (hy : y ∈ C.V) : DifferentiableAt ℝ (fderiv ℝ C.φ) y :=
  (C.contDiffAt_fderiv hy).differentiableAt (by norm_num)

/-- `D²φ` is `C¹` near every point of `V`. -/
theorem contDiffAt_fderiv_fderiv (hy : y ∈ C.V) :
    ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ C.φ)) y :=
  (C.contDiffAt_fderiv hy).fderiv_right (by norm_num)

theorem differentiableAt_fderiv_fderiv (hy : y ∈ C.V) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ C.φ)) y :=
  (C.contDiffAt_fderiv_fderiv hy).differentiableAt (by norm_num)

theorem Dφ_injective (hy : y ∈ C.V) : Function.Injective (fderiv ℝ C.φ y) :=
  (C.invertible y hy).injective

/-- `D²φ` is symmetric (`φ ∈ C³ ⊆ C²`). -/
theorem D2φ_symm (hy : y ∈ C.V) (u v : E) :
    fderiv ℝ (fderiv ℝ C.φ) y u v = fderiv ℝ (fderiv ℝ C.φ) y v u :=
  (C.contDiffAt_φ hy).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_num) u v

/-- `D³φ` is symmetric in its first two slots (`Dφ ∈ C²`); no fourth derivative is used. -/
theorem D3φ_symm (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ C.φ)) y v u w := by
  rw [(C.contDiffAt_fderiv hy).isSymmSndFDerivAt (by simp) u v]

/-- The actual pulled-back field is `C²` near every point of `V` (`g ∈ C²`, `Dφ ∈ C²`). -/
theorem contDiffAt_pullForm (hy : y ∈ C.V) :
    ContDiffAt ℝ 2 (fun z => pullForm (M.g (C.φ z)) (fderiv ℝ C.φ z)) y := by
  have hL := C.contDiffAt_fderiv hy
  have hg : ContDiffAt ℝ 2 (fun z => M.g (C.φ z)) y :=
    (M.contDiffAt_g (C.maps y hy)).comp y ((C.contDiffAt_φ hy).of_le (by norm_num))
  have h1 : ContDiffAt ℝ 2 (fun z => (compL ℝ E E ℝ).flip (fderiv ℝ C.φ z)) y := by
    have hc : ContDiff ℝ 2 ((compL ℝ E E ℝ).flip) := ContinuousLinearMap.contDiff _
    exact hc.contDiffAt.comp y hL
  exact (h1.clm_comp hg).clm_comp hL

/-- The actual pulled-back field is `C²` on `V`. -/
theorem contDiffOn_pullForm :
    ContDiffOn ℝ 2 (fun z => pullForm (M.g (C.φ z)) (fderiv ℝ C.φ z)) C.V :=
  fun _ hy => (C.contDiffAt_pullForm hy).contDiffWithinAt

/-- **The pulled-back `C²` Lorentz metric** `g'(y)(u,v) = g(φ y)(Dφ_y u, Dφ_y v)` on `U' = V`. -/
noncomputable def pullback : LorentzMetricC2 E where
  U := C.V
  isOpen_U := C.isOpen_V
  g := fun y => pullForm (M.g (C.φ y)) (fderiv ℝ C.φ y)
  c2 := C.contDiffOn_pullForm
  lorentz := fun y hy => isLorentzian_pullForm (M.lorentz _ (C.maps y hy)) (C.invertible y hy)

theorem pullback_U : C.pullback.U = C.V := rfl

@[simp] theorem pullback_g (y u v : E) :
    C.pullback.g y u v = M.g (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := rfl

variable [FiniteDimensional ℝ E]

/-- Transparent candidate `Dφ⁻¹ (D²φ(u,v) + Γ(φ y)(Dφ u, Dφ v))` for the pulled-back Christoffel
map (proved equal to the constructed one in `C2Chart.Γ_pullback`). -/
noncomputable def chris (y : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E E E (fderiv ℝ C.φ y).inverse ∘L
    (fderiv ℝ (fderiv ℝ C.φ) y + (M.Γ (C.φ y)).bilinearComp (fderiv ℝ C.φ y) (fderiv ℝ C.φ y))

theorem chris_apply (y u v : E) :
    C.chris y u v = (fderiv ℝ C.φ y).inverse
      (fderiv ℝ (fderiv ℝ C.φ) y u v + M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v)) := by
  simp [chris]

end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry
