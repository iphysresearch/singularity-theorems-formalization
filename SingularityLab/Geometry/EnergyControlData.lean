import SingularityLab.Geometry.EnergyConditions
import SingularityLab.Geometry.MatterControls
import SingularityLab.Geometry.CosmicFlrwControls

/-!
# SG-15 B: control data (transparent definitions)

Only the objects used by the SG-15 controls; the theorems about them are in `EnergyControls`.
The proofs inside the definitions are the structure fields only (symmetry, chart compatibility,
the frame readings and the future direction of `b₀`).

* `StressTensorField.zero`: the zero stress field on an arbitrary atlas (compatibility: the
  pullback of `0` is `0`).  Used with the actual `a = exp` cosmic-time FLRW space-time of SG-14.
* `TypeI.diagE4 c = Σ_a c_a dxᵃ ⊗ dxᵃ` on `E4`; `TypeI.stressA = diag(1,−1,−1,−1)`,
  `TypeI.stressB = diag(0,−1,1,1)` (pointwise pressure counter-forms on the vector space of the
  Minkowski form `η`; **no** Einstein equation, trapping or Hawking–Penrose hypothesis is claimed
  for them).  `TypeI.constStress B hB`: the constant stress field `B` in the single chart of `E4`,
  `TypeI.stressAT`, `TypeI.stressBT` the two counter-forms as stress fields on the actual Minkowski
  space-time.
* `minkowskiFrame x`: the standard basis as a type-I eigenframe of the old independent
  `minkowskiT = η` at `x`, energy density `ρ = −1`, pressures `pᵢ = 1`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Set
open Minkowski (E4 ev eta)

namespace StressTensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **The zero stress field** in every atlas chart. -/
noncomputable def zero : StressTensorField (E := E) (X := X) where
  T := fun _ _ _ => 0
  symm := fun _ _ _ _ _ => rfl
  compat := fun _ _ _ _ _ _ => by
    ext u v
    simp [LorentzMetric.ChartMap.pullForm_apply]

end StressTensorField

namespace TypeI

/-- `diagE4 c (u, v) = Σ_a c_a u_a v_a`. -/
noncomputable def diagE4 (c : Fin 4 → ℝ) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ a, c a • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj a)
    (ContinuousLinearMap.proj a)

theorem diagE4_apply (c : Fin 4 → ℝ) (u v : E4) :
    diagE4 c u v = c 0 * (u 0 * v 0) + c 1 * (u 1 * v 1) + c 2 * (u 2 * v 2) +
      c 3 * (u 3 * v 3) := by
  simp [diagE4, Fin.sum_univ_four]

theorem diagE4_symm (c : Fin 4 → ℝ) : IsSymmForm (diagE4 c) := fun u v => by
  rw [diagE4_apply, diagE4_apply]; ring

/-- `diag(1, −1, −1, −1)`: `ρ = 1`, `pᵢ = −1`. -/
noncomputable def stressA : E4 →L[ℝ] E4 →L[ℝ] ℝ := diagE4 ![1, -1, -1, -1]

/-- `diag(0, −1, 1, 1)`: `ρ = 0`, `p = (−1, 1, 1)`. -/
noncomputable def stressB : E4 →L[ℝ] E4 →L[ℝ] ℝ := diagE4 ![0, -1, 1, 1]

/-- The constant stress field `B` in the single global chart of `E4`. -/
noncomputable def constStress (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) (hB : IsSymmForm B) :
    StressTensorField (E := E4) (X := E4) where
  T := fun _ _ _ => B
  symm := fun _ _ _ u v => hB u v
  compat := fun e e' he he' y _ => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    obtain rfl := chartedSpaceSelf_atlas.1 he'
    have h : (transition (OpenPartialHomeomorph.refl E4) (OpenPartialHomeomorph.refl E4) :
        E4 → E4) = id := by
      ext z; simp [transition]
    rw [h, fderiv_id]
    ext u v
    simp [LorentzMetric.ChartMap.pullForm_apply]

/-- `stressA` as a stress field on the actual Minkowski space-time. -/
noncomputable def stressAT : StressTensorField (E := E4) (X := E4) :=
  constStress stressA (diagE4_symm _)

/-- `stressB` as a stress field on the actual Minkowski space-time. -/
noncomputable def stressBT : StressTensorField (E := E4) (X := E4) :=
  constStress stressB (diagE4_symm _)

end TypeI

/-- **The standard basis is a type-I eigenframe of `minkowskiT = η`** at every point:
`ρ = T(e₀,e₀) = −1`, `pᵢ = 1`, `e₀` future directed. -/
noncomputable def minkowskiFrame (x : E4) :
    minkowskiSpacetime.TypeIFrameAt minkowskiT x where
  b := Pi.basisFun ℝ (Fin 4)
  ρ := -1
  p := fun _ => 1
  frame := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
        | (intro i j; fin_cases i <;> fin_cases j <;>
            simp [minkowskiSpacetime, minkowskiT, Minkowski.minkowski, Minkowski.eta_apply])
        | (intro i; fin_cases i <;>
            simp [minkowskiSpacetime, minkowskiT, Minkowski.minkowski, Minkowski.eta_apply])
        | simp [minkowskiSpacetime, minkowskiT, Minkowski.minkowski, Minkowski.eta_apply]
  future := by
    simp [minkowskiSpacetime, Minkowski.minkowski, Minkowski.eta_apply, Minkowski.ev]

end SingularityLab.Geometry
