import SingularityLab.Geometry.C2TwoChartFieldDefs

/-!
# SG-21 (input construction): families of the SG-19 strict two-chart control — definitions

Transparent definitions only.  The space-time is the SG-19/20 object `TwoChart.S` (same `Carrier`,
`H`, atlas `{eMinus, ePlus}`, strict `C²` metric `−dt² + a(t)²dx² + dy² + dz²`, `a = 1 + |t|³`).
Physical coordinates are `H`; the `eMinus` reading is the physical one.

* `famT s t = H⁻¹(t e₀ + s e₁)`, `famN s t = H⁻¹(t(e₀+e₂) + s e₁)` — the timelike / null
  position-translation families (physical initial data `zT s = (s e₁, e₀)`, `zN s = (s e₁, e₀+e₂)`).
* `zV s = (0, e₀ + s e₁)` — the physical initial data of the velocity-change family; the family
  itself is **not** defined here: it is obtained from the general phase flow.
* `Bint t = ∫₀ᵗ a(u)⁻² du`.
* `famL s t = H⁻¹(t e₀ + s Bint(t) e₁)` — the linear candidate (negative control).

Nothing here states that any of these are geodesics, variations, Jacobi fields or flow values.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-- Timelike position-translation family `F_T(s,t) = H⁻¹(t e₀ + s e₁)`. -/
noncomputable def famT (s t : ℝ) : Carrier := H.symm (t • StrictC2.ev 0 + s • StrictC2.ev 1)

/-- Null position-translation family `F_N(s,t) = H⁻¹(t(e₀+e₂) + s e₁)`. -/
noncomputable def famN (s t : ℝ) : Carrier :=
  H.symm (t • (StrictC2.ev 0 + StrictC2.ev 2) + s • StrictC2.ev 1)

/-- Physical initial data of `famT`: `(s e₁, e₀)`. -/
noncomputable def zT (s : ℝ) : E4 × E4 := (s • StrictC2.ev 1, StrictC2.ev 0)

/-- Physical initial data of `famN`: `(s e₁, e₀ + e₂)`. -/
noncomputable def zN (s : ℝ) : E4 × E4 := (s • StrictC2.ev 1, StrictC2.ev 0 + StrictC2.ev 2)

/-- Physical initial data of the velocity-change family: `(0, e₀ + s e₁)`. -/
noncomputable def zV (s : ℝ) : E4 × E4 := (0, StrictC2.ev 0 + s • StrictC2.ev 1)

/-- `B(t) = ∫₀ᵗ a(u)⁻² du`. -/
noncomputable def Bint (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, (StrictC2.a u ^ 2)⁻¹

/-- The linear candidate `L(s,t) = H⁻¹(t e₀ + s B(t) e₁)` (negative control). -/
noncomputable def famL (s t : ℝ) : Carrier :=
  H.symm (t • StrictC2.ev 0 + (s * Bint t) • StrictC2.ev 1)

end TwoChart

end SingularityLab.Geometry
