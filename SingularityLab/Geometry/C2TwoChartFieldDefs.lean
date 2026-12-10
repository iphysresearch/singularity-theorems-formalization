import SingularityLab.Geometry.C2TwoChartDefs
import SingularityLab.Geometry.C2AlongDefs

/-!
# SG-20 (input construction): physical fields of the SG-19 strict two-chart control — definitions

Transparent definitions only.  The space-time is the SG-19 object `TwoChart.S` (same `Carrier`,
`H`, atlas `{eMinus, ePlus}`, strict `C²` metric `−dt² + a(t)²dx² + dy² + dz²`, `a = 1 + |t|³`).

* `toPref p w` — the preferred-chart reading of the **physical** (`H`-coordinate) vector `w` at the
  point `p`: the inverse of the actual derivative of the physical coordinates `phys (chartAt p)` at
  `chartAt p p`.  In `eMinus` this is `w`; in `ePlus` it is the actual `DP` image of `w` (so the
  two chart readings of one physical vector differ; they are never identified componentwise).
* `physField γ w` — a physical field along `γ`, read in preferred charts.
* `gammaN s = H⁻¹(s(e₀+e₂))` — the null control curve (same carrier/charts as SG-19 `gamma`).
* Timelike control (along `gamma`): physical screen `tPhys = (e₁/a(s), e₂, e₃)`, its preferred
  reading `tFrame`, the field `tJ` (physical `e₁`) and the column family `tJcol = (e₁, e₂, e₃)`.
* Null control (along `gammaN`): screen `nPhys = (e₁/a(s), e₃)`, `nFrame`, auxiliary null
  `nAux` (physical `(e₀−e₂)/2`), the field `nJ` (physical `e₁`) and `nJcol = (e₁, e₃)`.

Nothing here states that these are parallel, Jacobi, frames, or computes any matrix.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

/-- Preferred-chart reading of the physical vector `w` at `p`. -/
noncomputable def toPref (p : Carrier) (w : E4) : E4 :=
  (fderiv ℝ (phys (chartAt E4 p)) (chartAt E4 p p)).inverse w

/-- A physical field `w` along `γ`, read in preferred charts. -/
noncomputable def physField (γ : ℝ → Carrier) (w : ℝ → E4) (t : ℝ) : E4 := toPref (γ t) (w t)

/-- The null control curve `γ_N(s) = H⁻¹(s(e₀+e₂))`. -/
noncomputable def gammaN (s : ℝ) : Carrier := H.symm (s • (StrictC2.ev 0 + StrictC2.ev 2))

/-- Physical timelike screen `(e₁/a(s), e₂, e₃)` along `gamma`. -/
noncomputable def tPhys (i : Fin 3) (s : ℝ) : E4 :=
  ![(StrictC2.a s)⁻¹ • StrictC2.ev 1, StrictC2.ev 2, StrictC2.ev 3] i

/-- The timelike control screen read in preferred charts. -/
noncomputable def tFrame (i : Fin 3) : ℝ → E4 := physField gamma (tPhys i)

/-- The timelike control field: physical `e₁` along `gamma`. -/
noncomputable def tJ : ℝ → E4 := physField gamma (fun _ => StrictC2.ev 1)

/-- The timelike control column family: physical `e₁, e₂, e₃` along `gamma`. -/
noncomputable def tJcol (j : Fin 3) : ℝ → E4 :=
  physField gamma (fun _ => ![StrictC2.ev 1, StrictC2.ev 2, StrictC2.ev 3] j)

/-- Physical null screen `(e₁/a(s), e₃)` along `gammaN`. -/
noncomputable def nPhys (i : Fin 2) (s : ℝ) : E4 :=
  ![(StrictC2.a s)⁻¹ • StrictC2.ev 1, StrictC2.ev 3] i

/-- The null control screen read in preferred charts. -/
noncomputable def nFrame (i : Fin 2) : ℝ → E4 := physField gammaN (nPhys i)

/-- The auxiliary null field: physical `(e₀ − e₂)/2` along `gammaN`. -/
noncomputable def nAux : ℝ → E4 :=
  physField gammaN (fun _ => (1 / 2 : ℝ) • (StrictC2.ev 0 - StrictC2.ev 2))

/-- The null control field: physical `e₁` along `gammaN`. -/
noncomputable def nJ : ℝ → E4 := physField gammaN (fun _ => StrictC2.ev 1)

/-- The null control column family: physical `e₁, e₃` along `gammaN`. -/
noncomputable def nJcol (j : Fin 2) : ℝ → E4 :=
  physField gammaN (fun _ => ![StrictC2.ev 1, StrictC2.ev 3] j)

end TwoChart

end SingularityLab.Geometry
