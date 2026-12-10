import SingularityLab.Geometry.C2AlongDefs

/-!
# SG-21 (input construction): local phase flows of an actual `C²` metric — definitions

Transparent definitions only (no theorem about them is proved here).

* `LorentzMetricC2.phaseDom M = M.U ×ˢ univ` — the actual phase domain `W = U × E` of the spray
  `M.geodesicField (x,v) = (v, −Γ x v v)` (SG-17, same constructed `Γ`).
* `LorentzMetricC2.IsC1PhaseFlow M t₀ ε V Φ` — records **only** the data of a local phase solution
  family on the common box `Ioo (t₀−ε) (t₀+ε) ×ˢ V`: `ε > 0`, `V` open in `W`, the initial value
  `Φ(t₀,z) = z`, values in `W`, the actual spray equation in time, and the common `C¹` regularity
  of the **full** phase map `(t,z) ↦ Φ(t,z)` (position and velocity, time and all initial data).
  It contains no variational equation, no derivative formula, no Jacobi statement and no
  uniqueness; it is never assumed as an input of the SG-21 existence targets (they assert `∃ Φ`).
* `initDeriv Φ t z = fderiv ℝ (fun q => Φ (t, q)) z` — the actual Fréchet derivative of the same
  `Φ` with respect to the initial data (`Y(t,z)` of the contract).
* `varPos Φ zc t`, `varVel Φ zc t` — the actual parameter derivatives at `s = 0` of the position /
  velocity of `s ↦ Φ(t, zc s)` (`W`, `Z` of the contract).
* For a charted `X`: `phaseCurve e Φ z t = e.symm (Φ (t, z)).1` (the actual `X`-valued curve of a
  chart phase flow), `phaseRead e' C q t = (e' (C q t), deriv (τ ↦ e' (C q τ)) t)` (the actual
  phase reading of a family of curves in the output chart `e'`), and
  `varField F t = vel (fun s => F s t) 0` (the actual parameter derivative of a two-parameter family
  `F s t`, read in the preferred chart at `F 0 t`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- The actual phase domain `W = U × E` of the spray. -/
def phaseDom : Set (E × E) := M.U ×ˢ (univ : Set E)

/-- **Local `C¹` phase solution family** of the actual spray on the common box
`Ioo (t₀−ε) (t₀+ε) ×ˢ V`: only the initial value, the values in `W`, the actual spray equation in
time and the common `C¹` regularity of the full phase map. -/
structure IsC1PhaseFlow (t₀ ε : ℝ) (V : Set (E × E)) (Φ : ℝ × (E × E) → E × E) : Prop where
  pos : 0 < ε
  isOpen : IsOpen V
  subset : V ⊆ M.phaseDom
  init : ∀ z ∈ V, Φ (t₀, z) = z
  mem : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), Φ (t, z) ∈ M.phaseDom
  ode : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
    HasDerivAt (fun τ => Φ (τ, z)) (M.geodesicField (Φ (t, z))) t
  c1 : ContDiffOn ℝ 1 Φ (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V)

end LorentzMetricC2

/-- The actual initial-value derivative `Y(t,z) = fderiv (q ↦ Φ(t,q)) z` of the same `Φ`. -/
noncomputable def initDeriv (Φ : ℝ × (E × E) → E × E) (t : ℝ) (z : E × E) :
    E × E →L[ℝ] E × E :=
  fderiv ℝ (fun q => Φ (t, q)) z

/-- Actual parameter derivative of the positions `s ↦ (Φ(t, zc s)).1` at `s = 0`. -/
noncomputable def varPos (Φ : ℝ × (E × E) → E × E) (zc : ℝ → E × E) (t : ℝ) : E :=
  deriv (fun s => (Φ (t, zc s)).1) 0

/-- Actual parameter derivative of the velocities `s ↦ (Φ(t, zc s)).2` at `s = 0`. -/
noncomputable def varVel (Φ : ℝ × (E × E) → E × E) (zc : ℝ → E × E) (t : ℝ) : E :=
  deriv (fun s => (Φ (t, zc s)).2) 0

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The actual `X`-valued curve of a chart phase flow: `t ↦ e.symm (Φ(t,z)).1`. -/
noncomputable def phaseCurve (e : OpenPartialHomeomorph X E) (Φ : ℝ × (E × E) → E × E)
    (z : E × E) (t : ℝ) : X :=
  e.symm (Φ (t, z)).1

/-- The actual phase reading in the output chart `e'` of a family of curves `C q`:
`(e'(C q t), (e' ∘ C q)'(t))`. -/
noncomputable def phaseRead {P : Type*} (e' : OpenPartialHomeomorph X E) (C : P → ℝ → X) (q : P)
    (t : ℝ) : E × E :=
  (e' (C q t), deriv (fun τ => e' (C q τ)) t)

/-- The actual variation field of a two-parameter family `F s t`: `J(t) = vel (s ↦ F s t) 0`. -/
noncomputable def varField (F : ℝ → ℝ → X) (t : ℝ) : E :=
  vel (fun s => F s t) 0

end SingularityLab.Geometry
