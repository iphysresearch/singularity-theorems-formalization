import SingularityLab.Geometry.StressTensor
import SingularityLab.Geometry.ClassicalFocusing

/-!
# SG-15 A: matter energy conditions, the Λ threshold and type-I eigenframes (transparent definitions)

This file contains **only definitions**; no theorem about them is stated here.

**Matter conditions** on an arbitrary space-time `S` with an independently given stress field `T`
(`StressTensorField`, never defined from the Ricci tensor).  Every reading is the preferred-chart
reading at `x : X` (the same convention as the geometric `RicciConvergence`, `NullRicciConvergence`):
`T.pref x = T(chartAt x)` at `chartAt x x`, `S.traceAt T x = tr_g T` (the actual metric trace
`tr (g⁻¹ ∘ T)` of `traceT`), `g = (S.met x).g (chartAt x x)`.
* `MatterNEC`: `T(k,k) ≥ 0` for every non-zero future null `k`.
* `MatterSEC`: `T(v,v) − (tr_g T / 2) g(v,v) ≥ 0` for every future timelike `v`.
* `MatterSECUnit`: `T(u,u) + tr_g T / 2 ≥ 0` for every future timelike unit `u` (`g(u,u) = −1`).
* `LambdaThreshold κ Λ`: `Λ ≤ κ (T(u,u) + tr_g T / 2)` for every future timelike unit `u`.
None of them mentions the Ricci tensor, the Einstein equation or any pressure.

**Type-I eigenframe data** (`TypeI.IsFrame G B b ρ p`): a basis `b : Module.Basis (Fin 4) ℝ E` with
`G(b₀,b₀) = −1`, `G(b₀,bᵢ) = 0`, `G(bᵢ,bⱼ) = δᵢⱼ` and `B(b₀,b₀) = ρ`, `B(b₀,bᵢ) = 0`,
`B(bᵢ,bⱼ) = pᵢ δᵢⱼ` (`i, j : Fin 3`, `bᵢ = b i.succ`).  It records only the readings of the two forms
on the basis; the metric trace, the quadratic forms and every energy/pressure statement are
proved later.  `TypeIFrame S T e he y` is such a basis at an arbitrary chart point of `S`, with `b₀`
future directed (`g(timeField, b₀) < 0`); `TypeIFrameAt S T x` is the preferred-chart instance.  A
frame is chosen **pointwise**; no continuity, smoothness or global parallelisation is assumed or
stored.  Not every Lorentz-symmetric form admits such a frame (Hawking–Ellis type I is a spectral
restriction); the general matter bridges of SG-15 do not assume one.

Right-hand sides of the dictionary (`TypeI.dCoef κ Λ ρ p = κ/2 (ρ + Σ pᵢ) − Λ`, the three pressure
criteria) and the pointwise cone predicates `TypeI.NullPos/CausalPos/TimelikePos` of a quadratic
function against a form `G` and a time-orientation vector `τ` are plain formulas.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap

/-! ### Algebraic type-I data and the right-hand sides of the dictionary -/

namespace TypeI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Type-I orthonormal eigenframe readings** of a form `B` against a form `G` in a basis `b`
(index `0` timelike, `i.succ` spatial for `i : Fin 3`). -/
structure IsFrame (G B : E →L[ℝ] E →L[ℝ] ℝ) (b : Module.Basis (Fin 4) ℝ E) (ρ : ℝ) (p : Fin 3 → ℝ) :
    Prop where
  g00 : G (b 0) (b 0) = -1
  g0i : ∀ i : Fin 3, G (b 0) (b i.succ) = 0
  gij : ∀ i j : Fin 3, G (b i.succ) (b j.succ) = if i = j then 1 else 0
  T00 : B (b 0) (b 0) = ρ
  T0i : ∀ i : Fin 3, B (b 0) (b i.succ) = 0
  Tij : ∀ i j : Fin 3, B (b i.succ) (b j.succ) = if i = j then p i else 0

/-- The vector `α b₀ + Σᵢ βᵢ bᵢ` with frame components `(α, β)`. -/
noncomputable def frameVec (b : Module.Basis (Fin 4) ℝ E) (α : ℝ) (β : Fin 3 → ℝ) : E :=
  α • b 0 + ∑ i : Fin 3, β i • b i.succ

/-- `D = κ/2 (ρ + Σ pᵢ) − Λ`. -/
noncomputable def dCoef (κ Λ ρ : ℝ) (p : Fin 3 → ℝ) : ℝ := κ / 2 * (ρ + ∑ i, p i) - Λ

/-- The null (HP (3.9)) pressure criterion `∀ i, ρ + pᵢ ≥ 0`. -/
def NullCriterion (ρ : ℝ) (p : Fin 3 → ℝ) : Prop := ∀ i : Fin 3, 0 ≤ ρ + p i

/-- The strong-energy pressure criterion `ρ + Σ pᵢ ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`. -/
def SECCriterion (ρ : ℝ) (p : Fin 3 → ℝ) : Prop := 0 ≤ ρ + ∑ i, p i ∧ ∀ i : Fin 3, 0 ≤ ρ + p i

/-- The causal Ricci (HP (3.7)/(3.8) with `Λ`) criterion `D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`. -/
def PressureCriterion (κ Λ ρ : ℝ) (p : Fin 3 → ℝ) : Prop :=
  0 ≤ dCoef κ Λ ρ p ∧ ∀ i : Fin 3, 0 ≤ ρ + p i

/-- `Q ≥ 0` on every non-zero `G`-null `k` with `G(τ,k) < 0`. -/
def NullPos (G : E →L[ℝ] E →L[ℝ] ℝ) (τ : E) (Q : E → ℝ) : Prop :=
  ∀ k : E, k ≠ 0 → G k k = 0 → G τ k < 0 → 0 ≤ Q k

/-- `Q ≥ 0` on every non-zero `G`-causal `v` with `G(τ,v) < 0`. -/
def CausalPos (G : E →L[ℝ] E →L[ℝ] ℝ) (τ : E) (Q : E → ℝ) : Prop :=
  ∀ v : E, v ≠ 0 → G v v ≤ 0 → G τ v < 0 → 0 ≤ Q v

/-- `Q ≥ 0` on every `G`-timelike `v` with `G(τ,v) < 0`. -/
def TimelikePos (G : E →L[ℝ] E →L[ℝ] ℝ) (τ : E) (Q : E → ℝ) : Prop :=
  ∀ v : E, G v v < 0 → G τ v < 0 → 0 ≤ Q v

end TypeI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace StressTensorField

/-- The stress form read in the preferred chart at `x`. -/
noncomputable def pref (T : StressTensorField (E := E) (X := X)) (x : X) : E →L[ℝ] E →L[ℝ] ℝ :=
  T.T (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

end StressTensorField

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X))

/-- The actual metric trace `tr_g T` at `x` (preferred chart). -/
noncomputable def traceAt (x : X) : ℝ :=
  S.traceT T (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

/-! ### Matter energy conditions and the Λ threshold -/

/-- Matter null energy condition at `x`. -/
def MatterNECAt (x : X) : Prop :=
  ∀ k : E, S.CCone x k → (S.met x).g (chartAt E x x) k k = 0 → 0 ≤ T.pref x k k

/-- **Matter null energy condition (NEC)**: `T(k,k) ≥ 0` for every non-zero future null `k`. -/
def MatterNEC : Prop := ∀ x : X, S.MatterNECAt T x

/-- Matter strong energy condition at `x` (all future timelike vectors). -/
def MatterSECAt (x : X) : Prop :=
  ∀ v : E, S.TCone x v →
    0 ≤ T.pref x v v - (S.traceAt T x / 2) * (S.met x).g (chartAt E x x) v v

/-- **Matter strong energy condition (SEC)**: `T(v,v) − (tr_g T/2) g(v,v) ≥ 0` for every future
timelike `v`. -/
def MatterSEC : Prop := ∀ x : X, S.MatterSECAt T x

/-- Unit form of the strong energy condition at `x`. -/
def MatterSECUnitAt (x : X) : Prop :=
  ∀ u : E, S.TCone x u → (S.met x).g (chartAt E x x) u u = -1 →
    0 ≤ T.pref x u u + S.traceAt T x / 2

/-- **Unit SEC**: `T(u,u) + tr_g T/2 ≥ 0` for every future timelike unit `u`. -/
def MatterSECUnit : Prop := ∀ x : X, S.MatterSECUnitAt T x

/-- The Λ threshold at `x`. -/
def LambdaThresholdAt (κ Λ : ℝ) (x : X) : Prop :=
  ∀ u : E, S.TCone x u → (S.met x).g (chartAt E x x) u u = -1 →
    Λ ≤ κ * (T.pref x u u + S.traceAt T x / 2)

/-- **Exact Λ threshold**: `Λ ≤ κ (T(u,u) + tr_g T/2)` for every future timelike unit `u`. -/
def LambdaThreshold (κ Λ : ℝ) : Prop := ∀ x : X, S.LambdaThresholdAt T κ Λ x

/-! ### Pointwise geometric conditions (preferred chart) -/

/-- Ricci convergence at the point `x`. -/
def RicciConvergenceAt (x : X) : Prop :=
  ∀ v : E, S.CCone x v → 0 ≤ (S.met x).ricci (chartAt E x x) v v

/-- Null Ricci convergence at the point `x`. -/
def NullRicciConvergenceAt (x : X) : Prop :=
  ∀ v : E, S.CCone x v → (S.met x).g (chartAt E x x) v v = 0 →
    0 ≤ (S.met x).ricci (chartAt E x x) v v

/-! ### Type-I eigenframes of `T` -/

/-- **A type-I eigenframe of `T` at a chart point** `(e, y)`: a basis of `E` that is
`g`-orthonormal (`b₀` timelike, future directed) and diagonalises `T` with energy density `ρ` and
principal pressures `pᵢ`.  Pointwise data only. -/
structure TypeIFrame (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E) where
  /-- the frame -/
  b : Module.Basis (Fin 4) ℝ E
  /-- energy density -/
  ρ : ℝ
  /-- principal pressures -/
  p : Fin 3 → ℝ
  /-- the orthonormality and eigen readings -/
  frame : TypeI.IsFrame ((S.metric e he).g y) (T.T e he y) b ρ p
  /-- `b₀` is future directed -/
  future : (S.metric e he).g y (S.timeField e he y) (b 0) < 0

/-- A type-I eigenframe of `T` at the point `x` (preferred chart). -/
abbrev TypeIFrameAt (x : X) : Type _ :=
  S.TypeIFrame T (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

end LorentzSpacetime

end SingularityLab.Geometry
