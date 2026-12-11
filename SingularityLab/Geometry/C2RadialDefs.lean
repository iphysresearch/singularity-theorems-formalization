import SingularityLab.Geometry.C2CompactProp

/-!
# SG-23 input definitions: the actual radial family and its scalar functionals

Pure constructions only (contract §3–§5); no regularity, variation, Jacobi, energy or length
conclusion is stored in any definition.

* `C1Along γ V I`: at every `t ∈ I` the representative of `V` in the fixed preferred chart at
  `γ t` is `C¹` near `t` (actual continuous derivative); the raw preferred-chart function `V`
  itself is not required to be `C¹` across preferred-chart switches.
* `radialZeta e γ V t = (e (γ t), rep e γ V t)`: the initial phase in a fixed chart `e`.
* `radialVar γ V s t = S.maxGeo (γ t) (V t) 0 s` (SG-22 construction of the SG-19 maximal
  space-time geodesic), `radialDom γ V t = S.maxDom (γ t) (V t) 0`.
* `radialCurve γ V t = (s ↦ radialVar γ V s t)` (`s` direction, the would-be geodesics),
  `radialSlice γ V s = (t ↦ radialVar γ V s t)` (`t` direction, the comparison curves).
* `radialU γ V t s = vel (radialSlice γ V s) t` (actual `t` velocity), `radialW γ V t =
  vel (radialCurve γ V t)` (actual `s` velocity), `radialP γ V t = covDA (radialCurve γ V t)
  (radialU γ V t)` (`D_s U`).
* `energyDensity γ V s t = g(∂ₜF, ∂ₜF)` at `F(s,t)`, `indexDensity γ V t =
  g(D_tV, D_tV) − g(R(V,γ')γ', V)`, `indexForm γ V a b = ∫_a^b indexDensity`.
* `curveEnergyC2 σ a b = ½ ∫_a^b g(σ',σ')`, `properTimeC2 σ a b = ∫_a^b √(−g(σ',σ'))`.
* `timeVecC2 x` (the chart time field read in the preferred chart at `x`), `IsFutureVecC2 x v`
  (`g(T, v) < 0`), `IsFutureTimelikeC1On σ a b` (at every `t ∈ [a,b]`: continuous, preferred
  chart reading `C¹` near `t`, `g(σ',σ') < 0` and future-directed).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- `V` is `C¹` along `γ` on `I`: at every `t ∈ I` the representative in the fixed preferred
chart `chartAt E (γ t)` is `C¹` near `t`. -/
def C1Along (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 (rep (chartAt E (γ t)) γ V) t

/-- The initial phase of the radial family in a fixed chart `e`. -/
noncomputable def radialZeta (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E) (t : ℝ) :
    E × E :=
  (e (γ t), rep e γ V t)

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- (Construction) the actual radial variation `F(s,t) = maxGeo (γ t) (V t) 0 s`. -/
noncomputable def radialVar (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : X :=
  S.maxGeo (γ t) (V t) 0 s

/-- (Construction) the maximal domain of the radial geodesic from `γ t`. -/
noncomputable def radialDom (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Set ℝ :=
  S.maxDom (γ t) (V t) 0

/-- The `s`-curve `α_t = (s ↦ F(s,t))`. -/
noncomputable def radialCurve (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → X :=
  fun s => S.radialVar γ V s t

/-- The `t`-slice `F_s = (t ↦ F(s,t))` (comparison curve). -/
noncomputable def radialSlice (γ : ℝ → X) (V : ℝ → E) (s : ℝ) : ℝ → X :=
  fun t => S.radialVar γ V s t

/-- `U_t(s) = vel (t' ↦ F(s,t')) t`, the actual `t` derivative of the same family. -/
noncomputable def radialU (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  fun s => vel (S.radialSlice γ V s) t

/-- `W_t(s) = vel α_t s`, the actual `s` velocity. -/
noncomputable def radialW (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  vel (S.radialCurve γ V t)

/-- `P_t(s) = D_s U_t(s)` along `α_t`. -/
noncomputable def radialP (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ → E :=
  S.covDA (S.radialCurve γ V t) (S.radialU γ V t)

/-- `e(s,t) = g(∂ₜF, ∂ₜF)` at `F(s,t)` (velocity energy density of the slice `F_s`). -/
noncomputable def energyDensity (γ : ℝ → X) (V : ℝ → E) (s t : ℝ) : ℝ :=
  S.gA (S.radialSlice γ V s) (vel (S.radialSlice γ V s)) (vel (S.radialSlice γ V s)) t

/-- `q_V(t) = g(D_tV, D_tV) − g(R(V,γ')γ', V)`. -/
noncomputable def indexDensity (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : ℝ :=
  S.gA γ (S.covDA γ V) (S.covDA γ V) t - S.gA γ (S.riemA γ V (vel γ) (vel γ)) V t

/-- `I(V) = ∫_a^b q_V`. -/
noncomputable def indexForm (γ : ℝ → X) (V : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, S.indexDensity γ V t

/-- Normalized energy `½ ∫_a^b g(σ',σ')` of an actual curve. -/
noncomputable def curveEnergyC2 (σ : ℝ → X) (a b : ℝ) : ℝ :=
  (1 / 2) * ∫ t in a..b, S.gA σ (vel σ) (vel σ) t

/-- Proper time `∫_a^b √(−g(σ',σ'))` of an actual curve. -/
noncomputable def properTimeC2 (σ : ℝ → X) (a b : ℝ) : ℝ :=
  ∫ t in a..b, Real.sqrt (-(S.gA σ (vel σ) (vel σ) t))

/-- The chart time field read in the preferred chart at `x`. -/
noncomputable def timeVecC2 (x : X) : E :=
  S.timeField (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)

/-- Future-directed vector at `x` (preferred chart): `g(T, v) < 0`. -/
def IsFutureVecC2 (x : X) (v : E) : Prop :=
  (S.met x).g (chartAt E x x) (S.timeVecC2 x) v < 0

/-- `σ` is an actual `C¹` future-directed timelike curve on `[a,b]`. -/
def IsFutureTimelikeC1On (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun r => chartAt E (σ t) (σ r)) t ∧
    S.gA σ (vel σ) (vel σ) t < 0 ∧ S.IsFutureVecC2 (σ t) (vel σ t)

end LorentzSpacetimeC2

end SingularityLab.Geometry
