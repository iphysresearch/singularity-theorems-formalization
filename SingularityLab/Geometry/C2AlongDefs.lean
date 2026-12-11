import SingularityLab.Geometry.C2SpacetimeDefs

/-!
# SG-20 (input construction): geometry along curves of an actual `C²` space-time — definitions

Transparent definitions only (no theorem about them is proved here).

* `LorentzMetricC2.IsJacobiField` — the coordinate Jacobi equation of one actual `C²` chart metric
  (`D_t²J + R(J,γ')γ' = 0` with the constructed `Γ` and `riem`).
* `AlongDiffAt γ V t` — **metric-independent** regularity of a field along `γ`: the representative
  of `V` in the fixed chart `chartAt E (γ t)` (frozen at the base parameter, read at nearby
  parameters through the actual transition derivatives `rep`) is differentiable at `t`.
* For `S : LorentzSpacetimeC2 E X`:
  `covDA` (covariant derivative along `γ`: the base-point chart `c = chartAt E (γ t)` is frozen and
  the actual chart-`c` representative is differentiated at `t`, plus `Γ_c(c γ t)((c∘γ)'(t), V t)`;
  the switching preferred readings are never differentiated directly), `riemA`, `ricA`,
  `CovDiff2At` (twice covariantly differentiable: `AlongDiffAt` of `V` and of `covDA V`),
  `ParallelAt`/`IsParallelAlong` (`D_tV = 0`), `JacobiAt`/`IsJacobiAlong`
  (`D_t²J + R(J,γ')γ' = 0`), the parallel frame predicates `IsTimelikeFrameAlong`,
  `IsNullFrameAlong`, and the matrices `jacobiMatA` (`A_ij = g(e_i,J_j)`), `jacobiMatA'`
  (`P_ij = g(e_i,D_tJ_j)`), `tidalA` (`K_ij = g(e_i,R(e_j,γ')γ')`).

These are predicates/objects about fields; they are **not** fields of the space-time structure.
No solution, frame, curvature identity, matrix equation or initial-value dependence is assumed.
Reused frozen metric-independent tools: `rep`, `vel` (`Geometry/Along`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)

/-- Jacobi fields of an actual `C²` chart metric along a chart curve `γ` on `I`. -/
def IsJacobiField (γ J : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ (M.covD γ J) t ∧
    M.covD γ (M.covD γ J) t + M.riem (γ t) (J t) (deriv γ t) (deriv γ t) = 0

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Metric-independent regularity of a field along `γ` at `t`: its representative in the fixed
chart `chartAt E (γ t)` is differentiable at `t`. -/
def AlongDiffAt (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (rep (chartAt E (γ t)) γ V) t

namespace LorentzSpacetimeC2

variable [T2Space X] [SecondCountableTopology X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- **Covariant derivative along `γ`** (base-point chart frozen): with `c = chartAt E (γ t)`,
`D_tV(t) = (rep c γ V)'(t) + Γ_c(c(γ t))((c∘γ)'(t), V t)`. -/
noncomputable def covDA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).covD (fun s => chartAt E (γ t) (γ s)) (rep (chartAt E (γ t)) γ V) t

/-- Curvature along `γ`: `R(U,V)W` at `γ t` (preferred chart). -/
noncomputable def riemA (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ) : E :=
  (S.met (γ t)).riem (chartAt E (γ t) (γ t)) (U t) (V t) (W t)

/-- `Ric(γ',γ')` along `γ` (preferred chart). -/
noncomputable def ricA (γ : ℝ → X) (t : ℝ) : ℝ :=
  (S.met (γ t)).ricci (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t)

/-- Twice covariantly differentiable along `γ` at `t` (fixed-chart regularity only). -/
def CovDiff2At (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  AlongDiffAt γ V t ∧ AlongDiffAt γ (S.covDA γ V) t

/-- `V` is parallel along `γ` at `t`: fixed-chart differentiable and `D_tV = 0`. -/
def ParallelAt (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : Prop :=
  AlongDiffAt γ V t ∧ S.covDA γ V t = 0

/-- `V` is parallel along `γ` on `I`. -/
def IsParallelAlong (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.ParallelAt γ V t

/-- `J` satisfies the Jacobi equation `D_t²J + R(J,γ')γ' = 0` at `t`. -/
def JacobiAt (γ : ℝ → X) (J : ℝ → E) (t : ℝ) : Prop :=
  S.CovDiff2At γ J t ∧ S.covDA γ (S.covDA γ J) t + S.riemA γ J (vel γ) (vel γ) t = 0

/-- `J` is a Jacobi field along `γ` on `I`. -/
def IsJacobiAlong (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ) : Prop := ∀ t ∈ I, S.JacobiAt γ J t

variable {d : ℕ}

/-- **Timelike parallel orthonormal frame** along a space-time geodesic. -/
structure IsTimelikeFrameAlong (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  unit : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = -1
  perp : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0

/-- **Null parallel frame** `(k = γ', l, e)` along a space-time geodesic (screen `e`). -/
structure IsNullFrameAlong (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ) : Prop where
  geod : S.IsSpacetimeGeodesic γ I
  parallel_l : S.IsParallelAlong γ l I
  parallel : ∀ i, S.IsParallelAlong γ (e i) I
  null : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0
  null_l : ∀ t ∈ I, S.gA γ l l t = 0
  cross : ∀ t ∈ I, S.gA γ (vel γ) l t = -1
  perp_k : ∀ t ∈ I, ∀ i, S.gA γ (vel γ) (e i) t = 0
  perp_l : ∀ t ∈ I, ∀ i, S.gA γ l (e i) t = 0
  orthonormal : ∀ t ∈ I, ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0

/-- `A_ij = g(e_i, J_j)` along `γ`. -/
noncomputable def jacobiMatA (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (J j) t

/-- `P_ij = g(e_i, D_tJ_j)` along `γ`. -/
noncomputable def jacobiMatA' (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.covDA γ (J j)) t

/-- Full tidal matrix `K_ij = g(e_i, R(e_j,γ')γ')` along `γ` (same metric/connection/curvature). -/
noncomputable def tidalA (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j => S.gA γ (e i) (S.riemA γ (e j) (vel γ) (vel γ)) t

end LorentzSpacetimeC2

end SingularityLab.Geometry
