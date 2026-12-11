import Mathlib
import Definitions.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)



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



end LorentzSpacetimeC2

end SingularityLab.Geometry
