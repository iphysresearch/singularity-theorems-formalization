import SingularityLab.Geometry.C2AlongDefs
import SingularityLab.Geometry.C2TwoChartFieldDefs
import SingularityLab.Geometry.C2SpacetimeBridgeDefs
import SingularityLab.Geometry.AlongFrame
import SingularityLab.MatrixODE.Riccati

/-!
# SG-20 C1: the complete expected targets as transparent named propositions

Written and type-checked **before** any SG-20 main proof (contract §6).  Every target is a plain
`Prop` built only from the actual inputs/constructions (`LorentzSpacetimeC2`, its chart metrics,
`rep`, `vel`, `gA`, `IsSpacetimeGeodesic`, the SG-20 input definitions `covDA`/`riemA`/`ricA`,
`AlongDiffAt`, `ParallelAt`/`IsParallelAlong`, `JacobiAt`/`IsJacobiAlong`, the frame predicates and
matrices of `C2AlongDefs`, the coordinate `LorentzMetricC2.IsJacobiField`, the one-way lowering
`LorentzSpacetime.toC2`, the SG-19 two-chart object `TwoChart.S` with the physical fields of
`C2TwoChartFieldDefs`), the existing matrix-ODE vocabulary (`MatrixODE.HasMDerivAt`,
`MatrixODE.wronskian`) and ordinary mathematics.  No target refers to a not-yet-existing theorem,
and nothing here is a proof: no `sorry`, `axiom`, `True` placeholder or "result" field.  The final
expected harness (`audit/SG20Expected.lean`) must prove each proposition below, exactly as stated,
by the production theorems.

* §4.1 `CurvatureAlgebra`, `JacobiSystem` (any `C²` chart metric); `ChartDictionary`, `AlongGerm`.
* §4.2 `ParallelTransport`.  §4.3 `JacobiIVP`.
* §4.4 `TimelikeFrame`, `NullFrame`, `TidalTimelike`, `TidalNull`, `MatrixInitTimelike`,
  `MatrixInitNull`, `PointSource`.
* §4.5 `OldBridge`.
* §5 controls on `TwoChart.S`: `ControlTimelike`, `ControlNull`, `NegativeTrace`,
  `NegativeVelocity`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG20Spec

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### §4 general targets -/

section General

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §4.1 curvature algebra of the actual `C²` Riemann tensor (only `Dg`, `D²g`, `Γ`, `DΓ`):
antisymmetry, first Bianchi identity, metric antisymmetry and pair symmetry. -/
def CurvatureAlgebra : Prop :=
  ∀ (M : LorentzMetricC2 E) (x : E), x ∈ M.U → ∀ u v w z : E,
    M.riem x u v w = -M.riem x v u w ∧
    M.riem x u v w + M.riem x v w u + M.riem x w u v = 0 ∧
    M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 ∧
    M.g x (M.riem x u v w) z = M.g x (M.riem x w z u) v

/-- §4.3 (chart level) the true first-order linear Jacobi system of one actual `C²` chart metric
along a chart geodesic: continuous coefficients built from the same `Γ`, `riem`; a Jacobi field
solves it with `P = covD J`; conversely any solution `(J, P)` on an open subset has `covD J = P` and
`J` is a Jacobi field. -/
def JacobiSystem : Prop :=
  ∀ (M : LorentzMetricC2 E) (c : ℝ → E) (I : Set ℝ), M.IsGeodesic c I →
    (∀ q : E × E, ContinuousOn (fun t => (q.2 - M.Γ (c t) (deriv c t) q.1,
      -M.riem (c t) q.1 (deriv c t) (deriv c t) - M.Γ (c t) (deriv c t) q.2)) I) ∧
    (∀ (K : Set ℝ) (J : ℝ → E), K ⊆ I → M.IsJacobiField c J K → ∀ t ∈ K,
      HasDerivAt J (M.covD c J t - M.Γ (c t) (deriv c t) (J t)) t ∧
      HasDerivAt (M.covD c J) (-M.riem (c t) (J t) (deriv c t) (deriv c t) -
        M.Γ (c t) (deriv c t) (M.covD c J t)) t) ∧
    (∀ (K : Set ℝ) (J P : ℝ → E), IsOpen K → K ⊆ I →
      (∀ t ∈ K, HasDerivAt J (P t - M.Γ (c t) (deriv c t) (J t)) t ∧
        HasDerivAt P (-M.riem (c t) (J t) (deriv c t) (deriv c t) -
          M.Γ (c t) (deriv c t) (P t)) t) →
      (∀ t ∈ K, M.covD c J t = P t) ∧ M.IsJacobiField c J K)

variable {E}
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §4.1 chart dictionary along any space-time geodesic, in **every** atlas chart `e ∋ γ t`:
pairing, curvature, Ricci, covariant derivative, fixed-chart differentiability, parallel and Jacobi
predicates are the actual chart-`e` objects of the chart representatives. -/
def ChartDictionary (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    (∀ t ∈ I, ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), γ t ∈ e.source →
      (∀ V W : ℝ → E, S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t)) ∧
      (∀ U V W : ℝ → E, rep e γ (S.riemA γ U V W) t =
        (S.metric e he).riem (e (γ t)) (rep e γ U t) (rep e γ V t) (rep e γ W t)) ∧
      S.ricA γ t = (S.metric e he).ricci (e (γ t)) (deriv (fun s => e (γ s)) t)
        (deriv (fun s => e (γ s)) t) ∧
      (∀ V : ℝ → E, AlongDiffAt γ V t ↔ DifferentiableAt ℝ (rep e γ V) t) ∧
      (∀ V : ℝ → E, AlongDiffAt γ V t →
        rep e γ (S.covDA γ V) t = (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t) ∧
      (∀ V : ℝ → E, S.ParallelAt γ V t ↔ HasDerivAt (rep e γ V)
        (-(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t) (rep e γ V t)) t)) ∧
    (∀ (K : Set ℝ) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (J : ℝ → E), IsOpen K →
      K ⊆ I → (∀ s ∈ K, γ s ∈ e.source) →
      (S.IsJacobiAlong γ J K ↔ (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) K))

/-- §4.1 germ, restriction and linearity of the covariant derivative and of the predicates. -/
def AlongGerm (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (γ : ℝ → X) (V W : ℝ → E) (t : ℝ), V =ᶠ[𝓝 t] W →
    S.covDA γ V t = S.covDA γ W t ∧ (S.ParallelAt γ V t ↔ S.ParallelAt γ W t) ∧
      (S.JacobiAt γ V t ↔ S.JacobiAt γ W t)) ∧
  (∀ (γ : ℝ → X) (V W : ℝ → E) (c t : ℝ), AlongDiffAt γ V t → AlongDiffAt γ W t →
    S.covDA γ (V + W) t = S.covDA γ V t + S.covDA γ W t ∧
      S.covDA γ (c • V) t = c • S.covDA γ V t) ∧
  (∀ (γ : ℝ → X) (V : ℝ → E) (I K : Set ℝ), K ⊆ I →
    (S.IsParallelAlong γ V I → S.IsParallelAlong γ V K) ∧
      (S.IsJacobiAlong γ V I → S.IsJacobiAlong γ V K))

/-- §4.2 parallel transport on the **whole** parameter set: existence for any initial vector at
any `t₀ ∈ I` (preferred-chart reading), uniqueness on `I`, linearity, constant pairing, and the
actual velocity is parallel. -/
def ParallelTransport (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    (∀ t₀ ∈ I, ∀ v : E, ∃ V : ℝ → E, S.IsParallelAlong γ V I ∧ V t₀ = v) ∧
    (∀ (V W : ℝ → E) (t₀ : ℝ), t₀ ∈ I → S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
      V t₀ = W t₀ → EqOn V W I) ∧
    (∀ (V W : ℝ → E) (c : ℝ), S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
      S.IsParallelAlong γ (V + W) I ∧ S.IsParallelAlong γ (c • V) I) ∧
    (∀ V W : ℝ → E, S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
      ∀ s ∈ I, ∀ t ∈ I, S.gA γ V W s = S.gA γ V W t) ∧
    S.IsParallelAlong γ (vel γ) I

/-- §4.3 the Jacobi initial-value problem on the **whole** parameter set: existence for any data
`(J(t₀), D_tJ(t₀))`, uniqueness of `J` and `D_tJ` on `I`, linearity. -/
def JacobiIVP (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    (∀ t₀ ∈ I, ∀ j p : E, ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p) ∧
    (∀ (J₁ J₂ : ℝ → E) (t₀ : ℝ), t₀ ∈ I → S.IsJacobiAlong γ J₁ I → S.IsJacobiAlong γ J₂ I →
      J₁ t₀ = J₂ t₀ → S.covDA γ J₁ t₀ = S.covDA γ J₂ t₀ →
      EqOn J₁ J₂ I ∧ EqOn (S.covDA γ J₁) (S.covDA γ J₂) I) ∧
    (∀ (ι : Type) (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E),
      (∀ j ∈ s, S.IsJacobiAlong γ (J j) I) →
      S.IsJacobiAlong γ (fun τ => ∑ j ∈ s, c j • J j τ) I ∧
        ∀ t ∈ I, S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t)

/-- §4.4 timelike parallel orthonormal frames (`finrank E = d + 1`): an initial orthonormal frame
of `γ'(t₀)⊥` exists from the Lorentz signature, and every such initial frame is transported to a
parallel frame on the whole `I`. -/
def TimelikeFrame (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
    ∀ t₀ ∈ I, S.gA γ (vel γ) (vel γ) t₀ = -1 →
      (∃ e₀ : Fin d → E,
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
        ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) = if i = j then 1 else 0) ∧
      (∀ e₀ : Fin d → E,
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) →
        (∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
          if i = j then 1 else 0) →
        ∃ e : Fin d → ℝ → E, S.IsTimelikeFrameAlong γ e I ∧ ∀ i, e i t₀ = e₀ i)

/-- §4.4 null parallel frames (`finrank E = d + 2`): from a **nonzero** null velocity at `t₀`, an
auxiliary null `l` and a screen exist at `t₀` from the signature, and every such initial null frame
is transported to a parallel null frame on the whole `I`; the velocity stays nonzero. -/
def NullFrame (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ),
    S.IsSpacetimeGeodesic γ I → ∀ t₀ ∈ I, S.gA γ (vel γ) (vel γ) t₀ = 0 → vel (E := E) γ t₀ ≠ 0 →
      (∃ (l₀ : E) (e₀ : Fin d → E),
        (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0 ∧
        (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1 ∧
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0) ∧
        ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) = if i = j then 1 else 0) ∧
      (∀ (l₀ : E) (e₀ : Fin d → E),
        (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0 →
        (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1 →
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) →
        (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0) →
        (∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
          if i = j then 1 else 0) →
        ∃ (l : ℝ → E) (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I ∧ l t₀ = l₀ ∧
          (∀ i, e i t₀ = e₀ i) ∧ ∀ t ∈ I, vel (E := E) γ t ≠ 0)

/-- §4.4 timelike tidal bridge on the whole `I`: for any parallel timelike frame, `K` is continuous,
symmetric, `tr K = Ric(γ',γ')`; for Jacobi columns orthogonal to `γ'` (with `D_tJ`) at one `t₀`,
orthogonality propagates and `A' = P`, `P' = −KA` entrywise. -/
def TidalTimelike (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
    S.IsTimelikeFrameAlong γ e I →
      (∀ i j, ContinuousOn (fun t => S.tidalA γ e t i j) I) ∧
      (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
      (∀ t ∈ I, (S.tidalA γ e t).trace = S.ricA γ t) ∧
      ∀ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) → ∀ t₀ ∈ I,
        (∀ j, S.gA γ (vel γ) (J j) t₀ = 0) → (∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) →
        (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
          (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)

/-- §4.4 null (screen) tidal bridge on the whole `I` (tangent direction and auxiliary `l`
eliminated): same conclusions for any parallel null frame. -/
def TidalNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
    (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I →
      (∀ i j, ContinuousOn (fun t => S.tidalA γ e t i j) I) ∧
      (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
      (∀ t ∈ I, (S.tidalA γ e t).trace = S.ricA γ t) ∧
      ∀ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) → ∀ t₀ ∈ I,
        (∀ j, S.gA γ (vel γ) (J j) t₀ = 0) → (∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) →
        (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
          (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t)

/-- §4.4 general matrix initial data (timelike): for any `A₀, P₀` there are actual Jacobi columns,
built from the frame at `t₀`, orthogonal to `γ'` on `I`, realising `A(t₀) = A₀`, `P(t₀) = P₀`. -/
def MatrixInitTimelike (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
    S.IsTimelikeFrameAlong γ e I → ∀ t₀ ∈ I, ∀ A₀ P₀ : Matrix (Fin d) (Fin d) ℝ,
      ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
        (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
        (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
        S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀

/-- §4.4 general matrix initial data (null screen). -/
def MatrixInitNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
    (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I → ∀ t₀ ∈ I,
      ∀ A₀ P₀ : Matrix (Fin d) (Fin d) ℝ,
      ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
        (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
        (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
        S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀

/-- §4.4 point-source normal data `A(t₀) = 0`, `P(t₀) = 1` (timelike and null screen): actual
Jacobi columns whose matrices satisfy the matrix-ODE data on the whole `I` (`A' = P`, `P' = −KA`,
`Kᵀ = K`, vanishing Wronskian `AᵀP − PᵀA`). -/
def PointSource (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
    S.IsTimelikeFrameAlong γ e I → ∀ t₀ ∈ I,
      ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
        (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
        S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
          (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
        (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
        (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0)) ∧
  (∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
    (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I → ∀ t₀ ∈ I,
      ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
        (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
        S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
        (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
          (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
        (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
        (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0))

/-- §4.5 one-way consistency with the frozen smooth layer (lowering `toC2`): same `covDA`, `riemA`,
`ricA`; equivalent parallel/Jacobi/frame predicates; equal `A`, `P`, `K`. -/
def OldBridge [Fact (Module.finrank ℝ E = 4)] (S : LorentzSpacetime E X) : Prop :=
  (∀ (γ : ℝ → X) (V : ℝ → E) (t : ℝ), S.toC2.covDA γ V t = S.covDA γ V t) ∧
  (∀ (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ), S.toC2.riemA γ U V W t = S.riemA γ U V W t) ∧
  (∀ (γ : ℝ → X) (t : ℝ), S.toC2.ricA γ t = S.ricA γ t) ∧
  (∀ (γ : ℝ → X) (V : ℝ → E) (I : Set ℝ), S.toC2.IsParallelAlong γ V I ↔ S.IsParallelAlong γ V I) ∧
  (∀ (γ : ℝ → X) (J : ℝ → E) (I : Set ℝ), S.toC2.IsJacobiAlong γ J I ↔ S.IsJacobiAlong γ J I) ∧
  (∀ (d : ℕ) (γ : ℝ → X) (e : Fin d → ℝ → E) (I : Set ℝ),
    S.toC2.IsTimelikeFrameAlong γ e I ↔ S.IsTimelikeFrameAlong γ e I) ∧
  (∀ (d : ℕ) (γ : ℝ → X) (l : ℝ → E) (e : Fin d → ℝ → E) (I : Set ℝ),
    S.toC2.IsNullFrameAlong γ l e I ↔ S.IsNullFrameAlong γ l e I) ∧
  (∀ (d : ℕ) (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ),
    S.toC2.jacobiMatA γ e J t = S.jacobiMatA γ e J t ∧
      S.toC2.jacobiMatA' γ e J t = S.jacobiMatA' γ e J t ∧ S.toC2.tidalA γ e t = S.tidalA γ e t)

end General

/-! ### §5 controls on the SG-19 strict two-chart space-time -/

section Control

open TwoChart

/-- §5.1 timelike control along `γ_T = gamma` (crosses both charts): actual parallel orthonormal
frame `(e₁/a, e₂, e₃)` (physical, read through the actual chart derivatives); the actual Jacobi
field `J` (physical `e₁`) with `D_tJ` physical `(a'/a)e₁` and data `(e₁, 0)` at `0`, identified
with every Jacobi field of that data; its column `A = (a,0,0)`, `P = (a',0,0)`; full actual tidal
matrix `diag(−a''/a, 0, 0)`, `tr K = −6|s|/(1+|s|³) = Ric(γ',γ')`, `K₁₁(1) = −3`; the explicit
column family `(e₁,e₂,e₃)` with `A = diag(a,1,1)`, `P = diag(a',0,0)` satisfying `A' = P`,
`P' = −KA`; and an actual point-source Jacobi family at `0`. -/
def ControlTimelike : Prop :=
  S.IsTimelikeFrameAlong gamma tFrame univ ∧
  S.IsJacobiAlong gamma tJ univ ∧ tJ 0 = StrictC2.ev 1 ∧ S.covDA gamma tJ 0 = 0 ∧
  (∀ s : ℝ, S.covDA gamma tJ s =
    physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s) ∧
  (∀ J : ℝ → E4, S.IsJacobiAlong gamma J univ → J 0 = StrictC2.ev 1 → S.covDA gamma J 0 = 0 →
    EqOn J tJ univ) ∧
  (∀ (s : ℝ) (i : Fin 3), S.gA gamma (tFrame i) tJ s = if i = 0 then StrictC2.a s else 0) ∧
  (∀ (s : ℝ) (i : Fin 3),
    S.gA gamma (tFrame i) (S.covDA gamma tJ) s = if i = 0 then StrictC2.da s else 0) ∧
  (∀ s : ℝ, S.tidalA gamma tFrame s =
    Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0, 0]) ∧
  (∀ s : ℝ, (S.tidalA gamma tFrame s).trace = -(6 * |s|) / (1 + |s| ^ 3)) ∧
  (∀ s : ℝ, S.ricA gamma s = -(6 * |s|) / (1 + |s| ^ 3)) ∧
  S.tidalA gamma tFrame 1 0 0 = -3 ∧
  (∀ j, S.IsJacobiAlong gamma (tJcol j) univ) ∧
  (∀ s : ℝ, S.jacobiMatA gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.a s, 1, 1]) ∧
  (∀ s : ℝ, S.jacobiMatA' gamma tFrame tJcol s = Matrix.diagonal ![StrictC2.da s, 0, 0]) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame tJcol)
    (S.jacobiMatA' gamma tFrame tJcol s) s) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame tJcol)
    (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame tJcol s)) s) ∧
  ∃ J : Fin 3 → ℝ → E4, (∀ j, S.IsJacobiAlong gamma (J j) univ) ∧
    S.jacobiMatA gamma tFrame J 0 = 0 ∧ S.jacobiMatA' gamma tFrame J 0 = 1 ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame J)
      (S.jacobiMatA' gamma tFrame J s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame J)
      (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame J s)) s)

/-- §5.2 null control along `γ_N = H⁻¹(s(e₀+e₂))` (crosses both charts): actual affine null
geodesic on all of `ℝ` with nonzero velocity (physical `e₀+e₂`); actual parallel null frame
(`l` physical `(e₀−e₂)/2`, screen `(e₁/a, e₃)`); the actual Jacobi field `J` (physical `e₁`) with
data `(e₁, 0)` at `0`, identified with every Jacobi field of that data; screen column `(a,0)`,
`P = (a',0)`; `K = diag(−a''/a, 0)`, `tr K = Ric(k,k) = −6|s|/(1+|s|³)`; explicit columns
`(e₁, e₃)` with `A = diag(a,1)`, `P = diag(a',0)`, `A' = P`, `P' = −KA`; a point-source family. -/
def ControlNull : Prop :=
  S.IsSpacetimeGeodesic gammaN univ ∧
  (∀ s : ℝ, vel (E := E4) gammaN s = physField gammaN (fun _ => StrictC2.ev 0 + StrictC2.ev 2) s) ∧
  (∀ s : ℝ, vel (E := E4) gammaN s ≠ 0) ∧
  (∀ s : ℝ, S.gA gammaN (vel gammaN) (vel gammaN) s = 0) ∧
  (∀ s : ℝ, -1 < s → s < 1 → gammaN s ∈ eMinus.source ∧ gammaN s ∈ ePlus.source) ∧
  gammaN 2 ∉ eMinus.source ∧ gammaN (-2) ∉ ePlus.source ∧
  S.IsNullFrameAlong gammaN nAux nFrame univ ∧
  S.IsJacobiAlong gammaN nJ univ ∧ nJ 0 = StrictC2.ev 1 ∧ S.covDA gammaN nJ 0 = 0 ∧
  (∀ s : ℝ, S.covDA gammaN nJ s =
    physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) s) ∧
  (∀ J : ℝ → E4, S.IsJacobiAlong gammaN J univ → J 0 = StrictC2.ev 1 → S.covDA gammaN J 0 = 0 →
    EqOn J nJ univ) ∧
  (∀ (s : ℝ) (i : Fin 2), S.gA gammaN (nFrame i) nJ s = if i = 0 then StrictC2.a s else 0) ∧
  (∀ (s : ℝ) (i : Fin 2),
    S.gA gammaN (nFrame i) (S.covDA gammaN nJ) s = if i = 0 then StrictC2.da s else 0) ∧
  (∀ s : ℝ, S.tidalA gammaN nFrame s = Matrix.diagonal ![-(StrictC2.dda s / StrictC2.a s), 0]) ∧
  (∀ s : ℝ, (S.tidalA gammaN nFrame s).trace = S.ricA gammaN s) ∧
  (∀ s : ℝ, S.ricA gammaN s = -(6 * |s|) / (1 + |s| ^ 3)) ∧
  (∀ j, S.IsJacobiAlong gammaN (nJcol j) univ) ∧
  (∀ s : ℝ, S.jacobiMatA gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.a s, 1]) ∧
  (∀ s : ℝ, S.jacobiMatA' gammaN nFrame nJcol s = Matrix.diagonal ![StrictC2.da s, 0]) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gammaN nFrame nJcol)
    (S.jacobiMatA' gammaN nFrame nJcol s) s) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gammaN nFrame nJcol)
    (-(S.tidalA gammaN nFrame s * S.jacobiMatA gammaN nFrame nJcol s)) s) ∧
  ∃ J : Fin 2 → ℝ → E4, (∀ j, S.IsJacobiAlong gammaN (J j) univ) ∧
    S.jacobiMatA gammaN nFrame J 0 = 0 ∧ S.jacobiMatA' gammaN nFrame J 0 = 1 ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gammaN nFrame J)
      (S.jacobiMatA' gammaN nFrame J s) s) ∧
    (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gammaN nFrame J)
      (-(S.tidalA gammaN nFrame s * S.jacobiMatA gammaN nFrame J s)) s)

/-- §5.3 (1) negative control: on the same strict space-time and curve, the actual `tr K` equals
the actual `Ric(γ',γ')`, which is the SG-17 strict `Ric₀₀` along `s e₀`; it is continuous but not
differentiable at `0`, while the frame/Jacobi/matrix theory holds on all of `ℝ`. -/
def NegativeTrace : Prop :=
  (∀ s : ℝ, (S.tidalA gamma tFrame s).trace = S.ricA gamma s) ∧
  (∀ s : ℝ, S.ricA gamma s =
    StrictC2.metric.ricci (s • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0)) ∧
  Continuous (fun s : ℝ => (S.tidalA gamma tFrame s).trace) ∧
  ¬ DifferentiableAt ℝ (fun s : ℝ => (S.tidalA gamma tFrame s).trace) 0 ∧
  S.IsTimelikeFrameAlong gamma tFrame univ ∧ (∀ j, S.IsJacobiAlong gamma (tJcol j) univ) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA gamma tFrame tJcol)
    (S.jacobiMatA' gamma tFrame tJcol s) s) ∧
  (∀ s : ℝ, MatrixODE.HasMDerivAt (S.jacobiMatA' gamma tFrame tJcol)
    (-(S.tidalA gamma tFrame s * S.jacobiMatA gamma tFrame tJcol s)) s)

/-- §5.3 (2) negative control: the actual tangent of `γ_T` is the physical `e₀` read in preferred
charts and is parallel on `ℝ`, its fixed-chart representatives are differentiable everywhere, yet
its raw preferred reading (`e₀` for `s < 0`, `e₀ + 2s e₁` for `s ≥ 0`) is not differentiable at
`0`. -/
def NegativeVelocity : Prop :=
  S.IsParallelAlong gamma (vel gamma) univ ∧
  (∀ s : ℝ, vel (E := E4) gamma s = physField gamma (fun _ => StrictC2.ev 0) s) ∧
  (∀ s : ℝ, vel (E := E4) gamma s =
    if s < 0 then StrictC2.ev 0 else StrictC2.ev 0 + (2 * s) • StrictC2.ev 1) ∧
  (∀ (e : OpenPartialHomeomorph Carrier E4), e ∈ atlas E4 Carrier → ∀ s : ℝ, gamma s ∈ e.source →
    DifferentiableAt ℝ (rep e gamma (vel gamma)) s) ∧
  ¬ DifferentiableAt ℝ (vel (E := E4) gamma) 0

end Control

end SG20Spec

end SingularityLab.Geometry
