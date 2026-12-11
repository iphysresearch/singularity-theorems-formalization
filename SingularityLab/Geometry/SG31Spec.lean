import SingularityLab.Geometry.SG30Spec
import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-31 C1 (general part): the actual `C²` focusing bridge

Written and type-checked **before** any SG-31 proof.  Every object below is read off one arbitrary
actual `S : LorentzSpacetimeC2 E X`: the geodesic, its parallel frames, the actual `C²` Jacobi
fields, the matrices `A_ij = g(e_i,J_j)`, `P_ij = g(e_i,D_tJ_j)`, the tidal matrix
`K_ij = g(e_i,R(e_j,γ')γ')` and `Ric(γ',γ')` (`ricA`) all come from the same chart metrics, the
same constructed Christoffel map and the same constructed curvature (SG-19/SG-20 vocabulary).

Constructions (transparent; no conclusion is stored in them):

* `tidalFormC2 M x T a b = g(R(a,T)T, b)` and `genTensorC2` (HP 1970 (3.10) tensor
  `T_{[a}R_{b]cd[e}T_{f]}T^cT^d`, times 4, same placement as the frozen smooth `genTensor`) of an
  actual `C²` chart metric; `IsGenericVecC2` (the tensor is not identically zero);
  `IsGenericAtC2 S x v` (read in the preferred chart at `x`).
* `IsNullFocalForData` / `IsTLFocalForData`: a focal point of transverse initial data
  `(e(t₀), B₀)` (surface / hypersurface type: `J(t₀) = Σ c_j e_j(t₀) ≠ 0`,
  `D_tJ(t₀) = Σ (B₀c)_i e_i(t₀)`, `J ⊥ γ'`) at `t₁`: `J(t₁) ∈ ℝγ'(t₁)` (null: screen part zero) /
  `J(t₁) = 0` (timelike).  The embedded surface and the identification of `B₀` with its second
  fundamental form are **not** constructed here.
* `C2ReconvergingAt S d G D t₁ θ₁`: the actual point-source screen Jacobi tensor along `G` from
  `0` (some parallel null frame, `A(0) = 0`, `A'(0) = 1`) is non-degenerate at `t₁ > 0` with expansion
  `θ(t₁) = θ₁ < 0` (HP 1970 (3.23)(ii) data along one generator).

Targets (transparent `Prop`s over an arbitrary actual `S`):

* `DetZeroConjTimelike` / `DetZeroConjNull`: a degenerate point-source tensor gives an actual
  point-point conjugate pair; in the null case the conjugate Jacobi field has a non-zero **screen**
  component of `D_tJ(a)` (never of the form `f γ'`).
* `TangentJacobiNoConj`: a Jacobi field vanishing at `a < b` whose initial covariant derivative is
  tangent (`μ γ'(a)`) vanishes identically — the trivial fields `J = f γ'` never give conjugacy.
* `GenericTidalIff`: in a parallel timelike / null frame, `IsGenericAtC2` at `t` is equivalent to
  `K(t) ≠ 0`.
* `C2ActualTimelikeFocusing` / `C2ActualNullFocusing`: a complete (`I = ℝ`, the maximal affine
  domain) actual timelike (any constant negative speed) / non-zero null geodesic with the
  plateau-average Ricci condition along it (`PlateauAverageNonneg (ricA γ)`, weaker than pointwise
  `Ric(γ',γ') ≥ 0`) and genericity at one parameter carries an actual conjugate pair.
* `BudgetFocusingTimelike` / `BudgetFocusingNull`: point-source tensor non-degenerate at `t₁ > a`
  with `θ(t₁) = −dκ` and the Ricci budget on `[t₁,t₂] ⊆ I` gives a conjugate pair `(a,b)`,
  `b ∈ (t₁,t₂]`.
* `SurfaceDataFocalNull` / `SurfaceDataFocalTimelike`: surface-type data `A(t₀) = 1`,
  `P(t₀) = B₀` (symmetric, `tr B₀ = −dκ`) and the budget give a focal point in `(t₀,t₂]`.
* `C2ActualFocusingConsumer` (HP (3.23)(ii) consumer on the **maximal** affine domain `D`): actual
  reconverging data at `t₁` and `Ric(G',G') ≥ 0` on `D ∩ [t₁,∞)` give either an actual conjugate
  pair `(0,b)` with `[0,b] ⊆ D`, `b ≤ t₁ + d/(−θ₁)` (and then, by SG-30, no segment `[0,c]`,
  `c > b`, is length-maximal in any open set containing it), or actual future affine
  incompleteness `D ⊆ (−∞, t₁ + d/(−θ₁))`.
* `CompleteFocusNoMax`: on a complete causal geodesic with the plateau-average Ricci condition and
  genericity, the focusing conjugate pair `(a,b)` exists and no segment `[a',c] ∋ a, b`
  (`a' ≤ a`, `b < c`) is length-maximal in any open set containing it (SG-30 consumed, never
  inverted).
* `SG31MainRoot`: the conjunction.

Nothing here proves the global causal theory, limit curves, maximal-geodesic realisation, the
construction of trapped surfaces from embedded submanifolds, the three HP triggers to actual
incompleteness or the complete `C²` Hawking–Penrose statement.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG31Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral MatrixODE Matrix


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Constructions -/

/-- (Construction) tidal form of an actual `C²` chart metric: `ρ_T(a,b) = g(R(a,T)T, b)`. -/
noncomputable def tidalFormC2 (M : LorentzMetricC2 E) (x T a b : E) : ℝ :=
  M.g x (M.riem x a T T) b

/-- (Construction) the HP genericity tensor (times 4) of the actual `C²` curvature,
`t(a)ρ(b,c)t(d) − t(b)ρ(a,c)t(d) − t(a)ρ(b,d)t(c) + t(b)ρ(a,d)t(c)` with `t = g(T,·)`. -/
noncomputable def genTensorC2 (M : LorentzMetricC2 E) (x T a b c d : E) : ℝ :=
  M.g x T a * tidalFormC2 M x T b c * M.g x T d - M.g x T b * tidalFormC2 M x T a c * M.g x T d -
    M.g x T a * tidalFormC2 M x T b d * M.g x T c + M.g x T b * tidalFormC2 M x T a d * M.g x T c

/-- **Generic vector** of an actual `C²` chart metric (HP 1970 (3.10)). -/
def IsGenericVecC2 (M : LorentzMetricC2 E) (x T : E) : Prop :=
  ∃ a b c d : E, genTensorC2 M x T a b c d ≠ 0

/-- **Genericity at `x` in the direction `v`** (preferred chart). -/
def IsGenericAtC2 (S : LorentzSpacetimeC2 E X) (x : X) (v : E) : Prop :=
  IsGenericVecC2 (S.met x) (chartAt E x x) v

/-- (Construction) **null focal point of surface-type data** `(e(t₀), B₀)` at `t₁`. -/
def IsNullFocalForData (S : LorentzSpacetimeC2 E X) {d : ℕ} (γ : ℝ → X) (I : Set ℝ)
    (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ) (t₀ t₁ : ℝ) : Prop :=
  t₀ ∈ I ∧ t₁ ∈ I ∧ t₀ < t₁ ∧ ∃ (c : Fin d → ℝ) (J : ℝ → E), c ≠ 0 ∧ S.IsJacobiAlong γ J I ∧
    J t₀ = ∑ j, c j • e j t₀ ∧ S.covDA γ J t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ ∧
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0) ∧ ∃ β : ℝ, J t₁ = β • vel γ t₁

/-- (Construction) **timelike focal point of hypersurface-type data** `(e(t₀), B₀)` at `t₁`. -/
def IsTLFocalForData (S : LorentzSpacetimeC2 E X) {d : ℕ} (γ : ℝ → X) (I : Set ℝ)
    (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ) (t₀ t₁ : ℝ) : Prop :=
  t₀ ∈ I ∧ t₁ ∈ I ∧ t₀ < t₁ ∧ ∃ (c : Fin d → ℝ) (J : ℝ → E), c ≠ 0 ∧ S.IsJacobiAlong γ J I ∧
    J t₀ = ∑ j, c j • e j t₀ ∧ S.covDA γ J t₀ = ∑ i, (B₀ *ᵥ c) i • e i t₀ ∧
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0) ∧ J t₁ = 0

/-- (Construction) **actual reconverging data at `t₁`** along `G` from `G 0`. -/
def C2ReconvergingAt (S : LorentzSpacetimeC2 E X) (d : ℕ) (G : ℝ → X) (D : Set ℝ)
    (t₁ θ₁ : ℝ) : Prop :=
  ∃ (l : ℝ → E) (f J : Fin d → ℝ → E), S.IsNullFrameAlong G l f D ∧
    (∀ j, S.IsJacobiAlong G (J j) D) ∧ (∀ j, J j 0 = 0) ∧ (∀ j, S.covDA G (J j) 0 = f j 0) ∧
    t₁ ∈ D ∧ 0 < t₁ ∧ (S.jacobiMatA G f J t₁).det ≠ 0 ∧
    theta (S.jacobiMatA G f J t₁) (S.jacobiMatA' G f J t₁) = θ₁ ∧ θ₁ < 0

/-! ### Targets -/

/-- **Degenerate point-source tensor ⇒ actual conjugacy** (timelike branch). -/
def DetZeroConjTimelike (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 →
  ∀ (γ : ℝ → X) (I : Set ℝ) (e J : Fin d → ℝ → E) (a b : ℝ),
    S.IsTimelikeFrameAlong γ e I → (∀ j, S.IsJacobiAlong γ (J j) I) → a ∈ I → b ∈ I → a < b →
    (∀ j, J j a = 0) → (∀ j, S.covDA γ (J j) a = e j a) →
    (S.jacobiMatA γ e J b).det = 0 → S.IsConjugateAlong γ I a b

/-- **Degenerate point-source screen tensor ⇒ actual conjugacy with a screen-nontrivial field**. -/
def DetZeroConjNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e J : Fin d → ℝ → E) (a b : ℝ),
    S.IsNullFrameAlong γ l e I → (∀ j, S.IsJacobiAlong γ (J j) I) → a ∈ I → b ∈ I → a < b →
    (∀ j, J j a = 0) → (∀ j, S.covDA γ (J j) a = e j a) →
    (S.jacobiMatA γ e J b).det = 0 →
    S.IsConjugateAlong γ I a b ∧
    ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧
      (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧ ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a

/-- **Tangential Jacobi fields never give conjugacy.** -/
def TangentJacobiNoConj (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (J : ℝ → E) (a b μ : ℝ),
    S.IsSpacetimeGeodesic γ I → a ∈ I → b ∈ I → a < b → vel (E := E) γ b ≠ 0 →
    S.IsJacobiAlong γ J I → J a = 0 → J b = 0 → S.covDA γ J a = μ • vel γ a →
    μ = 0 ∧ ∀ t ∈ I, J t = 0 ∧ S.covDA γ J t = 0

/-- **Genericity ⟺ non-zero tidal matrix** in a parallel timelike / null (screen) frame. -/
def GenericTidalIff (S : LorentzSpacetimeC2 E X) : Prop :=
  (∀ (d : ℕ), Module.finrank ℝ E = d + 1 →
    ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E) (t : ℝ),
      S.IsTimelikeFrameAlong γ e I → t ∈ I →
      (IsGenericAtC2 S (γ t) (vel γ t) ↔ S.tidalA γ e t ≠ 0)) ∧
  (∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
    ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e : Fin d → ℝ → E) (t : ℝ),
      S.IsNullFrameAlong γ l e I → t ∈ I →
      (IsGenericAtC2 S (γ t) (vel γ t) ↔ S.tidalA γ e t ≠ 0))

/-- **M1: actual `C²` timelike focusing** on a complete actual timelike geodesic. -/
def C2ActualTimelikeFocusing (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 →
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ → (∀ t, S.gA γ (vel γ) (vel γ) t < 0) →
    PlateauAverageNonneg (S.ricA γ) → (∃ t, IsGenericAtC2 S (γ t) (vel γ t)) →
    S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b

/-- **M2: actual `C²` null (screen) focusing** on a complete actual non-zero null geodesic. -/
def C2ActualNullFocusing (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ → (∀ t, S.gA γ (vel γ) (vel γ) t = 0) →
    (∃ t₀, vel (E := E) γ t₀ ≠ 0) →
    PlateauAverageNonneg (S.ricA γ) → (∃ t, IsGenericAtC2 S (γ t) (vel γ t)) →
    S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
      ∃ J : ℝ → E, S.IsJacobiAlong γ J univ ∧ J a = 0 ∧ J b = 0 ∧
        ∀ μ : ℝ, S.covDA γ J a ≠ μ • vel γ a

/-- **Initial-contraction (budget) focusing**, timelike. -/
def BudgetFocusingTimelike (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → 0 < d →
  ∀ (γ : ℝ → X) (I : Set ℝ) (e J : Fin d → ℝ → E) (a t₁ t₂ κ : ℝ) (α : ℝ → ℝ),
    S.IsTimelikeFrameAlong γ e I → (∀ j, S.IsJacobiAlong γ (J j) I) → a ∈ I → a < t₁ →
    Icc t₁ t₂ ⊆ I → (∀ j, J j a = 0) → (∀ j, S.covDA γ (J j) a = e j a) →
    (S.jacobiMatA γ e J t₁).det ≠ 0 →
    theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ) →
    ContinuousOn α (Icc t₁ t₂) → (∀ t ∈ Icc t₁ t₂, 0 ≤ α t) →
    (∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t) → ∫ t in t₁..t₂, α t < κ →
    1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁) →
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b

/-- **Initial-contraction (budget) focusing**, null (screen); screen-nontrivial field. -/
def BudgetFocusingNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e J : Fin d → ℝ → E) (a t₁ t₂ κ : ℝ) (α : ℝ → ℝ),
    S.IsNullFrameAlong γ l e I → (∀ j, S.IsJacobiAlong γ (J j) I) → a ∈ I → a < t₁ →
    Icc t₁ t₂ ⊆ I → (∀ j, J j a = 0) → (∀ j, S.covDA γ (J j) a = e j a) →
    (S.jacobiMatA γ e J t₁).det ≠ 0 →
    theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(d * κ) →
    ContinuousOn α (Icc t₁ t₂) → (∀ t ∈ Icc t₁ t₂, 0 ≤ α t) →
    (∀ t ∈ Icc t₁ t₂, -(d * α t) ≤ S.ricA γ t) → ∫ t in t₁..t₂, α t < κ →
    1 ≤ (κ - ∫ t in t₁..t₂, α t) * (t₂ - t₁) →
    ∃ b ∈ Ioc t₁ t₂, S.IsConjugateAlong γ I a b ∧
      ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧
        ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a

/-- **Null focal point of surface-type data with negative expansion** (trapped-surface type). -/
def SurfaceDataFocalNull (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (t₀ t₂ κ : ℝ) (α : ℝ → ℝ),
    S.IsNullFrameAlong γ l e I → t₀ ∈ I → Icc t₀ t₂ ⊆ I → B₀ᵀ = B₀ → B₀.trace = -(d * κ) →
    ContinuousOn α (Icc t₀ t₂) → (∀ t ∈ Icc t₀ t₂, 0 ≤ α t) →
    (∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t) → ∫ t in t₀..t₂, α t < κ →
    1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀) →
    ∃ t₁ ∈ Ioc t₀ t₂, IsNullFocalForData S γ I e B₀ t₀ t₁

/-- **Timelike focal point of hypersurface-type data with negative expansion**. -/
def SurfaceDataFocalTimelike (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → 0 < d →
  ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ)
    (t₀ t₂ κ : ℝ) (α : ℝ → ℝ),
    S.IsTimelikeFrameAlong γ e I → t₀ ∈ I → Icc t₀ t₂ ⊆ I → B₀ᵀ = B₀ → B₀.trace = -(d * κ) →
    ContinuousOn α (Icc t₀ t₂) → (∀ t ∈ Icc t₀ t₂, 0 ≤ α t) →
    (∀ t ∈ Icc t₀ t₂, -(d * α t) ≤ S.ricA γ t) → ∫ t in t₀..t₂, α t < κ →
    1 ≤ (κ - ∫ t in t₀..t₂, α t) * (t₂ - t₀) →
    ∃ t₁ ∈ Ioc t₀ t₂, IsTLFocalForData S γ I e B₀ t₀ t₁

/-- **M3: actual HP (3.23)(ii) initial-data consumer on the maximal affine domain.** -/
def C2ActualFocusingConsumer (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → 0 < d →
  ∀ (G : ℝ → X) (D : Set ℝ) (t₁ θ₁ : ℝ),
    S.IsMaximalSpacetimeGeodesic G D → 0 ∈ D → S.gA G (vel G) (vel G) 0 = 0 →
    C2ReconvergingAt S d G D t₁ θ₁ → (∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t) →
    (∃ b ∈ D, t₁ < b ∧ b ≤ t₁ + d / (-θ₁) ∧ Icc 0 b ⊆ D ∧ S.IsConjugateAlong G D 0 b ∧
        ∀ c ∈ D, b < c → S.CCPiece G 0 c → ∀ C : Set X, IsOpen C →
          (∀ t ∈ Icc 0 c, G t ∈ C) → ¬ SG29Spec.LengthMaxIn S C G 0 c) ∨
      ∀ t ∈ D, t < t₁ + d / (-θ₁)

/-- **M4: complete causal focusing consumed by SG-30** (no segment strictly containing the focused
pair is length-maximal in any open set containing it). -/
def CompleteFocusNoMax (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 →
  ∀ γ : ℝ → X, S.IsSpacetimeGeodesic γ univ → (∀ t, S.gA γ (vel γ) (vel γ) t ≤ 0) →
    (∃ t₀, vel (E := E) γ t₀ ≠ 0) →
    PlateauAverageNonneg (S.ricA γ) → (∃ t, IsGenericAtC2 S (γ t) (vel γ t)) →
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
      ∀ a' c : ℝ, a' ≤ a → b < c → S.CCPiece γ a' c → ∀ C : Set X, IsOpen C →
        (∀ t ∈ Icc a' c, γ t ∈ C) → ¬ SG29Spec.LengthMaxIn S C γ a' c

/-- **SG-31 main root**: the two degeneration bridges, the two complete focusing bridges, the
actual initial-data consumer and the SG-30 combination. -/
def SG31MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  DetZeroConjTimelike S ∧ DetZeroConjNull S ∧ C2ActualTimelikeFocusing S ∧
    C2ActualNullFocusing S ∧ C2ActualFocusingConsumer S ∧ CompleteFocusNoMax S

end SG31Spec

end SingularityLab.Geometry
