import SingularityLab.Geometry.C2FlowDefs
import SingularityLab.Geometry.C2TwoChartFlowDefs
import SingularityLab.Geometry.C2HalfDefs

/-!
# SG-22 C1: the complete expected targets as transparent named propositions

Written and type-checked **before** any SG-22 main proof (contract §8).  Every target is a plain
`Prop` built only from the actual inputs/constructions (`LorentzSpacetimeC2` with its chart
metrics, constructed `Γ` and spray `geodesicField`, `transition`, `trD`, `rep`, `vel`, `gA`,
`IsSpacetimeGeodesic`; the SG-20 `covDA`/`IsJacobiAlong`/`jacobiMatA`/`jacobiMatA'`; the SG-21
input definitions `phaseRead`, `varField`; the SG-19/20/21 two-chart object `TwoChart.S` with its
fields and control families; the SG-22 input construction `HalfSpace.SH` of `C2HalfDefs`) and
ordinary mathematics.  Nothing here is a proof and no target refers to a not-yet-existing theorem.
The final expected harness (`audit/SG22Expected.lean`) must prove each target, exactly as
stated, by the production theorems.

The family `C`, the common open initial set `V` and the common open time interval
`J = Ioo L R ⊇ [a,b]` are always **asserted** (`∃ L R V C`), never inputs.  The four property
blocks `FamilyProps` (§3), `VariationProps` (§4.1), `RealizationProps` (§4.2) and
`EndpointProps` (§5) are transparent conjunctions about one given `C`; the main target
`CompactSegment` asserts that one and the same `C` satisfies all four.

* §3–§5 `CompactSegment` (any `LorentzSpacetimeC2`, any geodesic, any `a ≤ b`, `[a,b] ⊆ I`,
  any `t₀ ∈ [a,b]`).
* §6 `ControlCompactT`, `ControlCompactN` (same strict-`C²` two-chart `TwoChart.S`, `[-2,2]`).
* §7 `NegativeChartBoundary` (SG-19 `control_chartBoundary` with the `[-2,2]` family),
  `NegativeHalfspace` (flat open half-space: no common whole-`ℝ` strip).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG22Spec

open ContinuousLinearMap Filter Topology Set Manifold

/-! ### §3–§5 general targets -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The initial chart datum of `γ` at `t₀` in the preferred chart `e₀ = chartAt (γ t₀)`:
`z₀ = (x₀, v₀)`, `x₀ = e₀ (γ t₀)`, `v₀ = (e₀ ∘ γ)′(t₀)`. -/
noncomputable def z0 (γ : ℝ → X) (t₀ : ℝ) : E × E :=
  (chartAt E (γ t₀) (γ t₀), deriv (fun t => chartAt E (γ t₀) (γ t)) t₀)

/-- The exact affine initial path realizing a given field `J₀`:
`s ↦ (x₀ + s j, v₀ + s (p − Γ₀(x₀)(v₀, j)))`, `j = J₀ t₀`, `p = D_t J₀ (t₀)`. -/
noncomputable def jacPath (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (t₀ : ℝ) (J₀ : ℝ → E)
    (s : ℝ) : E × E :=
  ((z0 γ t₀).1 + s • J₀ t₀,
    (z0 γ t₀).2 + s • (S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)))

/-- §3 **common family on the compact segment**, for one given `C`, `V`, `J = Ioo L R`:
(1) `L < a`, `b < R`, `J ⊆ I`; `V` open in `e₀.target × E` with `z₀ ∈ V`; every slice `C z` is an
actual space-time geodesic on the whole `J`, starting at `e₀.symm z.1` with `e₀`-phase `z`
(equivalently velocity `z.2` transported by the actual `trD`), and near `t₀` (uniformly) all
slices stay in `e₀.source`; (2) the central slice is `γ` with the same velocity on `J`;
(3) `(t,z) ↦ C z t` is continuous on `J × V`, in every atlas output chart the actual phase
reading is jointly `C¹` near every point of `J × V` mapped into its source, and readings in two
charts are related by the actual transition and its derivative; (4) in every atlas output chart
the reading solves the actual spray, its initial-value derivative is an actual Fréchet
derivative and satisfies the actual first variation equation `Y′h = DG(·)(Yh)`. -/
def FamilyProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  L < a ∧ b < R ∧ Ioo L R ⊆ I ∧
  IsOpen V ∧ V ⊆ (chartAt E (γ t₀)).target ×ˢ (univ : Set E) ∧ z0 γ t₀ ∈ V ∧
  (∀ z ∈ V, S.IsSpacetimeGeodesic (C z) (Ioo L R) ∧
    C z t₀ = (chartAt E (γ t₀)).symm z.1 ∧
    phaseRead (chartAt E (γ t₀)) C z t₀ = z ∧
    vel (E := E) (C z) t₀ = trD (chartAt E (γ t₀)) (chartAt E (C z t₀)) (C z t₀) z.2) ∧
  (∃ η > (0 : ℝ), Ioo (t₀ - η) (t₀ + η) ⊆ Ioo L R ∧
    ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - η) (t₀ + η), C z t ∈ (chartAt E (γ t₀)).source) ∧
  (∀ t ∈ Ioo L R, C (z0 γ t₀) t = γ t ∧ vel (E := E) (C (z0 γ t₀)) t = vel γ t) ∧
  ContinuousOn (fun p : ℝ × (E × E) => C p.2 p.1) (Ioo L R ×ˢ V) ∧
  (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
    ∀ p ∈ Ioo L R ×ˢ V, C p.2 p.1 ∈ e.source →
      ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e C q.2 q.1) p) ∧
  (∀ (e e' : OpenPartialHomeomorph X E), e ∈ atlas E X → e' ∈ atlas E X →
    ∀ p ∈ Ioo L R ×ˢ V, C p.2 p.1 ∈ e.source → C p.2 p.1 ∈ e'.source →
      phaseRead e' C p.2 p.1 = (transition e e' (phaseRead e C p.2 p.1).1,
        fderiv ℝ (transition e e') (phaseRead e C p.2 p.1).1 (phaseRead e C p.2 p.1).2)) ∧
  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ p ∈ Ioo L R ×ˢ V,
    C p.2 p.1 ∈ e.source →
      HasDerivAt (fun τ => phaseRead e C p.2 τ)
        ((S.metric e he).geodesicField (phaseRead e C p.2 p.1)) p.1 ∧
      HasFDerivAt (fun q => phaseRead e C q p.1)
        (fderiv ℝ (fun q => phaseRead e C q p.1) p.2) p.2 ∧
      ∀ h : E × E, HasDerivAt (fun τ => fderiv ℝ (fun q => phaseRead e C q τ) p.2 h)
        (fderiv ℝ (S.metric e he).geodesicField (phaseRead e C p.2 p.1)
          (fderiv ℝ (fun q => phaseRead e C q p.1) p.2 h)) p.1)

/-- §4.1 **whole-`J` actual variations of the same `C`**: for every `C¹` initial path `zc` into
`V` with `zc 0 = z₀`, the family `F s = C (zc s)` consists of actual geodesics on the whole `J`,
is jointly `C¹` in `(s,t)` in every output chart, its actual variation field `varField F` is an
SG-20 Jacobi field along `γ` on the whole `J` with initial data `j`, `w + Γ₀(x₀)(v₀,j)`
(`zc′ 0 = (j,w)`), and in every output chart its reading and that of its actual covariant
derivative are the actual initial-value derivative `(W,Z)` of the phase reading of the same `C`
and `Z + Γ(x,v)(W)`. -/
def VariationProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (_I : Set ℝ) (_a _b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  ∀ (zc : ℝ → E × E) (δ : ℝ), 0 < δ → (∀ s ∈ Ioo (-δ) δ, zc s ∈ V) →
    ContDiffOn ℝ 1 zc (Ioo (-δ) δ) → zc 0 = z0 γ t₀ →
    (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (C (zc s)) (Ioo L R)) ∧
    (∀ t ∈ Ioo L R, C (zc 0) t = γ t) ∧
    (∀ (e : OpenPartialHomeomorph X E), e ∈ atlas E X →
      ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo L R, C (zc s) t ∈ e.source →
        ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e (fun r => C (zc r)) q.1 q.2) (s, t)) ∧
    S.IsJacobiAlong γ (varField fun s => C (zc s)) (Ioo L R) ∧
    varField (E := E) (fun s => C (zc s)) t₀ = (deriv zc 0).1 ∧
    S.covDA γ (varField fun s => C (zc s)) t₀ =
      (deriv zc 0).2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (deriv zc 0).1 ∧
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ t ∈ Ioo L R, γ t ∈ e.source →
      HasDerivAt (fun s => phaseRead e C (zc s) t)
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)) 0 ∧
      rep e γ (varField fun s => C (zc s)) t =
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).1 ∧
      rep e γ (S.covDA γ (varField fun s => C (zc s))) t =
        (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).2 +
          (S.metric e he).Γ (e (γ t)) (deriv (fun τ => e (γ τ)) t)
            (fderiv ℝ (fun q => phaseRead e C q t) (z0 γ t₀) (deriv zc 0)).1

/-- §4.2 **whole-`J` realization of any given Jacobi field by the same `C`** along the exact
affine path `jacPath`: all slices `|s| < δ` lie in `V` and are actual geodesics on the whole
`J`, start at the prescribed `e₀`-phase, the central slice is `γ`, and the actual variation field
and its actual covariant derivative equal `J₀` and `D_tJ₀` on the whole `J` (both endpoints of
`[a,b]` included). -/
def RealizationProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (_a _b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  ∀ J₀ : ℝ → E, S.IsJacobiAlong γ J₀ I →
    ∃ δ > (0 : ℝ),
      (∀ s ∈ Ioo (-δ) δ, jacPath S γ t₀ J₀ s ∈ V) ∧
      (∀ s ∈ Ioo (-δ) δ, S.IsSpacetimeGeodesic (C (jacPath S γ t₀ J₀ s)) (Ioo L R)) ∧
      (∀ s ∈ Ioo (-δ) δ,
        phaseRead (chartAt E (γ t₀)) C (jacPath S γ t₀ J₀ s) t₀ = jacPath S γ t₀ J₀ s) ∧
      (∀ t ∈ Ioo L R, C (jacPath S γ t₀ J₀ 0) t = γ t) ∧
      S.IsJacobiAlong γ (varField fun s => C (jacPath S γ t₀ J₀ s)) (Ioo L R) ∧
      ∀ t ∈ Ioo L R, varField (fun s => C (jacPath S γ t₀ J₀ s)) t = J₀ t ∧
        S.covDA γ (varField fun s => C (jacPath S γ t₀ J₀ s)) t = S.covDA γ J₀ t

/-- §5 **actual endpoint maps of the same `C`**: for every initial direction `h` there is an
actual Jacobi field with data `(h.1, h.2 + Γ₀(x₀)(v₀,h.1))`; for any atlas charts `e_a ∋ γ a`,
`e_b ∋ γ b` there is an open `V′ ∋ z₀` inside `V` on which `End z = (e_a(C z a), e_b(C z b))`
and `EndPhase z = (phaseRead e_a C z a, phaseRead e_b C z b)` are defined and `C¹`, with actual
Fréchet derivatives at `z₀` whose value on `h` is the chart reading of any such Jacobi field
(position) and of its actual covariant derivative minus the output-chart Christoffel term
(velocity); in particular for a given field `J₀` with `h = (J₀ t₀, D_tJ₀(t₀) − Γ₀(v₀, J₀ t₀))`. -/
def EndpointProps (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ L R : ℝ)
    (V : Set (E × E)) (C : E × E → ℝ → X) : Prop :=
  (∀ h : E × E, ∃ Jh : ℝ → E, S.IsJacobiAlong γ Jh I ∧ Jh t₀ = h.1 ∧
    S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 h.1) ∧
  ∀ (ea : OpenPartialHomeomorph X E) (hea : ea ∈ atlas E X) (eb : OpenPartialHomeomorph X E)
    (heb : eb ∈ atlas E X), γ a ∈ ea.source → γ b ∈ eb.source →
    ∃ V' : Set (E × E), IsOpen V' ∧ z0 γ t₀ ∈ V' ∧ V' ⊆ V ∧
      (∀ z ∈ V', C z a ∈ ea.source ∧ C z b ∈ eb.source) ∧
      ContDiffOn ℝ 1 (fun z => (ea (C z a), eb (C z b))) V' ∧
      ContDiffOn ℝ 1 (fun z => (phaseRead ea C z a, phaseRead eb C z b)) V' ∧
      HasFDerivAt (fun z => (ea (C z a), eb (C z b)))
        (fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀)) (z0 γ t₀) ∧
      HasFDerivAt (fun z => (phaseRead ea C z a, phaseRead eb C z b))
        (fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀)) (z0 γ t₀) ∧
      (∀ (h : E × E) (Jh : ℝ → E), S.IsJacobiAlong γ Jh (Ioo L R) → Jh t₀ = h.1 →
        S.covDA γ Jh t₀ = h.2 + (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 h.1 →
        fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀) h =
          (rep ea γ Jh a, rep eb γ Jh b) ∧
        fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀) h =
          ((rep ea γ Jh a, rep ea γ (S.covDA γ Jh) a -
              (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ Jh a)),
            (rep eb γ Jh b, rep eb γ (S.covDA γ Jh) b -
              (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ Jh b)))) ∧
      ∀ J₀ : ℝ → E, S.IsJacobiAlong γ J₀ I →
        fderiv ℝ (fun z => (ea (C z a), eb (C z b))) (z0 γ t₀)
            (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)) =
          (rep ea γ J₀ a, rep eb γ J₀ b) ∧
        fderiv ℝ (fun z => (phaseRead ea C z a, phaseRead eb C z b)) (z0 γ t₀)
            (J₀ t₀, S.covDA γ J₀ t₀ - (S.met (γ t₀)).Γ (z0 γ t₀).1 (z0 γ t₀).2 (J₀ t₀)) =
          ((rep ea γ J₀ a, rep ea γ (S.covDA γ J₀) a -
              (S.metric ea hea).Γ (ea (γ a)) (deriv (fun τ => ea (γ τ)) a) (rep ea γ J₀ a)),
            (rep eb γ J₀ b, rep eb γ (S.covDA γ J₀) b -
              (S.metric eb heb).Γ (eb (γ b)) (deriv (fun τ => eb (γ τ)) b) (rep eb γ J₀ b)))

/-- §3–§5 **main target**: for any actual `C²` space-time, any space-time geodesic `γ` on `I`,
any `a ≤ b` with `[a,b] ⊆ I` and any `t₀ ∈ [a,b]` there are one common open interval
`J = Ioo L R ⊇ [a,b]`, one common open set `V` of initial data and one family `C` satisfying
all four blocks. -/
def CompactSegment (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ : ℝ), S.IsSpacetimeGeodesic γ I → a ≤ b → Icc a b ⊆ I →
    t₀ ∈ Icc a b →
    ∃ (L R : ℝ) (V : Set (E × E)) (C : E × E → ℝ → X),
      FamilyProps S γ I a b t₀ L R V C ∧ VariationProps S γ I a b t₀ L R V C ∧
      RealizationProps S γ I a b t₀ L R V C ∧ EndpointProps S γ I a b t₀ L R V C

end General

/-! ### §6 controls on the SG-19/20/21 strict two-chart space-time, segment `[-2,2]` -/

section Control

open TwoChart

/-- §6 timelike controls: neither given atlas chart contains the central curve on `[-2,2]`;
`t₀ = 0` has preferred chart `ePlus` and datum `(0, e₀) = zT 0 = zV 0`; `a(±2) = 9`,
`B(2) > 0 > B(−2)`; and the general compact-segment family `C` on `[-2,2]` (all four blocks)
contains, on the whole common `J`, the position family `famT` (variation `tJ`, covariant
derivative physical `(a′/a)e₁`) and the nonlinear velocity family `zV` (variation `B e₁`,
covariant derivative physical `(a⁻² + (a′/a)B)e₁`, left/right chart initial-value derivatives
`(B e₁, a⁻² e₁)`, matrix column `A = aB`, `P = a′B + 1/a`); the actual endpoint derivatives
(`eMinus` at `−2`, `ePlus` at `2`) are `(B(∓2)e₁, (1/81)e₁)` for `(0,e₁)` and `((e₁,0),(e₁,0))`
for `(e₁,0)`; left/right readings are related by the actual transition on the overlap. -/
def ControlCompactT : Prop :=
  gamma 2 ∉ eMinus.source ∧ gamma (-2) ∉ ePlus.source ∧
  chartAt E4 (gamma 0) = ePlus ∧ SG22Spec.z0 (E := E4) gamma 0 = (0, StrictC2.ev 0) ∧
  zT 0 = (0, StrictC2.ev 0) ∧ zV 0 = (0, StrictC2.ev 0) ∧
  StrictC2.a 2 = 9 ∧ StrictC2.a (-2) = 9 ∧ 0 < Bint 2 ∧ Bint (-2) < 0 ∧
  ∃ (L R : ℝ) (V : Set (E4 × E4)) (C : E4 × E4 → ℝ → Carrier),
    FamilyProps S gamma univ (-2) 2 0 L R V C ∧ VariationProps S gamma univ (-2) 2 0 L R V C ∧
    RealizationProps S gamma univ (-2) 2 0 L R V C ∧ EndpointProps S gamma univ (-2) 2 0 L R V C ∧
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zT s ∈ V ∧ ∀ t ∈ Ioo L R, C (zT s) t = famT s t) ∧
    (∀ t ∈ Ioo L R, varField (fun s => C (zT s)) t = tJ t ∧
      S.covDA gamma (varField fun s => C (zT s)) t =
        physField gamma (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
    (∀ t ∈ Ioo L R, t < 1 → fderiv ℝ (fun q => phaseRead eMinus C q t) (zT 0)
      (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
    (∀ t ∈ Ioo L R, -1 < t → fderiv ℝ (fun q => phaseRead ePlus C q t) (zT 0)
      (StrictC2.ev 1, 0) = (StrictC2.ev 1, 0)) ∧
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zV s ∈ V) ∧
    (∀ t ∈ Ioo L R,
      varField (fun s => C (zV s)) t = physField gamma (fun r => Bint r • StrictC2.ev 1) t ∧
      S.covDA gamma (varField fun s => C (zV s)) t =
        physField gamma
          (fun r => ((StrictC2.a r ^ 2)⁻¹ + StrictC2.da r / StrictC2.a r * Bint r) •
            StrictC2.ev 1) t) ∧
    (∀ t ∈ Ioo L R, t < 1 → fderiv ℝ (fun q => phaseRead eMinus C q t) (zV 0)
      (0, StrictC2.ev 1) = (Bint t • StrictC2.ev 1, (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1)) ∧
    (∀ t ∈ Ioo L R, -1 < t → fderiv ℝ (fun q => phaseRead ePlus C q t) (zV 0)
      (0, StrictC2.ev 1) = (Bint t • StrictC2.ev 1, (StrictC2.a t ^ 2)⁻¹ • StrictC2.ev 1)) ∧
    (∀ t ∈ Ioo L R, ∀ i : Fin 3,
      S.jacobiMatA gamma tFrame (fun _ => varField fun s => C (zV s)) t i 0 =
        (if i = 0 then StrictC2.a t * Bint t else 0) ∧
      S.jacobiMatA' gamma tFrame (fun _ => varField fun s => C (zV s)) t i 0 =
        (if i = 0 then StrictC2.da t * Bint t + (StrictC2.a t)⁻¹ else 0)) ∧
    fderiv ℝ (fun z => (eMinus (C z (-2)), ePlus (C z 2))) (zV 0) (0, StrictC2.ev 1) =
      (Bint (-2) • StrictC2.ev 1, Bint 2 • StrictC2.ev 1) ∧
    fderiv ℝ (fun z => (phaseRead eMinus C z (-2), phaseRead ePlus C z 2)) (zV 0)
        (0, StrictC2.ev 1) =
      ((Bint (-2) • StrictC2.ev 1, (1 / 81 : ℝ) • StrictC2.ev 1),
        (Bint 2 • StrictC2.ev 1, (1 / 81 : ℝ) • StrictC2.ev 1)) ∧
    fderiv ℝ (fun z => (phaseRead eMinus C z (-2), phaseRead ePlus C z 2)) (zT 0)
        (StrictC2.ev 1, 0) = ((StrictC2.ev 1, 0), (StrictC2.ev 1, 0)) ∧
    ∀ z ∈ V, ∀ t ∈ Ioo (-1 : ℝ) 1, C z t ∈ eMinus.source → C z t ∈ ePlus.source →
      phaseRead ePlus C z t = (transition eMinus ePlus (phaseRead eMinus C z t).1,
        fderiv ℝ (transition eMinus ePlus) (phaseRead eMinus C z t).1 (phaseRead eMinus C z t).2)

/-- §6 nonzero null controls along `gammaN` on `[-2,2]`: neither given chart contains it; datum
`(0, e₀+e₂) = zN 0`; the general compact-segment family contains `famN` on the whole `J`
(variation `nJ`, covariant derivative physical `(a′/a)e₁`), and the actual endpoint phase
derivative for `(e₁,0)` is `((e₁,0),(e₁,0))`. -/
def ControlCompactN : Prop :=
  gammaN 2 ∉ eMinus.source ∧ gammaN (-2) ∉ ePlus.source ∧
  chartAt E4 (gammaN 0) = ePlus ∧
  SG22Spec.z0 (E := E4) gammaN 0 = (0, StrictC2.ev 0 + StrictC2.ev 2) ∧
  zN 0 = (0, StrictC2.ev 0 + StrictC2.ev 2) ∧
  ∃ (L R : ℝ) (V : Set (E4 × E4)) (C : E4 × E4 → ℝ → Carrier),
    FamilyProps S gammaN univ (-2) 2 0 L R V C ∧ VariationProps S gammaN univ (-2) 2 0 L R V C ∧
    RealizationProps S gammaN univ (-2) 2 0 L R V C ∧
    EndpointProps S gammaN univ (-2) 2 0 L R V C ∧
    (∃ δ > (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, zN s ∈ V ∧ ∀ t ∈ Ioo L R, C (zN s) t = famN s t) ∧
    (∀ t ∈ Ioo L R, varField (fun s => C (zN s)) t = nJ t ∧
      S.covDA gammaN (varField fun s => C (zN s)) t =
        physField gammaN (fun r => (StrictC2.da r / StrictC2.a r) • StrictC2.ev 1) t) ∧
    fderiv ℝ (fun z => (phaseRead eMinus C z (-2), phaseRead ePlus C z 2)) (zN 0)
        (StrictC2.ev 1, 0) = ((StrictC2.ev 1, 0), (StrictC2.ev 1, 0))

/-! ### §7 negative controls -/

/-- §7.1 chart boundary is not space-time incompleteness: the SG-19 `control_chartBoundary`
content (the `eMinus` coordinate geodesic has maximal coordinate domain `Iio 1`, while `gamma`
is an actual space-time geodesic on all of `ℝ` and leaves `eMinus.source` at `1`), `ePlus`
likewise misses `gamma` for `t ≤ −1`, `[-2,2] ⊄ Iio 1`, and the general family nevertheless
exists across `[-2,2]`. -/
def NegativeChartBoundary : Prop :=
  ((S.metric eMinus eMinus_mem).IsGeodesic StrictC2.gam (Iio 1) ∧
    (∀ (c : ℝ → E4) (J : Set ℝ), (S.metric eMinus eMinus_mem).IsGeodesic c J → Iio 1 ⊆ J →
      EqOn c StrictC2.gam (Iio 1) → J ⊆ Iio 1) ∧
    (∀ s : ℝ, s < 1 → eMinus (gamma s) = StrictC2.gam s) ∧
    S.IsSpacetimeGeodesic gamma univ ∧
    (∀ s : ℝ, 1 ≤ s → gamma s ∉ eMinus.source)) ∧
  (∀ s : ℝ, s ≤ -1 → gamma s ∉ ePlus.source) ∧
  ¬ Icc (-2 : ℝ) 2 ⊆ Iio 1 ∧
  ∃ (L R : ℝ) (V : Set (E4 × E4)) (C : E4 × E4 → ℝ → Carrier),
    FamilyProps S gamma univ (-2) 2 0 L R V C

end Control

section Half

open HalfSpace

/-- §7.2 **no common whole-`ℝ` strip** in the actual flat open half-space `X = {x₁ < 1}`: its
single chart has target the true half-space `U ≠ ℝ⁴`, metric `η`, actual `Γ = 0`, time field
`e₀`; `γ(t) = t e₀` is an actual unit-timelike space-time geodesic on all of `ℝ`; the velocities
`e₀ + s e₁` (`|s| < 1`) are timelike; every actual geodesic from `γ 0` with velocity
`e₀ + s e₁` has coordinates `t (e₀ + s e₁)` on its whole domain, hence `s t < 1` there; for
`s ≠ 0` none is defined on all of `ℝ`; so no `δ > 0` and family `F` have all slices `|s| < δ`
actual whole-`ℝ` geodesics with these initial data (no joint regularity assumed); while for any
compact `[a,b] ∋ 0` the general compact-segment family exists. -/
def NegativeHalfspace : Prop :=
  (∀ (e : OpenPartialHomeomorph HX E4) (he : e ∈ atlas E4 HX), e = chart ∧ e.source = univ ∧
    e.target = HalfSpace.U ∧ (SH.metric e he).g = (fun _ => Minkowski.eta) ∧
    (SH.metric e he).Γ = (fun _ => 0) ∧ SH.timeField e he = (fun _ => StrictC2.ev 0)) ∧
  HalfSpace.U ≠ univ ∧
  SH.IsSpacetimeGeodesic gammaH univ ∧
  (∀ t : ℝ, SH.gA gammaH (vel gammaH) (vel gammaH) t = -1) ∧
  (∀ s : ℝ, |s| < 1 →
    Minkowski.eta (StrictC2.ev 0 + s • StrictC2.ev 1) (StrictC2.ev 0 + s • StrictC2.ev 1) < 0) ∧
  (∀ (s : ℝ) (σ : ℝ → HX) (K : Set ℝ), SH.IsSpacetimeGeodesic σ K → 0 ∈ K →
    σ 0 = gammaH 0 → vel (E := E4) σ 0 = StrictC2.ev 0 + s • StrictC2.ev 1 →
    ∀ t ∈ K, chart (σ t) = t • (StrictC2.ev 0 + s • StrictC2.ev 1) ∧ s * t < 1) ∧
  (∀ s : ℝ, s ≠ 0 → ¬ ∃ σ : ℝ → HX, SH.IsSpacetimeGeodesic σ univ ∧ σ 0 = gammaH 0 ∧
    vel (E := E4) σ 0 = StrictC2.ev 0 + s • StrictC2.ev 1) ∧
  (¬ ∃ δ > (0 : ℝ), ∃ F : ℝ → ℝ → HX, ∀ s ∈ Ioo (-δ) δ,
    SH.IsSpacetimeGeodesic (F s) univ ∧ F s 0 = gammaH 0 ∧
      vel (E := E4) (F s) 0 = StrictC2.ev 0 + s • StrictC2.ev 1) ∧
  ∀ a b : ℝ, a ≤ 0 → 0 ≤ b →
    ∃ (L R : ℝ) (V : Set (E4 × E4)) (C : E4 × E4 → ℝ → HX),
      FamilyProps SH gammaH univ a b 0 L R V C

end Half

end SG22Spec

end SingularityLab.Geometry
