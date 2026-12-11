import SingularityLab.Geometry.ScalarStress
import SingularityLab.Geometry.MatterConvergence
import SingularityLab.Geometry.HalfLineHP
import SingularityLab.Geometry.MatterBudgetHP

/-!
# SG-11 B: scalar contractions, the scalar timelike average and the two HP roots

From the **full** Einstein equation for the independently defined stress `T_{φ,U}` we derive,
at every chart-domain point and for all `v, w`,

  `Ric(v,w) = κ dφ(v) dφ(w) + (κ U(φ) + Λ) g(v,w)`.

Hence the null contraction is `Ric(k,k) = κ (dφ k)²` (non-negative for `κ ≥ 0`, giving the
original `NullRicciConvergence` pointwise) and the unit-timelike contraction is
`Ric(u,u) = κ ((dφ u)² − U(φ)) − Λ`.

The **scalar timelike average** is stated without any Ricci tensor and without any free
covector: along every complete future-timelike unit affine space-time geodesic `G`,
`t ↦ κ((φ∘G)'(t)² − U(φ(G t))) − Λ` satisfies `PlateauAverageNonneg`.  Under the scalar EFE it is
equivalent to the original `TimelikePlateauAverage` (no sign assumption on `U`, `Λ` kept).

Two roots, neither using the Klein–Gordon equation:

* **minimal root** — `κ ≥ 0`, scalar EFE, chronology, scalar timelike average, `CausalGeneric`,
  `HPTrappingCondition` ⇒ `¬ IsCausallyComplete`; the null input is the *proved* scalar NCC, fed
  through the existing `NullRicciConvergence → NullHalfLinePlateauAverage` bridge and SG-06.
* **matter root (`κ > 0`)** — the same conclusion through SG-10's `hawking_penrose_matterBudget`,
  with the budget supplied by the derived NCC rather than by a new assumption field.

The averaged condition quantifies over all of `ℝ` and is vacuous when no complete timelike
geodesic exists; nothing here claims a new solution of the field equations.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

variable (S : LorentzSpacetime E X)

/-- **The scalar Einstein equation**: the full Einstein equation for the independently defined
stress `T_{φ,U}`.  No Ricci identity is substituted for it. -/
def ScalarEinsteinEquation (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) (κ Λ : ℝ) : Prop :=
  S.EinsteinEquation (S.scalarStress φ U) κ Λ

variable {S}

/-- The chart value of `T_{φ,U}` is the chart potential stress. -/
theorem scalarStress_chart_eq (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ (S.metric e he).U) :
    (S.scalarStress φ U).T e he y = S.scalarStressChart φ U e he y := by
  simp only [scalarStress, scalarStressT, dif_pos hy]

/-- **Metric trace of the scalar stress** in a chart: `tr_g T_{φ,U} = −n − 4U(φ)`. -/
theorem traceT_scalarStress (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ (S.metric e he).U) :
    S.traceT (S.scalarStress φ U) e he y =
      -(S.metric e he).nGCovect y (φ.dform e y) - 4 * U (φ.toFun (e.symm y)) := by
  show (S.metric e he).traceG y ((S.scalarStress φ U).T e he y) = _
  rw [S.scalarStress_chart_eq φ U e he hy]
  simp only [scalarStressChart]
  rw [← (S.metric e he).potentialStress_eq y (φ.dform e y) (U (φ.toFun (e.symm y)))]
  exact (S.metric e he).traceG_potentialStress hy (Fact.out : Module.finrank ℝ E = 4) _ _

/-- The **trace-reversed** contribution of `T_{φ,U}` in a chart: `T − (tr T/2) g = dφ⊗dφ + U g`. -/
theorem scalarStress_traceReversed (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E}
    (hy : y ∈ (S.metric e he).U) (v w : E) :
    (S.scalarStress φ U).T e he y v w -
        (S.traceT (S.scalarStress φ U) e he y / 2) * (S.metric e he).g y v w =
      φ.dform e y v * φ.dform e y w +
        U (φ.toFun (e.symm y)) * (S.metric e he).g y v w := by
  have h4 : Module.finrank ℝ E = 4 := Fact.out
  rw [S.scalarStress_chart_eq φ U e he hy, S.traceT_scalarStress φ U e he hy]
  simp only [scalarStressChart]
  rw [← (S.metric e he).potentialStress_eq y (φ.dform e y) (U (φ.toFun (e.symm y)))]
  rw [← (S.metric e he).traceG_potentialStress hy h4 (φ.dform e y) (U (φ.toFun (e.symm y)))]
  exact (S.metric e he).traceReversed_potentialStress hy h4 _ _ v w

/-- **The scalar contraction identity**, from the full scalar EFE. -/
theorem ricci_eq_scalar {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hefe : S.ScalarEinsteinEquation φ U κ Λ) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ (S.metric e he).U) (v w : E) :
    (S.metric e he).ricci y v w =
      κ * (φ.dform e y v * φ.dform e y w + U (φ.toFun (e.symm y)) * (S.metric e he).g y v w) +
        Λ * (S.metric e he).g y v w := by
  have h4 : Module.finrank ℝ E = 4 := Fact.out
  have hrev := S.ricci_eq_traceReversed (T := S.scalarStress φ U) h4 hy
    (hefe e he y hy) v w
  rw [hrev, S.scalarStress_traceReversed φ U e he hy]

/-- **Null contraction of the scalar field**: `Ric(k,k) = κ (dφ k)²` at a chart point. -/
theorem ricci_eq_scalar_null {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hefe : S.ScalarEinsteinEquation φ U κ Λ) (e : OpenPartialHomeomorph X E)
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ (S.metric e he).U) {k : E}
    (hk : (S.metric e he).g y k k = 0) :
    (S.metric e he).ricci y k k = κ * ((φ.dform e y) k) ^ 2 := by
  rw [S.ricci_eq_scalar hefe e he hy k k, hk]
  ring

/-- **Pointwise NCC from the scalar EFE and `κ ≥ 0`** in the preferred chart. -/
theorem scalar_null_ricci_nonneg {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (x : X) (v : E)
    (hv : (S.met x).g (chartAt E x x) v v = 0) :
    0 ≤ (S.met x).ricci (chartAt E x x) v v := by
  have h := S.ricci_eq_scalar_null hefe (chartAt E x) (chart_mem_atlas E x) (S.met_mem_U x) hv
  show 0 ≤ (S.metric (chartAt E x) (chart_mem_atlas E x)).ricci (chartAt E x x) v v
  rw [h]
  exact mul_nonneg hκ (sq_nonneg _)

/-- **The original null convergence condition** follows from the scalar EFE when `κ ≥ 0`.
No genericity, no exit, no budget, and no Klein–Gordon equation is used. -/
theorem scalar_nullRicciConvergence {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) : S.NullRicciConvergence :=
  fun x v _ hnull => S.scalar_null_ricci_nonneg hκ hefe x v hnull

/-! ### The scalar timelike average -/

/-- The **scalar timelike integrand**: `κ((φ∘G)'(t)² − U(φ(G t))) − Λ`.  It mentions neither the
Ricci tensor nor any free covector. -/
noncomputable def scalarTimelikeIntegrand (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    (κ Λ : ℝ) (G : ℝ → X) : ℝ → ℝ :=
  fun t => κ * ((deriv (fun s => φ.toFun (G s)) t) ^ 2 - U (φ.toFun (G t))) - Λ

/-- **The scalar timelike plateau average**: along every complete future-timelike unit affine
space-time geodesic, the scalar integrand satisfies `PlateauAverageNonneg`.  Nothing about `Ric`
enters its statement. -/
def ScalarTimelikePlateauAverage (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) (κ Λ : ℝ) :
    Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = -1) →
    PlateauAverageNonneg (scalarTimelikeIntegrand φ U κ Λ G)

/-- Along a full-`ℝ` geodesic at a unit-timelike point, the scalar integrand is the Ricci
contraction.  This is the **only** place the curvature is identified with the scalar data. -/
theorem ricA_eq_scalarTimelikeIntegrand {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hefe : S.ScalarEinsteinEquation φ U κ Λ) {G : ℝ → X}
    (hG : S.IsSpacetimeGeodesic G univ) (hunit : ∀ t, S.gA G (vel G) (vel G) t = -1) (t : ℝ) :
    S.ricA G t = scalarTimelikeIntegrand φ U κ Λ G t := by
  have hy := S.met_mem_U (G t)
  have hval := S.ricci_eq_scalar hefe (chartAt E (G t)) (chart_mem_atlas E (G t)) hy
    (vel G t) (vel G t)
  have hderiv : deriv (fun s => φ.toFun (G s)) t =
      φ.dform (chartAt E (G t)) (chartAt E (G t) (G t)) (vel G t) :=
    S.scalarDeriv_geodesic φ hG t
  have hgt : (S.metric (chartAt E (G t)) (chart_mem_atlas E (G t))).g
      (chartAt E (G t) (G t)) (vel G t) (vel G t) = -1 := hunit t
  have hphival : φ.toFun ((chartAt E (G t)).symm (chartAt E (G t) (G t))) = φ.toFun (G t) := by
    rw [(chartAt E (G t)).left_inv (mem_chart_source E (G t))]
  simp only [ricA, met, scalarTimelikeIntegrand]
  rw [hval, hgt, hphival, hderiv]
  ring

/-- **The scalar timelike average is the original timelike plateau average** under the scalar EFE.
No sign condition on `U`, and the cosmological term is kept. -/
theorem scalarTimelike_iff_timelikePlateau {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hefe : S.ScalarEinsteinEquation φ U κ Λ) :
    S.ScalarTimelikePlateauAverage φ U κ Λ ↔ S.TimelikePlateauAverage := by
  rw [timelikePlateauAverage_iff_unit]
  constructor
  · intro h G hG hT hunit
    rw [show S.ricA G = scalarTimelikeIntegrand φ U κ Λ G from
      funext (S.ricA_eq_scalarTimelikeIntegrand hefe hG hunit)]
    exact h G hG hT hunit
  · intro h G hG hT hunit
    rw [← show S.ricA G = scalarTimelikeIntegrand φ U κ Λ G from
      funext (S.ricA_eq_scalarTimelikeIntegrand hefe hG hunit)]
    exact h G hG hT hunit

end LorentzSpacetime

end SingularityLab.Geometry
