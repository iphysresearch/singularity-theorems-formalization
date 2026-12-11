import SingularityLab.Geometry.ScalarConvergence
import SingularityLab.Geometry.MatterBudgetHP

/-!
# SG-11 B: the two HP roots for the scalar field

**Minimal root.**  `κ ≥ 0`, the full scalar Einstein equation, chronology, the scalar timelike
average, causal genericity and the original `HPTrappingCondition` imply causal geodesic
incompleteness.  The only curvature input on the null side is the *proved* scalar NCC
(`ScalarEinsteinEquation` + `κ ≥ 0` ⇒ `NullRicciConvergence`), pushed through the existing
`NullRicciConvergence → NullHalfLinePlateauAverage` bridge into SG-06.  No Klein–Gordon equation,
no trapping-surface budget and no new assumption field is used.

**Second route (`κ > 0`).**  The same conclusion re-derived through SG-10's
`hawking_penrose_matterBudget`.  The two matter averages it needs are *proved* for the scalar stress
`T_{φ,U}`, not assumed: the null flux is `(dφ k)² ≥ 0` pointwise, and the timelike integrand is
exactly `κ((φ∘G)'² − U(φ)) − Λ`, so the scalar average supplies it.  The matter trigger
`HPMatterBudgetTrappingCondition` is the SG-10 object.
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
variable {S}

/-! ### Binding the scalar stress to the SG-10 matter averages -/

/-- The null flux of the scalar stress is the squared scalar differential. -/
theorem fluxT_scalarStress_null (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ)
    {G : ℝ → X} (hnull : ∀ t, S.gA G (vel G) (vel G) t = 0) (t : ℝ) :
    fluxT (S.scalarStress φ U) G t =
      ((φ.dform (chartAt E (G t)) (chartAt E (G t) (G t))) (vel G t)) ^ 2 := by
  have hy := S.met_mem_U (G t)
  have hT := S.scalarStress_chart_eq φ U (chartAt E (G t)) (chart_mem_atlas E (G t)) hy
  have hgt : (S.metric (chartAt E (G t)) (chart_mem_atlas E (G t))).g
      (chartAt E (G t) (G t)) (vel G t) (vel G t) = 0 := hnull t
  simp only [fluxT, matterFormA, hT, scalarStressChart, LorentzMetric.potentialStressOf_apply]
    at hgt ⊢
  rw [hgt]
  ring

/-- **The SG-10 null matter average holds for the scalar stress**, because the flux is a square. -/
theorem nullMatterPlateauAverage_scalarStress (φ : ScalarField (E := E) (X := X)) (U : ℝ → ℝ) :
    S.NullMatterPlateauAverage (S.scalarStress φ U) := by
  intro G _ _ hnull
  apply plateauAverageNonneg_of_nonneg
  intro t
  rw [S.fluxT_scalarStress_null φ U hnull t]
  exact sq_nonneg _

/-- The timelike integrand of the scalar stress, at a unit-timelike point, is the scalar one. -/
theorem timelikeMatterIntegrand_scalarStress {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hefe : S.ScalarEinsteinEquation φ U κ Λ) {G : ℝ → X}
    (hG : S.IsSpacetimeGeodesic G univ) (hunit : ∀ t, S.gA G (vel G) (vel G) t = -1) :
    S.timelikeMatterIntegrand (S.scalarStress φ U) κ Λ G =
      scalarTimelikeIntegrand φ U κ Λ G := by
  funext t
  rw [← S.ricA_eq_timelikeMatterIntegrand (T := S.scalarStress φ U) hefe hunit t]
  exact S.ricA_eq_scalarTimelikeIntegrand hefe hG hunit t

/-- **The scalar timelike average supplies the SG-10 timelike matter average** for `T_{φ,U}`. -/
theorem TimelikeMatterPlateauAverage_scalarStress {φ : ScalarField (E := E) (X := X)}
    {U : ℝ → ℝ} {κ Λ : ℝ} (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) :
    S.TimelikeMatterPlateauAverage (S.scalarStress φ U) κ Λ := by
  intro G hG hT hunit
  rw [S.timelikeMatterIntegrand_scalarStress hefe hG hunit]
  exact havg G hG hT hunit

/-! ### Minimal root -/

/-- **SG-11 minimal scalar root.**  `κ ≥ 0`, the full scalar Einstein equation (for the
independently defined `T_{φ,U}`), chronology, the scalar timelike average, causal genericity and
the original HP trapping alternative imply `¬ IsCausallyComplete`.  The null hypothesis is derived
from the scalar EFE, and no Klein–Gordon equation is used. -/
theorem hawking_penrose_scalar {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) : ¬ S.IsCausallyComplete :=
  hawking_penrose_halfline hchr
    ((S.scalarTimelike_iff_timelikePlateau hefe).1 havg)
    (S.scalar_nullRicciConvergence hκ hefe).nullHalfLinePlateauAverage hgen htrap

/-- **SG-11 minimal scalar root, time-dual trapping data.** -/
theorem hawking_penrose_scalar_dual {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingConditionDual) : ¬ S.IsCausallyComplete :=
  hawking_penrose_halfline_dual hchr
    ((S.scalarTimelike_iff_timelikePlateau hefe).1 havg)
    (S.scalar_nullRicciConvergence hκ hefe).nullHalfLinePlateauAverage hgen htrap

/-- **Finite maximal affine endpoint witness** for the minimal scalar root. -/
theorem hawking_penrose_scalar_witness {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar hκ hefe hchr havg hgen htrap)

/-- Finite maximal affine endpoint witness for the dual scalar root. -/
theorem hawking_penrose_scalar_dual_witness {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar_dual hκ hefe hchr havg hgen htrap)

/-! ### Second route: through the SG-10 matter root -/

/-- **SG-11 scalar root via the SG-10 matter root** (`κ > 0`).  This route really passes through
`hawking_penrose_matterBudget`: both matter averages are *proved* for `T_{φ,U}` and the trigger is
the SG-10 matter trigger.  It is a second, independent path to the same conclusion. -/
theorem hawking_penrose_scalar_matter {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ} {κ Λ : ℝ}
    (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ) (hchr : S.IsChronological)
    (havg : S.ScalarTimelikePlateauAverage φ U κ Λ) (hgen : S.CausalGeneric)
    (htrap : S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_matterBudget (T := S.scalarStress φ U) hκ hefe hchr
    (S.TimelikeMatterPlateauAverage_scalarStress hefe havg)
    (S.nullMatterPlateauAverage_scalarStress φ U) hgen htrap

/-- **SG-11 scalar root via the SG-10 matter root, time-dual trigger.** -/
theorem hawking_penrose_scalar_matter_dual {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric)
    (htrap : S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ) :
    ¬ S.IsCausallyComplete :=
  hawking_penrose_matterBudget_dual (T := S.scalarStress φ U) hκ hefe hchr
    (S.TimelikeMatterPlateauAverage_scalarStress hefe havg)
    (S.nullMatterPlateauAverage_scalarStress φ U) hgen htrap

/-- Finite maximal affine endpoint witness for the matter route. -/
theorem hawking_penrose_scalar_matter_witness {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric) (htrap : S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar_matter hκ hefe hchr havg hgen htrap)

/-- Finite maximal affine endpoint witness for the dual matter route. -/
theorem hawking_penrose_scalar_matter_dual_witness {φ : ScalarField (E := E) (X := X)}
    {U : ℝ → ℝ} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hchr : S.IsChronological) (havg : S.ScalarTimelikePlateauAverage φ U κ Λ)
    (hgen : S.CausalGeneric)
    (htrap : S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T0 : ℝ,
        (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ (IsGLB D T0 ∧ ∀ t ∈ D, T0 < t) :=
  exists_incomplete_end (hawking_penrose_scalar_matter_dual hκ hefe hchr havg hgen htrap)

/-! ### Pointwise sufficient condition -/

/-- **Pointwise sufficient condition for classical comparison**: if `κU(φ) + Λ ≤ 0` at every point
and `κ ≥ 0`, then `Ric(v,v) ≥ 0` for every causal vector (classical comparison then follows from
SG-04/SG-05).  This is a *stronger, pointwise* special case; it does not replace the averaged
version above and is not a new strictness result. -/
theorem scalar_ricci_nonneg_of_potential_bound {φ : ScalarField (E := E) (X := X)} {U : ℝ → ℝ}
    {κ Λ : ℝ} (hκ : 0 ≤ κ) (hefe : S.ScalarEinsteinEquation φ U κ Λ)
    (hU : ∀ x : X, κ * U (φ.toFun x) + Λ ≤ 0) (x : X) (v : E) (hv : S.CCone x v) :
    0 ≤ (S.met x).ricci (chartAt E x x) v v := by
  have hy := S.met_mem_U x
  have hval := S.ricci_eq_scalar hefe (chartAt E x) (chart_mem_atlas E x) hy v v
  have hg : (S.metric (chartAt E x) (chart_mem_atlas E x)).g (chartAt E x x) v v ≤ 0 := hv.2.1
  have hpv : φ.toFun ((chartAt E x).symm (chartAt E x x)) = φ.toFun x := by
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
  have hUx : κ * U (φ.toFun x) + Λ ≤ 0 := hU x
  rw [hpv] at hval
  have hsq : 0 ≤ κ * ((φ.dform (chartAt E x) (chartAt E x x)) v) ^ 2 :=
    mul_nonneg hκ (sq_nonneg _)
  have hcross : 0 ≤ (κ * U (φ.toFun x) + Λ) * ((S.metric (chartAt E x) (chart_mem_atlas E x)).g
      (chartAt E x x) v v) :=
    mul_nonneg_of_nonpos_of_nonpos hUx hg
  show 0 ≤ (S.metric (chartAt E x) (chart_mem_atlas E x)).ricci (chartAt E x x) v v
  rw [hval]
  have hphase : κ * ((φ.dform (chartAt E x) (chartAt E x x)) v *
        (φ.dform (chartAt E x) (chartAt E x x)) v +
          U (φ.toFun x) * ((S.metric (chartAt E x) (chart_mem_atlas E x)).g
            (chartAt E x x) v v)) + Λ * ((S.metric (chartAt E x) (chart_mem_atlas E x)).g
              (chartAt E x x) v v)
      = κ * ((φ.dform (chartAt E x) (chartAt E x x)) v) ^ 2
        + (κ * U (φ.toFun x) + Λ) * ((S.metric (chartAt E x) (chart_mem_atlas E x)).g
            (chartAt E x x) v v) := by ring
  rw [hphase]
  linarith [hsq, hcross]

end LorentzSpacetime

end SingularityLab.Geometry
