import SingularityLab.Geometry.StressTensor
import SingularityLab.Geometry.NullHalfAverage

/-!
# SG-10 B: matter contractions along a curve and the matter averaged conditions

Along an actual curve `γ` the matter form and its metric trace are read in the preferred chart:

* `matterFormA γ V W t = T(γ t)(V t, W t)`,
* `traceTA γ t = tr_g T` at `γ t`,
* `fluxT γ t = T(γ t)(γ',γ')` — the **unscaled** null flux.

None of these mentions `Ric`.  The two matter averaged conditions are defined directly from these
`T`-expressions, never as aliases of a Ricci average, and are then proved equivalent to the SG-05/06
geometric conditions **under the full Einstein equation and `κ > 0`**.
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

/-- **Matter bilinear form along a curve**, read in the preferred chart. -/
noncomputable def matterFormA (T : StressTensorField (E := E) (X := X)) (γ : ℝ → X)
    (V W : ℝ → E) (t : ℝ) : ℝ :=
  T.T (chartAt E (γ t)) (chart_mem_atlas E (γ t)) (chartAt E (γ t) (γ t)) (V t) (W t)

/-- **Metric trace of the matter form along a curve**, read in the preferred chart. -/
noncomputable def traceTA (T : StressTensorField (E := E) (X := X)) (γ : ℝ → X) (t : ℝ) : ℝ :=
  S.traceT T (chartAt E (γ t)) (chart_mem_atlas E (γ t)) (chartAt E (γ t) (γ t))

/-- **Unscaled null flux** `F_T(γ,t) = T(γ',γ')`. -/
noncomputable def fluxT (T : StressTensorField (E := E) (X := X)) (γ : ℝ → X) (t : ℝ) : ℝ :=
  matterFormA T γ (vel γ) (vel γ) t

/-- The integrand of the **timelike** matter averaged condition. -/
noncomputable def timelikeMatterIntegrand (T : StressTensorField (E := E) (X := X)) (κ Λ : ℝ)
    (γ : ℝ → X) : ℝ → ℝ :=
  fun t => κ * (fluxT T γ t + S.traceTA T γ t / 2) - Λ

/-- **Timelike matter plateau average**: along every complete affinely parametrised future
timelike space-time geodesic with `g(γ',γ') = −1`, the function
`κ(F_T + tr T_A/2) − Λ` satisfies `PlateauAverageNonneg`. -/
def TimelikeMatterPlateauAverage (T : StressTensorField (E := E) (X := X)) (κ Λ : ℝ) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = -1) →
    PlateauAverageNonneg (S.timelikeMatterIntegrand T κ Λ G)

/-- **Null matter plateau average**: along every complete affinely parametrised future null
space-time geodesic, the **unscaled** flux `F_T` satisfies `PlateauAverageNonneg`. -/
def NullMatterPlateauAverage (T : StressTensorField (E := E) (X := X)) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → PlateauAverageNonneg (fluxT T G)

variable {S}
variable {T : StressTensorField (E := E) (X := X)}

/-! ### Plateau scaling lemmas (used by the matter–Ricci equivalences) -/

theorem plateauQ_const_mul (r : ℝ → ℝ) (κ : ℝ) (t₀ R : ℝ) :
    MatrixODE.plateauQ (fun t => κ * r t) t₀ R = κ * MatrixODE.plateauQ r t₀ R := by
  simp only [MatrixODE.plateauQ]
  rw [show (fun t => MatrixODE.bumpAt t₀ R t ^ 2 * (κ * r t)) =
      (fun t => κ * (MatrixODE.bumpAt t₀ R t ^ 2 * r t))
    from funext fun t => by ring]
  exact intervalIntegral.integral_const_mul κ _

theorem plateauAverageNonneg_pos_mul {r : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : MatrixODE.PlateauAverageNonneg r) : MatrixODE.PlateauAverageNonneg (fun t => κ * r t) := by
  intro t₀ ε hε
  obtain ⟨R₀, hR₀, hR⟩ := h t₀ (ε / κ) (div_pos hε hκ)
  refine ⟨R₀, hR₀, fun R hRR₀ => ?_⟩
  rw [plateauQ_const_mul]
  have h1 : -(ε / κ) ≤ MatrixODE.plateauQ r t₀ R := hR R hRR₀
  have := mul_le_mul_of_nonneg_left h1 hκ.le
  rw [mul_neg, mul_div_cancel₀ ε hκ.ne'] at this
  linarith

/-- From a `κ`-scaled condition, divide by `κ > 0` to recover the unscaled one. -/
theorem plateauAverageNonneg_pos_div {r : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : MatrixODE.PlateauAverageNonneg (fun t => κ * r t)) :
    MatrixODE.PlateauAverageNonneg r := by
  intro t₀ ε hε
  obtain ⟨R₀, hR₀, hR⟩ := h t₀ (ε * κ) (by positivity)
  refine ⟨R₀, hR₀, fun R hRR₀ => ?_⟩
  have h1 : -(ε * κ) ≤ MatrixODE.plateauQ (fun t => κ * r t) t₀ R := hR R hRR₀
  rw [plateauQ_const_mul] at h1
  have : -ε ≤ MatrixODE.plateauQ r t₀ R := by
    have : κ * MatrixODE.plateauQ r t₀ R ≥ -(ε * κ) := h1
    nlinarith [hκ.le]
  linarith

/-! ### EFE contractions of the matter form -/

/-- Under the full Einstein equation, the matter **null contraction** equals the Ricci contraction:
`κ T(k,k) = Ric(k,k)` when `g(k,k) = 0`. -/
theorem fluxT_eq_ricA_null {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (_hy : y ∈ (S.metric e he).U) {κ Λ : ℝ}
    (hefe : S.EinsteinEquationAt T κ Λ e he y) (v : E)
    (hnull : (S.metric e he).g y v v = 0) :
    κ * T.T e he y v v = (S.metric e he).ricci y v v := by
  have h := hefe v v
  rw [hnull] at h
  linarith

/-- Under the full Einstein equation, the matter **unit timelike contraction**:
`Ric(u,u) = κ (T(u,u) + tr T/2) − Λ` when `g(u,u) = −1`. -/
theorem ricA_eq_matterTimelike {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (hy : y ∈ (S.metric e he).U) {κ Λ : ℝ}
    (hefe : S.EinsteinEquationAt T κ Λ e he y) (v : E)
    (hunit : (S.metric e he).g y v v = -1) :
    (S.metric e he).ricci y v v =
      κ * (T.T e he y v v + S.traceT T e he y / 2) - Λ := by
  have h := hefe v v
  rw [hunit] at h
  have hsc := S.scalar_of_einsteinAt T (Fact.out) hy hefe
  rw [hsc] at h
  linarith

/-! ### Equivalence of the null matter and null Ricci averages under EFE and κ > 0 -/

/-- **Null matter average → null Ricci average under EFE and κ > 0.** -/
theorem NullMatterPlateauAverage.implies_nullPlateauAverage {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ)
    (h : S.NullMatterPlateauAverage T) : S.NullPlateauAverage := by
  intro G hG hC hnull
  have hm : MatrixODE.PlateauAverageNonneg (fluxT T G) := h G hG hC hnull
  have heq : ∀ t, S.ricA G t = κ * fluxT T G t := by
    intro t
    have hy := S.met_mem_U (G t)
    have hefe_t := hefe (chartAt E (G t)) (chart_mem_atlas E (G t))
      (chartAt E (G t) (G t)) hy
    have hnull_v : (S.met (G t)).g (chartAt E (G t) (G t)) (vel G t) (vel G t) = 0 :=
      hnull t
    have key := S.fluxT_eq_ricA_null hy hefe_t (vel G t) hnull_v
    show S.ricA G t = κ * fluxT T G t
    simp only [ricA, met, fluxT, matterFormA]
    linarith [key]
  rw [show S.ricA G = fun t => κ * fluxT T G t from funext heq]
  exact plateauAverageNonneg_pos_mul hκ hm

/-- **Null Ricci average → null matter average under EFE and κ > 0.** -/
theorem NullPlateauAverage.implies_nullMatterPlateauAverage {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ)
    (h : S.NullPlateauAverage) : S.NullMatterPlateauAverage T := by
  intro G hG hC hnull
  have hric : MatrixODE.PlateauAverageNonneg (S.ricA G) := h G hG hC hnull
  have heq : ∀ t, S.ricA G t = κ * fluxT T G t := by
    intro t
    have hy := S.met_mem_U (G t)
    have hefe_t := hefe (chartAt E (G t)) (chart_mem_atlas E (G t))
      (chartAt E (G t) (G t)) hy
    have hnull_v : (S.met (G t)).g (chartAt E (G t) (G t)) (vel G t) (vel G t) = 0 :=
      hnull t
    have key := S.fluxT_eq_ricA_null hy hefe_t (vel G t) hnull_v
    show S.ricA G t = κ * fluxT T G t
    simp only [ricA, met, fluxT, matterFormA]
    linarith [key]
  rw [show S.ricA G = fun t => κ * fluxT T G t from funext heq] at hric
  exact plateauAverageNonneg_pos_div hκ hric

/-- **Equivalence of the null matter and null Ricci averages under EFE and κ > 0.** -/
theorem nullMatter_iff_nullPlateau {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) :
    S.NullMatterPlateauAverage T ↔ S.NullPlateauAverage :=
  ⟨fun h => h.implies_nullPlateauAverage hκ hefe,
   fun h => h.implies_nullMatterPlateauAverage hκ hefe⟩


/-! ### Timelike matter average and time reversal -/

/-- Under the full Einstein equation, along a curve with `g(γ',γ') = -1` the Ricci integrand equals
the independently defined matter integrand `κ (F_T + tr T_A / 2) − Λ`. -/
theorem ricA_eq_timelikeMatterIntegrand {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ)
    {γ : ℝ → X} (hunit : ∀ t, S.gA γ (vel γ) (vel γ) t = -1) (t : ℝ) :
    S.ricA γ t = S.timelikeMatterIntegrand T κ Λ γ t := by
  have hy := S.met_mem_U (γ t)
  have hefe_t := hefe (chartAt E (γ t)) (chart_mem_atlas E (γ t)) (chartAt E (γ t) (γ t)) hy
  have hu : (S.met (γ t)).g (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t) = -1 := hunit t
  have key := S.ricA_eq_matterTimelike hy hefe_t (vel γ t) hu
  simp only [ricA, met, timelikeMatterIntegrand, fluxT, matterFormA, traceTA]
  linarith [key]

/-- **Timelike matter average → timelike Ricci average** under the full Einstein equation.  Curves
that are not unit speed are handled by `timelikePlateauAverage_iff_unit`. -/
theorem TimelikeMatterPlateauAverage.implies_timelikePlateauAverage {κ Λ : ℝ}
    (hefe : S.EinsteinEquation T κ Λ) (h : S.TimelikeMatterPlateauAverage T κ Λ) :
    S.TimelikePlateauAverage := by
  rw [timelikePlateauAverage_iff_unit]
  intro G hG hT hunit
  rw [show S.ricA G = S.timelikeMatterIntegrand T κ Λ G from
    funext (S.ricA_eq_timelikeMatterIntegrand hefe hunit)]
  exact h G hG hT hunit

/-- **Timelike Ricci average → timelike matter average** under the full Einstein equation. -/
theorem TimelikePlateauAverage.implies_timelikeMatterPlateauAverage {κ Λ : ℝ}
    (hefe : S.EinsteinEquation T κ Λ) (h : S.TimelikePlateauAverage) :
    S.TimelikeMatterPlateauAverage T κ Λ := by
  intro G hG hT hunit
  rw [← show S.ricA G = S.timelikeMatterIntegrand T κ Λ G from
    funext (S.ricA_eq_timelikeMatterIntegrand hefe hunit)]
  exact h G hG hT

/-- **Equivalence of the timelike matter and timelike Ricci averages** under the full Einstein
equation. -/
theorem timelikeMatter_iff_timelikePlateau {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) :
    S.TimelikeMatterPlateauAverage T κ Λ ↔ S.TimelikePlateauAverage :=
  ⟨fun h => h.implies_timelikePlateauAverage hefe,
   fun h => h.implies_timelikeMatterPlateauAverage hefe⟩

/-- Time reversal keeps the chart metrics, so the full Einstein equation for the same `T`, `κ`, `Λ`
is unchanged (no sign change of `T` or `Λ`). -/
theorem einsteinEquation_rev_iff {κ Λ : ℝ} :
    S.rev.EinsteinEquation T κ Λ ↔ S.EinsteinEquation T κ Λ := Iff.rfl

end LorentzSpacetime

end SingularityLab.Geometry
