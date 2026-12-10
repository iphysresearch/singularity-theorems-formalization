import SingularityLab.Geometry.NullHalfAverage
import SingularityLab.MatrixODE.AverageIntegral
import SingularityLab.Geometry.MatterConvergence

/-!
# SG-16 B (space-time layer): the common L¹ domain of the curvature integrals

For an arbitrary current `S : LorentzSpacetime E X` we name the honest domain on which the
unweighted Ricci integrals along complete test geodesics are defined:

* `TimelikeRicL1 S`, `NullRicL1 S` (`∀ G` over the *original* quantifier test families
  `IsSpacetimeGeodesic G univ`, future causal velocity, null velocity), requiring
  `Integrable (S.ricA G) volume` for each such `G`;
* the unweighted integral readings `timelikeRicNonneg`, `nullRicNonneg`, `nullRicPastNonneg`,
  `nullRicFutureNonneg`;
* the matter-side domain `NullFluxL1 S T` (independent stress, null flux `fluxT T G`).

These are transparent definitions over the existing `S.ricA`; no limit, average conclusion or
integrability is smuggled into a structure field, and non-integrability is never read as `0`.
-/

namespace SingularityLab.Geometry

open MeasureTheory MatrixODE Set Filter Topology

namespace LorentzSpacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [Fact (Module.finrank ℝ E = 4)]

/-- The `L¹` domain for the timelike test family: every original future complete timelike
geodesic has an integrable Ricci contraction. -/
def TimelikeRicL1 (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
    Integrable (S.ricA G) volume

/-- `∫_ℝ Ric(G',G')` along a timelike test geodesic is non-negative for every original future
complete timelike `G`. -/
def timelikeRicNonneg (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
    0 ≤ total (S.ricA G)

/-- The `L¹` domain for the null test family: every original future complete null geodesic has an
integrable Ricci contraction. -/
def NullRicL1 (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → Integrable (S.ricA G) volume

/-- `∫_ℝ Ric(G',G') ≥ 0` along every original future complete null geodesic. -/
def nullRicNonneg (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → 0 ≤ total (S.ricA G)

/-- Every past half-line integral of `Ric(G',G')` along every original future complete null
geodesic is non-negative. -/
def nullRicPastNonneg (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → ∀ a : ℝ, 0 ≤ pastPart (S.ricA G) a

/-- Every future half-line integral of `Ric(G',G')` along every original future complete null
geodesic is non-negative. -/
def nullRicFutureNonneg (S : LorentzSpacetime E X) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → ∀ a : ℝ, 0 ≤ futurePart (S.ricA G) a

/-- The matter-side `L¹` domain: along every original future complete null geodesic the
independent null flux `T(G',G')` is integrable. -/
def NullFluxL1 (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X)) : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.CCone (G t) (vel G t)) →
    (∀ t, S.gA G (vel G) (vel G) t = 0) → Integrable (fluxT T G) volume

end LorentzSpacetime

end SingularityLab.Geometry
