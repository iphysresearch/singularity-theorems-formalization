import SingularityLab.Geometry.C2CompactProp

/-!
# SG-26 input definitions (pure constructions): the actual endpoint exponential map

For an arbitrary actual `C²` space-time `S : LorentzSpacetimeC2 E X`, an atlas chart `e` and chart
data `(x, v)` (contract §3):

* `expCurve S e x v` — the SG-22 family member `S.famC e 0 (x, v)`, i.e. the SG-19 maximal
  space-time geodesic with initial point `e.symm x` and actual `e`-velocity `v` at time `0`
  (transported to the preferred chart by the actual `trD`);
* `expPoint S e x v` — its time-`1` point in `X`;
* `expRead S e x v` — the `e`-reading of that same point;
* `endPair S e z` — the two-point map `(x, v) ↦ (x, expRead S e x v)`.

These are total plain definitions: no domain, regularity, invertibility, normal-neighbourhood or
Gauss content is stored in any of them.  Every geometric statement about them is made in
`SG26Spec` on actual legal domains only.
-/

namespace SingularityLab.Geometry

namespace LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X) (e : OpenPartialHomeomorph X E)

/-- (Construction) the actual radial geodesic of the data `(x, v)` in the chart `e`:
the SG-22 family member `S.famC e 0 (x, v)`. -/
noncomputable def expCurve (x v : E) : ℝ → X := S.famC e 0 (x, v)

/-- (Construction) the actual time-`1` endpoint in `X`. -/
noncomputable def expPoint (x v : E) : X := S.expCurve e x v 1

/-- (Construction) the `e`-reading of the actual endpoint. -/
noncomputable def expRead (x v : E) : E := e (S.expPoint e x v)

/-- (Construction) the two-point endpoint map `(x, v) ↦ (x, expRead x v)`. -/
noncomputable def endPair (z : E × E) : E × E := (z.1, S.expRead e z.1 z.2)

end LorentzSpacetimeC2

end SingularityLab.Geometry
