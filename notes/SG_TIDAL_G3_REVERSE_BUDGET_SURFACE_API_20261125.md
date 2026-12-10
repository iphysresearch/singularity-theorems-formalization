# G3 both time orientations of the null budget and the actual past surface branch

2026-11-25 +08. **NOTCOMPILED. Pure notes proof candidate only.**
No Lean, lake, leanchecker, scanner or validator was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler. The new candidate, this API and the uniquely named
readback metadata are the only writes. The total N definition remains for root to assemble;
this module does not freeze it.

Candidate `notes/SG_TIDAL_G3_REVERSE_BUDGET_SURFACE_20261125.lean.txt`.
Intended module `C2ReverseBudgetSurface`; 13 proposed public declarations.
It imports already actual `C2AffineNullFrame`, `C2FutureNullPlateauBudget`,
`C2PlateauSurfaceCompact`, `C2HP1970PrimaryCurves`, `C2DisconnectionTimeReverse`.
Actual acceptance/root/public-type/axiom receipts are still required.

## Reverse null averages on the same C² spacetime

`C2NullHalfLinePlateauAverage.reverse_c2` starts from the original actual all-complete-future-null
average class of S. Given an actual complete future null test G in revC2 S, it uses the **actual**
curve Γ(t)=G(-t) in S. Its actual affine geodesic equation is transported by the existing C²
nonzero-affine reparametrization theorem. Its actual velocity is

`vel Γ(t) = -vel G(-t)`.

`revC2_cone_vel` and `revC2_null_vel` prove that this same reflected curve is a nonzero future null
test in S; no independent frame or same-spacetime witness is supplied. The quadratic actual Ricci
form gives a whole-function identity

`S.ricA Γ(t) = (revC2 S).ricA G(-t)`.

The draft exposes this identity as `c2_ricA_parameter_reflect`, using the compiled actual
`ricA_comp_affine` at c=-1,b=0. Physical time orientation does not alter the metric or Ricci tensor.

Apply the original average class to Γ, rewrite with that actual Ricci identity, then apply
`MatrixODE.twoSidedHalfPlateauAverage_neg_iff`. This original reflection API was proved from
`twoSidedHalfPlateauAverage_comp_affine_iff`, including the actual weighted interval-integral
reflection `halfQ_comp_affine_neg`; it exchanges both directions and preserves the universal
starting-point quantifier. The proof does not retain only a chosen origin or a chosen direction.
An explicit reverse iff is also provided by applying physical time reversal twice.

The actual reversed future finite budget is then derived through
`c2_futureNullPlateauBudget_of_halfAverage`. Its start a and θ<0 remain universally quantified.
No integrability or nonnegative pointwise Ricci hypothesis is inserted: the original actual
finite plateau construction and C² curvature dictionary provide the finite integrals used by
that theorem. No `NewFixed (rev S)` premise is introduced.

## Original smooth NewFixed and OldFixed consumers

The same original smooth S's compiled `newFixed_toC2_scalarAverageInputs` supplies its actual C²
null two-half class. The new reversal proves both

`S.toC2.C2FutureNullPlateauBudget` and `(revC2 S.toC2).C2FutureNullPlateauBudget`.

The file includes individual reversed-average/reversed-budget wrappers and a pair of the two
budgets. OldFixed supplies the reversed budget by the already proved OldFixed⇒NewFixed implication.
All witnesses, metrics, carriers and curves remain on this same S/S.toC2; no abstract or independent
reverse-spacetime witness is substituted.

## Past closed trapped surface, without a reversed WholeLineMix premise

Let D be an actual `C2EmbeddedFutureTrappedSurface (revC2 S)`, i.e. the same physical past trapped
surface viewed with the reversed time field. The final curvature hypotheses are

`WholeLineMix S χ ω` and `(revC2 S).C2FutureNullPlateauBudget`.

There is no `WholeLineMix (revC2 S)`, no genericity-reversal hypothesis, no external global core,
no all-conjugacy/strong-causality/compactness/exit/endpoint parameter in the final branch theorem.

Inside the causal-completeness reduction, the actual compiled Mix theorem derives all-maximal
actual conjugacy in the **original S**, using original HP normalized antisymmetric genericity.
Original primary chronology gives C² chronology; the already proved HP theorem gives actual
strong causality in S. Its already proved actual curve reversal gives SC in revC2 S.
Consequently one may use the geometric helper

`isFutureTrapped_inner_of_plateauBudget_complete_sc`.

This helper is an ordinary intermediate theorem taking actual SC: it combines actual local
achronality of D's embedded carrier with the already proved actual finite-budget focal/exit/
finite-cover compact-horismos theorem. The final theorem derives its SC premise itself. No
geometric conclusion is stored as a new curvature-budget field.

The actual reversed inner source is

`Z = D.carrier \ (revC2 S).C2IFut D.carrier`.

It is proved nonempty, closed, achronal and future trapped in revC2 S on the SAME compact embedded
carrier. The existing actual `C2IsFutureTrapped.of_reverse_c2` turns it into the original S past
trapped set. The primary endpoint dictionary then proves `S.C2HPIsPastTrapped Z`. The literal
reverse IFut expression is kept, so no undefined IPast notation or assumed set equality is used.

## Final branch theorem and assumptions

`c2_pastSurface_finiteAffineEndpoint_of_mix_budget_primaryCurves` takes actual D above, actual
carrier connectedness, the preset smooth χ and its two endpoint zeros, preset ω, original-S
WholeLineMix, reversed future-null budget, original primary chronology, and original ALL-maximal
normalized HP genericity. The existing atlas/T2/second-countable/finite-dimensional/finrank=4
assumptions are explicit in the source context.

It literally calls `c2_hp1970_causalCore_primaryCurves` in the ORIGINAL S, with the newly proved
primary past trapped source and the independently derived original all-conjugacy. Then it calls
`c2_exists_incomplete_end`. The output is a real maximal affine G on its actual maximal I, actual
nonzero future causal velocities throughout I, and a finite T satisfying

`(IsLUB I T ∧ ∀t∈I,t<T) ∨ (IsGLB I T ∧ ∀t∈I,T<t)`.

No D=ℝ, noncompact Cauchy surface or global-hyperbolicity hypothesis is added. Actual completeness
is only an internal reductio hypothesis and is absent from the endpoint theorem's parameters.
The final NewFixed smooth wrapper proves both curvature inputs on the same S.toC2 through the
actual new matrix/scalar path and the new reversed-budget implication; it does not assume NewFixed
for a reversed spacetime.

## Minimal unresolved obligations

There is no newly discovered mathematical obstruction in this bounded route. Every claim remains
**NOTCOMPILED** until root promotes the candidate and obtains actual receipts. Proposed reproduction
once dependencies are accepted: a root-serialized scoped `lake build
SingularityLab.Geometry.C2ReverseBudgetSurface`; this command was NOT run by this agent.
If elaboration fails, retain that exact declaration/error as the minimal failure predicate rather
than treating this note as a receipt. The final total N definition/three original branches/duals
and baseline implication are root's remaining assembly. G2's concrete ALL-line conditions,
connected carrier and new final combined isolated-clean/full-fresh V remain OPEN.
