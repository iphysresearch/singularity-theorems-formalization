# G3 proposed typed initial alternatives, branch-sensitive N and conditional total theorem

2026-11-25 +08. **NOTCOMPILED. Proposed source only; N is not frozen by this note.**
No Lean, lake, leanchecker, scanner or validator was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler and decides promotion/freeze after actual receipts.
Candidate `notes/SG_TIDAL_G3_BRANCH_TOTAL_20261125.lean.txt`.
Intended module `C2TidalHPBranchTotal`.

The draft has 13 explicit public source declarations: one typed inductive, two transparent
definitions and ten theorems. The inductive also generates five named public constructors;
root's actual inventory/consumer should explicitly check those constructor types and the inductive
in addition to the source theorems (automatic eliminators are not silently counted in this tally).

## Five typed actual same-spacetime alternatives

`C2TidalHPInitial S` is data, not a proposition hiding an endpoint:

| Constructor | Actual payload | Boundary budget |
|---|---|---|
| `futureSurface` | `C2EmbeddedFutureTrappedSurface S` | `S.C2FutureNullPlateauBudget` |
| `pastSurface` | `C2EmbeddedFutureTrappedSurface (revC2 S)` | `(revC2 S).C2FutureNullPlateauBudget` |
| `pastCone` | actual p and `S.C2PastConeAreaReconvergenceAllFrames p` | `(revC2 S).C2FutureNullPlateauBudget` |
| `futureCone` | actual p and `S.C2FutureConeAreaReconvergenceAllFrames p` | `S.C2FutureNullPlateauBudget` |
| `compactHypersurface` | `C2EmbeddedCompactSpacelikeHypersurface S` | `True` |

The original p544 alternatives are future surface, past cone and compact hypersurface.
The other two are separately distinguishable physical time duals. A past surface is literally
on revC2 S, so its carrier X and metric are the same and only the time field is changed. An
independent control spacetime cannot fill that slot. Both cone predicates retain EVERY original
future null initial v and EVERY legal physical initial frame; past rays retain the actual -v
maximal curves/domains. No cone generator or frame is selected by a weakened quantifier.

`boundaryBudget` is a transparent match on this actual initial data. The proposed condition is

`C2TidalHPN S I χ ω := WholeLineMix S χ ω ∧ I.boundaryBudget`.

There is no Jacobi/focal/conjugacy/global-core/exit/compact-horismos/incompleteness/endpoint field.
The compact branch asks for no extra null boundary budget. The input χ and ω remain globally fixed
before Jacobi data; the main theorem separately states actual `ContDiff ℝ ⊤ χ`, χ(0)=χ(1)=0.
These are defined analytic regularity conditions, not an undefined smoothness label.

## Same original NewFixed and OldFixed imply proposed N for the SAME I

`newFixed_toC2_tidalHPN` has actual smooth S, original `NewFixed S`, any actual
`I : C2TidalHPInitial S.toC2`, and the preset χ,ω. It proves N for exactly that I:

- existing NewFixed→actual C² scalar inputs proves WholeLineMix on original S.toC2;
- the actual time-reversal/half-integral theorem supplies both physical time orientations of
  the finite null plateau budget;
- pattern matching I uses only the branch's needed orientation, or True for compact hypersurface.

`oldFixed_toC2_tidalHPN` uses the existing OldFixed⇒NewFixed theorem and keeps the same I, χ and ω.
No NewFixed(rev S) hypothesis is introduced. These are universal implications **for given actual I**;
they do not claim NewFixed alone constructs an embedded carrier or cone witness. The separate
`c2_tidalHPInitial_nonempty_of_areaInitial` obtains actual typed I only from the existing original
geometric `C2HP1970AreaInitial` witness.

## Conditional total theorem and literal primary causal-core consumption

The global H parameters of `c2_tidalHP_notComplete` and
`c2_tidalHP_finiteAffineEndpoint` are only actual carrier connectedness,
original primary smooth-curve chronology and original normalized double-antisymmetrized
ALL-maximal-causal-geodesic HP genericity. Existing atlas/T2/second-countable/finite-dimensional/
finrank=4 assumptions are explicit in the source context. The actual typed I and its proposed N
are provided separately. There is no GH, noncompact Cauchy surface, D=ℝ or future-only endpoint input.

The proof matches the same I and uses the established future-surface, past-surface, past-cone,
future-cone consumers. Each derives actual focusing, boundary exit and trapped-set data under
an internal completeness reduction, then literally invokes original
`c2_hp1970_causalCore_primaryCurves` in original S.

For compact hypersurface, the draft adds a short direct primary-core consumer using the already
actual `D.isFutureTrapped_inner`. Under completeness, WholeLineMix and original genericity derive
all-maximal actual conjugacy; primary chronology gives C² chronology and actual strong causality.
That supplies actual local achronality of the SAME embedded carrier. Its independently proved
actual compact horismos and nonempty faithful inner set produce primary future trapping through
the existing endpoint dictionary. The original primary core is then literally called. Thus the
compact total path also does not rely on a merely asserted causal-core provider; no boundary
budget is added to that branch.

The total endpoint is obtained through the already actual `c2_exists_incomplete_end` and has type

`∃ G D, S.IsMaximalSpacetimeGeodesic G D ∧`
`  (∀t∈D, S.C2ConeAt (G t) (vel G t)) ∧ ∃T,`
`  (IsLUB D T ∧ ∀t∈D,t<T) ∨ (IsGLB D T ∧ ∀t∈D,T<t)`.

C2ConeAt includes nonzero actual future causal velocity. The final maximal D is retained and its
finite endpoint is explicitly unattained. Completeness, used only internally to present tested
curves on ℝ, is absent from the final parameters. The existential-initial wrapper keeps the same
I and its own budget together; it does not combine unrelated geometric and curvature witnesses.

## Baseline endpoint consumers and original p544 wrapper

The new/old baseline consumers explicitly invoke the proposed N implication and the conditional
total theorem on the same S.toC2 and I. The original-area NewFixed wrapper accepts the original
p544 three-way geometric proposition, derives actual typed initial data, then invokes that path;
it does not ask the caller to supply a selected frame, source-Jacobi field or global core.

All final inputs are mathematical hypotheses. This conditional total theorem does NOT construct
a global strictness example, does NOT prove N⇒¬NewFixed, and does NOT establish existence of a
same-spacetime H∧N∧¬NewFixed witness. The G2 candidate must still prove its actual connected carrier,
ALL prescribed line conditions and both complete test-family nonemptiness on one spacetime.
The original positive `BounceWindow.actual_goalWitness` is not replaced or reinterpreted.

## Receipts and exact remaining obligations

This source has NOT been compiled, imported into the production root or given actual public-type/
axiom receipts. Its imports use the observed production names `C2ConePlateauCompact` and
`C2ReversePlateauSurface`, not the earlier notes filenames. The independent caller should compile
only through root's serial scoped validator after prerequisite stages finish; no command here is
an executed receipt. Include the typed constructors in root-only consumers, actual theorem
inventory and axiom checks. The proposed N can be frozen only after actual elaboration, semantic
review and source-bound receipts.

G2 strict global-instance conditions, any genuine failure predicates needed for literature
comparison, new combined isolated clean/full-fresh V and overall G1/G2/G3 goal closure remain OPEN.
No old ABV receipt is reused as new verification and no theorem here claims SCC or WCCC.
