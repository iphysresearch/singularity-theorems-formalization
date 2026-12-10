# Independent mathematical review of the three base HE modules

2026-11-26. Reviewer: project AI `/root/d1_hp_manuscript`; base-envelope author:
project AI `/root/d3_homothety_family`. This is a different-author project
review, **not external human peer review** and not a compiler receipt. The
reviewer authored the separate within-C1 adapter and therefore does **not**
claim independent review of that adapter; its independent review is d3's
`SG_TIDAL_D2_HE_WITHIN_C1_INDEPENDENT_REVIEW_20261126.md`.

Verdict: **SUPPORTED_BASE_THREE_MODULES_AND_LITERAL_SOURCE_SANDWICH**.
No outstanding substantive mathematical objection was found in the stated
base results or their use with the independently reviewed within-C1 layer.
The latest joint package was checked for same-object tuple preservation;
this does not relabel the reviewer's own within-C1 proofs as independent.
Final matrix acceptance and new final V remain root-owned.

Only new notes/logs were written. The reviewer ran no Lean, Lake, scanner,
validator, or project audit, and changed no production/root/audit/script,
HEAD, old sealed draft, or old receipt. Read-only operations included source
reads, existing receipt reads, hashes, and `pdftotext -layout` on the existing
official Chapter 6 temporary PDF, printed pp.213–215. No copyrighted chapter
was copied into the repository or quoted at length.

## Sources and exact review objects

The three actual production files reviewed are:

* `SingularityLab/Geometry/RadialWarpHEEnvelopeLength.lean`;
* `SingularityLab/Geometry/RadialWarpHEContinuousSRay.lean`;
* `SingularityLab/Geometry/HEActualNormalComparison.lean`.

Supporting reads were actual AC Gate length, actual normal S-ray/noEnd,
`CausalCurve.properTime_comp_affine`, the production within-C1 public
interfaces, actual Stage51 inventory and root-only audits, and d3's primary
definition review. Exact current bytes are bound in this review's new seal.

Original HE Chapter 6, official Cambridge temporary PDF
`/tmp/sg_he1973_ch6_literal_20261126.pdf`, has recorded SHA
`f556a3ce6ca100e2436714911502a7034defaf8a8a285607ff4049e5d841a638`.
Reading its existing text confirmed: p213 starts from actual C1 timelike
curves and their integral length; p214 fixes the endpoints and takes the
infimum of neighborhood suprema; p215 gives zero outside the timelike
closure. The latter complement consists of unbroken null geodesics **with
no conjugate points**. No claim that every unbroken null curve has an empty
approximation neighborhood is warranted or made by the typed theorem.

HE p11's subset-map open-neighborhood extension convention is explicitly
recorded by d3's separate primary review. This reviewer does not repeat its
pixel inspection or say the convention is undefined. The project within-C1
class is a deliberate superclass, not the book's terminology.

## Mathematical chain checked

For each actual ambient open U containing the **whole** target image K,
the base approximation set consists of actual future timelike C1 pieces
with the **same fixed endpoints**, entire closed image in U, and length
equal to the actual Gate properTime. Its C1/metric/future cone assumptions
are genuine geometric inputs, not conclusions or supplied upper bounds.
The index type contains only U, openness and K-subset-U; univ proves it
nonempty. No future endpoint neighborhood is allowed to move.

Every base approximant is explicitly included in the existing actual PW
causal class. The proved actual metric clock estimate gives its length at
most CT(y)-CT(x). ENNReal.ofReal is monotone, so the ENNReal statement is
valid even for arbitrary endpoint order. Supremum after inserting zero
respects this bound. Selecting U=whole carrier gives the infimum bound for
every target trace, without a derivative or causal predicate on that trace.

An actual smooth future normal restricted to [0,s], s>0, belongs to the
source C1 class and is its own approximant in every neighborhood of its
image. Its actual properTime is s. Therefore its envelope is at least s,
while the clock bound makes it at most s. The separate zero convention
handles s=0. The comparison length class contains all continuous maps,
which is intentionally larger than literal causal traces; it never asserts
that all those maps are causal. Universal upper bounds and a true normal
lower-bound member prove whole-S3 distance s.

The source-to-project endpoint issue is resolved in the correct direction.
A source C1 approximant has an actual open extension under p11, so its raw
closed restriction is within-C1. Its interior preferred-chart germs and
actual integral agree for any chosen total storage with the same closed
data. Thus its approximation length is bounded by the **larger** within-C1
set. The within-C1 clock bound therefore bounds every original source
approximant. On the other side, the same smooth normal belongs to the
original source C1 class in each U. These two inequalities suffice for the
literal source envelope/ray qualification needed by FG Remark3.

No equality of old/source/within envelopes on arbitrary traces is needed.
Only the selected actual normal has both envelope values proved equal to s.
If one fixes the source parameter interval to [0,1], positive affine scaling
u↦normal(su) preserves endpoints, whole image and actual length; the read
production `properTime_comp_affine` proves that equality. It does not claim
length invariance under arbitrary singular reparameterizations.

The actual joint theorem selects G/D once from the previously accepted
same-normal comparison package. All its properTime, old envelope, within-C1
envelope, AC/locLip distances, nonempty legal past segment, initial mean,
Ricci and GS/FG/FK failures refer to this **same** G/D and same actual Gate.
It retains actual maximality and the legal domain, never sets D=R, and has
no external global-core, distance, S-ray or density-extension provider.
The no-future-carrier-endpoint assertion is supported by actual unbounded
future clock on the cofinal future part of D. No past endpoint conclusion
is smuggled in.

## Counterexample attempts and why they fail

| Attempt | Actual check/result |
|---|---|
| 1. A Cantor-type or otherwise singular continuous parameter has a false derivative integral | Target traces are never differentiated; the envelope only integrates actual C1/within-C1 approximants. |
| 2. Constant pauses are declared HE causal | The all-continuous length superclass may contain pauses, but the typed theorem never declares them causal. Only the smooth normal supplies the literal lower bound. |
| 3. Endpoint neighborhoods move and artificially increase the length | Both approximation sets fix x,y in every U. There are no endpoint-neighborhood fields. |
| 4. U contains only selected points rather than the whole image | `HEOpenImageNeighborhood.image_subset` and each approximant's full closed-image condition prevent that substitution. |
| 5. The infimum index is empty | Whole-carrier U is an explicit witness for every K. |
| 6. A missing approximant is silently replaced by a null curve with assigned length | Inserted zero and actual empty-set equality give zero. No supplied null witness or null⇒empty theorem is used. |
| 7. Every unbroken null curve is treated as outside the timelike closure | The theorem requires an actual empty neighborhood approximation set. The source's no-conjugate qualifier is not generalized away. |
| 8. A finite real supremum is used where lengths might be infinite | The envelope lives in complete ENNReal. Its finite clock bound is proved for each member, rather than assumed by an sSup convention. |
| 9. The only available C1 representative has arbitrary bad outside storage | Source restriction enters the larger within-C1 class; its membership and properTime are invariant under closed EqOn. No outside agreement is needed. |
| 10. The new larger class is mistaken for the literal book class | Both inclusions used for the bound are stated in the correct direction. No reverse inclusion/general envelope equality is asserted. |
| 11. The upper bound is supplied as a structure field | Neighborhood and piece definitions contain only actual region/regularity/cone/image/endpoint/integral data. Bounds call the actual same-metric theorem. |
| 12. Normal lower-bound approximants vary by U with an unproved length | The same actual smooth normal is a member of every U containing its image, with actual properTime=s. |
| 13. s=0 requires a fake nondegenerate constant timelike segment | It uses the explicit reflexive/bottom zero case; actual C1 timelike membership is used for s>0. |
| 14. Competitors start only at one selected initial point or inside D(S) | Theorems quantify every point of the same whole S3 and every ambient continuous competitor; no D(S) premise appears. |
| 15. A second maximal G or D=R replaces the accepted one | Both joint theorem proofs destruct one existing package, pass its same G,D,hsub,heq to the adapters, and retain hmax. |
| 16. Old QEI/past failures migrate to a newly selected scalar or curve | The joint tail preserves the old comparison tuple, including actual Ricci, actual mean and FK44 predicate on that same G/D. |
| 17. Compact spacelike I is silently upgraded to acausal/Cauchy | No such upgrade occurs in the envelope/ray types. The final matrix explicitly preserves this boundary and does not decide every Remark2/3 hypothesis. |
| 18. A local clock/ray result is misreported as future TL incompleteness or final V | The ray is future complete; it is a necessary-curvature-condition counterexample. The general incomplete geodesic endpoint is separate, and scoped receipts are not fresh V. |

No attempted counterexample exposed a new mathematical premise or a false
conclusion in this stated scope. The most important protection is the
source-subclass upper bound plus **actual normal** lower bound, not a
general identification of curve classes or trace lengths.

## Existing kernel receipts read independently

Stage51 inventory
`logs/tidal_he_envelope_stage51_actual_inventory_20261126.json`, SHA
`4a7030dd7e9f553e7580ec436d8f1b0b4bb00303fd3e0015788b3b4e0e850ea9`,
records 5 sources/846 lines, 59 actual declarations with standard-axiom
subsets, 10 actual root-only terms, 12 actual Gate TYPE+VALUE targets,
17 direct proof VALUE edges, and 823 scanned files/zero findings.
The reviewer independently read FINAL_VERDICT, EXIT_CODES, external
integrity and dependency/scan log tails for `tidal_he_root_r2`,
`tidal_he_consumer_r1`, `tidal_he_dependencies_r1`, `tidal_he_scan_r1`:
all real exit0 and external pass=true/failures[]. These were root's runs.
Their source and audit bytes are separately bound in the accepted inventory
and this review's readback. The reviewer did not run or rerun them.

Historical failed runs and NOT_COMPILED sealed drafts remain untouched.
The current acceptance comes from the actual production bytes and receipts,
not stale introductory comments or a notes seal. This review finds no
remaining substantive mathematical defect for the three base modules and
the stated literal sandwich. It does not approve the final total goal,
replace d3's independent final-matrix review, or certify a new same-final-
commit isolated cold/full-transitive fresh build.
