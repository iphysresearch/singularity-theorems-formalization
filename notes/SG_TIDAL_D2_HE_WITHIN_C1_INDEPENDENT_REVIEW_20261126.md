# Independent review: H&E endpoint-robust C1 adapter

2026-11-26, Asia/Shanghai. Reviewer: project AI `/root/d3_homothety_family`,
different from adapter author `/root/d1_hp_manuscript`. This is **not external
peer review** and is not a compiler or axiom-audit receipt. No Lean, Lake,
scanner or validator was run. Only new review notes/logs were written; no
production, root, audit, script, HEAD, sealed author draft or old report changed.

Verdict: **SUPPORTED_STATED_WITHIN_C1_SUPERCLASS_AND_LITERAL_SANDWICH**.
No outstanding substantive mathematical objection was found. One explicit
argument omission in the sealed proof attempt was reported to root and repaired
by root: `mem_insert_of_mem 0 (...)`. The root-reported actual two-module build
`tidal_he_within_r2` passed; read-only `FINAL_VERDICT.txt`/`EXIT_CODES.txt` also
record `scoped_command_fail=0` and actual command exit 0. This review does not
replace root import, actual type/value, standard-axiom or final fresh acceptance.

## Exact objects reviewed

* `notes/SG_TIDAL_D2_HE_WITHIN_C1_APPROXIMANTS_20261126.lean.txt`, 212 lines,
  SHA256 `02cc4a40c1bc6be3a654858d91a74ff06897c42de536ff0090b0c568cc002485`.
* `notes/SG_TIDAL_D2_HE_WITHIN_C1_SRAY_20261126.lean.txt`, 152 lines,
  SHA256 `9b5f04e2b645a0e31832868d1f995993e35c67cc822567ea3cb31c0d5793d995`.
* Author report `notes/SG_TIDAL_D2_HE_WITHIN_C1_ADAPTER_REPORT_20261126.md`,
  SHA256 `2b5a596c097da2200d806bcc048e552d0587f0acfda22615c7548e36b8944a73`.
* Author seal `logs/tidal_d2_he_within_c1_adapter_seal_20261126.json`, SHA256
  `a359f25879f0b45e78c36f88d3b5b2061987b590f6e47b6f99dda4fd7f63bbce`.

Read-only dependencies include actual production AC Gate length, PW coordinate
dictionary, no-future-endpoint theorem, CausalCurve's actual proper-time
congruence and positive affine reparametrization, Mathlib's AC theorem, original
H&E Chapter 6, and the separately sealed original-definition report. Production
adapter bytes after root's repairs are separately bound in this review's seal.

## Original definition: what the book does and does not say

The official [H&E Chapter 6](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4E9248B4B454E1B9AC323234EBAD3ADB/9780511524646c6_p180-225_CBO.pdf/causal-structure.pdf)
uses C1 timelike approximants on p.213, fixed endpoints and whole-image ambient
neighborhoods on p.214, and a zero completion outside their closure on p.215.
The original p.214 formula has no moving endpoint-neighborhood quantifier.

Those three pages do not repeat a separate closed-domain extension convention.
However, H&E **§2.1, printed p.11**, does give a general convention: a C-r map
on a subset of Euclidean space is the restriction of a C-r map on an open
neighborhood. The independent primary-source helper checked this in the
[original book scan](https://www.ndl.ethernet.edu.et/bitstream/123456789/34369/1/S.%20W.%20Hawking.pdf).
Accordingly it is inaccurate to say that the book as a whole leaves this
unspecified, or that H&E names an intrinsic-only endpoint class. The new
within-C1 class is our robust **superclass**, not a new assertion about the
book's terminology.

The existence of an extension does not require an arbitrarily stored total
representative outside the closed parameter interval to coincide with it.
This distinction is mathematical: total storage can even be non-differentiable
at either endpoint although the closed trace is the restriction of a smooth
curve. The adapter deliberately avoids that storage dependence.

The source/local-order distinction from p.184 also remains: an original
continuous causal trace is not declared AC in its original parameter, and no
ordinary open ball is called a convex normal neighborhood. The envelope bound
needs neither operation. An original smooth timelike normal already belongs
to the differentiable source class retained when the definition is extended.

## Full representation dictionary and sandwich

Let an original H&E C1 timelike approximant have a closed parameter segment
and image in this actual Gate. The Gate's preferred coordinate chart is the
actual inclusion in E4. Its raw closed trace is therefore C1 within that
segment; under p.11's convention this follows by restricting its actual open
extension. Equivalently, an intrinsic one-sided C1 representation with the
usual continuous first jet also has the adapter's `ContDiffOn ℝ 1` data.

Choose any total Gate-valued storage agreeing with this closed trace. The raw
within-C1 condition is invariant under that equality. At every strict interior
parameter, equality on the segment is an actual open germ. Its preferred-chart
velocity is the original velocity, so the original future timelike condition
is the adapter's actual `TCone` condition there. The endpoint values remain
fixed and the entire closed image remains in the same ambient neighborhood.
The adapter therefore contains the original approximant regardless of outside
storage. The actual integral agrees with the original C1 proper-time integral:
their interior velocity germs coincide, and two endpoint values do not alter
an interval integral. The explicit `properTime_congr` storage-invariance theorem
supplies this conclusion in the project; it is not an assigned length field.

If the source fixes the parameter segment to `[0,1]`, this causes no lower-bound
gap. For `s>0`, use the genuine smooth normal `u ↦ normal(s*u)` on `[0,1]`.
Its velocity is `s` times the actual unit future normal, so its metric square
is `-s^2`, it remains future timelike, its whole image and endpoints are those
of `normal|[0,s]`, and its proper time is `s`. Existing production
`LorentzSpacetime.properTime_comp_affine` proves the integral equality under
this positive affine change; no singular-parameter invariance is presumed.

For each identical ambient open neighborhood U, write A_old, A_source and
A_within for the old project class, original source class and new within-C1
approximation length sets. The relevant proven/definition-level inclusions
are A_old ⊆ A_within and A_source ⊆ A_within. We do not need a reverse inclusion,
nor equality of old/source/within envelope lengths on arbitrary traces.

Every within approximant obeys the actual AC clock bound, so every source
approximant does also. Thus the original source envelope of ANY continuous
target trace is bounded by the same fixed endpoint clock difference. The actual
smooth normal is itself a source approximant in every neighborhood of its own
image and has length s. Therefore the source envelope of that normal equals s.
The same normal belongs to the literal causal class. Taking the supremum over
that source subclass of all continuous target traces gives ambient S-distance
s. The zero-distance convention handles s=0. This is the complete
representation-independent source sandwich; no desired length, density,
reparametrization or S-ray conclusion is supplied by a caller.

## Itemized proof checks and attempted failures

1. **Arbitrary outside storage destroys endpoint derivatives.** Accepted as a
   genuine attack on the old representation if storage is held fixed. The new
   `ContDiffOn` condition depends only on closed values; `.congr` proves this.
   The cone depends on open interior germs only, and proper time is invariant.
2. **Endpoint velocity is null, zero, undefined or past-directed in storage.**
   The new theorem discards exactly a and b using `volume.ae_ne`. These two null
   singletons cannot affect the AC integral or its orientation estimate.
3. **Interior derivatives might also fail.** The raw C1On hypothesis, with
   `Icc_mem_nhds` at an interior point, proves actual `C1At` there. Interior
   nonzero/future timelike cone is a direct hypothesis for each such point.
4. **Cantor or merely continuous parameter is smuggled into FTC.** It is not:
   approximants have C1On, which is converted to genuine AC by the locked
   Mathlib theorem. Arbitrary continuous TARGET traces are never differentiated.
5. **C1 on Ioo alone has an endpoint singularity.** Not the stated hypothesis:
   raw C1On is on Icc, including its within endpoint jets. An open-only singular
   curve is not an unnoticed admissible C1 approximant. Source C1 restrictions
   are covered; no stronger source assumption was added.
6. **Metric/chart regularity is inferred from a label.** The Gate chart is
   literally its inclusion in E4, and `coordinate_c1At_iff` is the actual API.
   The codomain provides actual Gate membership at every segment value.
7. **Clock AC or speed integrability is assumed.** The existing AC theorem
   derives clock AC by smooth composition on the actual compact image, derives
   speed measurability/integrability, and then applies AC FTC. The adapter calls
   that theorem; it does not postulate its conclusion.
8. **Endpoint future signs are hidden by an absolute value.** Only interior
   actual `TCone.cCone` is used. The accepted same-metric AC theorem supplies
   positive clock derivative for the actual future cone, not an arbitrary sign.
9. **An arbitrary rho or different metric is substituted.** There is no rho
   input here; proper time and the clock estimate are for the SAME Gate metric.
10. **Fixed endpoints become nearby endpoints.** Every approximant records
    equality to the same actual x,y. Only U varies, containing the whole target
    image. Full ambient Gate is a valid index, so no epsilon endpoint argument
    or curve-space proxy is used.
11. **Empty sets or infinities falsify the inf--sup step.** Values are ENNReal,
    an explicit zero is inserted, the neighborhood index has the univ witness,
    and one empty approximation set forces envelope zero. Finiteness follows
    from the actual clock bound, rather than being assumed.
12. **Set inclusion is used in the wrong direction under an infimum.** At each
    identical U, the old sSup is at most the new sSup. Pointwise infimum
    monotonicity gives old envelope ≤ new. No reversed monotonicity is used.
13. **A different approximant is chosen for each U with an unproved length.**
    The lower-bound member is the SAME actual normal restricted to the segment,
    with proved properTime=s; its image is contained in U by the index itself.
14. **s=0 is faked by a nondegenerate constant timelike curve.** It is handled
    by bottom/zero and explicit reflexivity; normal C1 timelike attainment is
    used only for s>0. No constant pause is called a literal strict causal curve.
15. **ALL continuous maps are declared causal.** The definition is explicitly
    a larger comparison class for envelope LENGTHS. Literal causal maps enter
    by continuity; only the genuine C1 timelike normal is used for the lower
    bound. No arbitrary target's derivative or causal identity is invented.
16. **Competitors start only at a chosen basepoint or stay inside D(S).** The
    upper bound quantifies over every point of the same whole actual S3 and
    every ambient Gate competitor. No domain-of-dependence restriction appears.
17. **The normal lower bound uses another geodesic or D=R.** The final adapter
    consumes actual hmax, hsub and EqOn for the selected G/D; preserves hmax;
    proves future membership from hsub; uses actual same-segment images; and
    uses the existing same-extension noEnd theorem. Its actual past D is intact.
18. **General envelope equivalence is silently concluded.** It is expressly
    not claimed. Both endpoint conventions give s on the actual normal; all
    relevant competitors are bounded. That is exactly what FG's S-ray row needs.

## Findings and status for the final matrix

No new geometric, causal, QEI, global hyperbolicity, Cauchy, noncompactness,
integrability or desired witness premise was found. The actual-normal
comparison package may consume this endpoint-robust result on its existing
same G/D. FG51-R.C0HE may be described as covered by the proved universal
continuous-envelope bound plus original smooth-normal attainment after root's
actual root/type/axiom receipt. It must not be described as a general C0→Lip
or arbitrary-trace old/new length equivalence theorem.

The sealed author draft's only concrete API correction discovered in this
review was the explicit inserted element 0. Root independently found the same
repair and reported actual `tidal_he_within_r2` success. No author seal was
rewritten to erase that history. Original seals remain unchanged in this
review's readback. Parent is separately extending the final joint comparison
package; that subsequent new package is not covered by this two-module seal.

Commands used here were read-only `cat`, `sed`, `rg`, and Python SHA/readback.
Compiler/scanner/validator commands run by this reviewer: **none**. Final goal,
23-row matrix and fresh V acceptance remain root-owned.
