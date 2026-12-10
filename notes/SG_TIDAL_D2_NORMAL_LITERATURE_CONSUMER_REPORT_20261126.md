# Same-G2 normal comparison consumers — 2026-11-26

Status: **NOT_COMPILED proof candidates.** This note records new notes-only
consumers. It is not a Lean acceptance receipt, root-import receipt, axiom
audit, independent review, or completion of D2 or the total goal. The root
agent remains the sole compiler. No Lean/lake/validator/scanner command was
run by this worker for this delivery. Existing seals were not rewritten.

The actual production normal modules were read after the root's acceptance
notice. At readback HEAD was `2270760676d037d3dfa6b075993e787968c7deba`,
branch `singularity-lab`; the shared tree contains other agents' work. This
worker changes only the three new `.lean.txt` files below and this new note,
then writes a new hash/readback record under `logs/`. The local checkout has
no root `AGENTS.md`; `CLAUDE.md` and the latest handoff were read. Parent
instructions reserve global HANDOFF/PROGRESS updates and production to root.

## 1. Sources, actual geometry, and quantifier scope

Primary text inspected in the project's local source-page collection:

| Source | Original location | Condition compared |
|---|---|---|
| Galloway–Senovilla, GS | p.5, Prop.2, Eq.(3.4); p.4 codim-one remark | Unweighted improper projected-curvature integral, strictly above initial expansion |
| Fewster–Galloway, FG | p.11, Thm.5.1, Eq.(5.1); p.13 remarks 2–3 | Per normal, some `c ≥ 0`, exponentially weighted lower limit strictly above `θ + c/2`; remark 3 permits checking ambient S-rays |
| Fewster–Kontou 2020, FK20 | print p.12, Thm.3.1, Eq.(29) | Per normal, some `c ≥ 0`, ramp/damped density lower limit plus `c/2` strictly below `−K` |
| FK20 | print p.15, Thm.4.2(ii) | Initial timelike density bound `ρ ≤ ρ₀ ≤ 0` on `[0,τ₀]`, with `0 < τ₀ < τ` |
| FK20 | print p.18, Thm.4.4(i)–(iii), Eqs.(58)–(60),(69) | Genuine past extension, smooth-test QEI with line constants uniformly bounded, uniform past density lower bound, and contraction threshold |
| FK20 | print p.20, Thm.4.6(ii) | Codim-two **null** condition `ρ ≤ ρ₀ g(γ̇,Ĥ)²`, `ρ₀ ≤ 0`, on an initial positive Ĥ-length segment |
| Fewster–Kontou 2021, FK21 | p.13, Thm.5.1(ii) | Timelike `ρ ≤ ρ₀ ≤ 0` on `[0,τ₀]`, `0 < τ₀ < τT₀/(T₀+2τ)` |

Local text paths are
`logs/tidal_borde_d2_primary_pages_20261125/{GS,FG,FK20,FK21}_full_layout.txt`;
the corresponding primary page images were used for ambiguous extraction.
The source-specific spacetime, hypersurface, quantum-state, QEI, GH, and
Cauchy assumptions remain as written by the papers. This comparison neither
adds GH/Cauchy assumptions to G2 nor claims their hypotheses are satisfied.
It proves that specified necessary members of those conjunctions fail.

All timelike comparisons below use the **same whole embedded S³** in the
same `G2Strict.spacetime`, the already accepted positive-cap radial unit
normal, actual origin `s=0` on S³, and its actual unit affine scale. The
legal half-geodesic domain is

\[
 I=(-\eta,\infty),\qquad \eta=1/64.
\]

The production maximal-extension theorem supplies one actual pair `(G,D)`
with `I ⊆ D`, actual maximal geodesicity on `D`, and `G=γ` on `I`. No result
sets `D=ℝ`. Every `s≥0` lies in `D`. The same radial normal is an ambient
finite-piecewise-smooth S-ray: every actual future causal competitor from
any point of whole S³ to `G(s)` has proper time at most `s`, and this normal
attains `s`.

This delivery's explicit ray predicate uses the exact `IsCausalCurve` class
in `RadialWarpNormalSRay.lean`. Root has separately accepted the broader
AC/locally-Lipschitz distance dictionaries; they are not silently identified
by this draft's types. If the final published statement selects that broader
convention, its already accepted dictionary must be inserted explicitly.
No `D(S)` containment restriction is added to the ambient FG condition.

The original starting-point and orientation quantifiers are preserved:
these are future normals with affine zero on the initial surface. GS has no
damping parameter; FG and FK3.1 quantify `∃c≥0` **separately for each line**.
The obstruction proves failure for **every** `c≥0` on this one admissible
line, which negates the relevant universal-normal condition. It makes no
claim about all translated origins or past-directed normal versions.
Those are separate predicates, unlike the frozen all-start/both-direction
null conditions elsewhere in the project.

## 2. Actual metric, expansion, frame, and density

`actual_initial_velocity_radial` derives `Ġ(0)=G(0)` in the actual E⁴ chart
from equality on the open legal normal domain, hence equality of the actual
velocity germs. The radial reference vector has actual norm `−1`, and
`actual_GS_initial_reference_pairing` computes its pairing with the initial
normal as `−1`. This is the GS normalization in the project's `−+++` metric
convention; its future orientation is supplied by the accepted normal.

The expansion is not a free scalar assumed equal to zero. Define the actual
shape trace using `N(z)=z` along S³ and a real tangent orthonormal frame:

\[
 \theta_e(x)=\sum_{i=1}^3 g_x\bigl(e_i,
             e_i+\Gamma_x(e_i,x)\bigr).
\]

The accepted metric theorem gives
`V + Γ(x,V,x)=0` for each actual tangent `V` at `R(x)=1`.
`actualRadialMean_zero` therefore computes the trace to be zero. The draft
also constructs an actual tangent orthonormal frame from the Lorentz
timelike-frame theorem. Normality first gives actual `g(x,eᵢ)=0`; the
actual unit-slice metric germ then converts this into `edot(x,eᵢ)=0`.
No nonempty frame or zero mean is inserted as an unproved witness field.
Both opposite sign conventions for the hypersurface trace give zero.

The accepted actual normal Ricci formula, transported through the open
curve germ to `G`, gives

\[
 r(s)=\operatorname{Ric}_{SG}(\dot G,\dot G)<0\quad(s\ge0),
 \qquad r(0)=-12,
 \qquad \rho_{FK}(s)=-r(s)>0.
\]

The sign dictionary is the frozen actual curvature convention, not an
arbitrary density assigned to the same curve. In particular `ρFK(0)=12`.
Actual finite-interval continuity and integrability follow from the actual
normal formula. For any legal past segment of the actual maximal domain,
`actual_maximal_Ricci_continuousOn` instead transports a true full timelike
parallel frame along **that same G/D**, takes its continuous tidal entries,
and uses their trace equality with actual Ricci. This argument requires no
claim that a C² geodesic flow is C².

For GS codimension one, `GS_fullScreen_density` identifies the trace of the
actual three-screen curvature matrix with actual Ricci. The frame-existence
lemma constructs this full parallel orthonormal screen on the real maximal
domain. Thus the GS scalar is tied to actual curvature, not supplied as an
independent function.

## 3. Scalar inequalities and extended-real lower limits

For every `T≥0` and every nonnegative weight `w` on `[0,T]`,

\[
 \int_0^T w(s)r(s)\,ds\le0.
\]

For GS the weight is exactly one. Its displayed original integral is kept
as a genuine improper-limit predicate, with `EReal` target allowing `−∞`.
Finite-interval integrability makes its clipped prefix monotone, so the
draft also proves actual convergence to

\[
 L=\inf_{T\in\mathbb R}\int_0^{\max(T,0)}r(s)\,ds\le0.
\]

Hence the original strict condition `L>θ=0` is false. The separately named
lower-limit variant is also false; it does not redefine the original GS
improper integral.

For FG in dimension four, for **every** `c≥0`,

\[
 \liminf_{T\to\infty}\int_0^T e^{-2cs/3}r(s)\,ds\le0
 \le\theta+\frac c2=\frac c2.
\]

This directly negates FG Eq.(5.1). The draft defines and negates a necessary
maximal-normal subclass of the original all-halfline quantifier, then also
the ambient finite-PW S-ray restriction. Calling the former a necessary
subclass is intentional: no equivalence with every representation of an
arbitrary halfline normal is assumed.

For FK3.1, with exactly its ramp and damping, every prefix is nonnegative:

\[
 \int_0^T(1-s/T)^2e^{-2cs/3}\rho_{FK}(s)\,ds\ge0.
\]

Its extended-real lower limit is nonnegative, so for every `c≥0` the left
side of Eq.(29) is nonnegative and cannot be `<−K=0`. The proof uses this
direct nonnegative density and an `EReal` lower bound. It does not negate a
possibly infinite lower limit, presume convergence, or silently require a
finite real liminf. All finite prefixes have actual integrability.

At `s=0`, `ρFK=12`, so the FK4.2/FK21 nonpositive initial upper bound is
already impossible, regardless of the more restrictive positive upper
range for their `τ₀`. This excludes their stated initial-density condition;
it does not exclude their other quantum/QEI assumptions individually.

FK4.6 is a different null, codimension-two theorem. Whole S³ and the
timelike normal cannot stand in for its initial surface and null generator.
The separate pointwise draft uses G2's actual strict negative Ricci on every
nonzero causal vector. Thus at **any** actual normalized null input
`ρFK>0`, whereas `ρ₀ g(v,Ĥ)²≤0`. Its exact squared-factor inequality fails.
This theorem is conditional on the actual null input and does not fabricate
a nonempty compact codimension-two surface or an applicable normal family.

## 4. FK4.4: same actual past and joint trigger failure

The generic smooth-QEI bridge was sealed previously and is not modified.
It constructs actual smooth compact tests, proves their derivative and
weighted integral limits, and proves the sharp margin

\[
 0<\frac3\tau\le L_1(\tau)+L_2(\tau_0).
\]

Here `L₁,L₂` use the actual Beta derivative-norm definitions of original
Eqs.(36),(58)–(60). The optional factorial closed-form evaluation in Eq.(37)
is not required for this norm-defined comparison. The generic proof never
accepts original Lemma4.3, the desired focal conclusion, the three limits,
or the sign of `L₁+L₂` as an outside conclusion field. Threshold equality is
excluded by the uniform positive margin, without an attainment assumption.

This new consumer supplies **both** density functions in that analytic
lemma as exactly `−RicSG(Ġ,Ġ)` of the same actual maximal curve. It requires

\[
 [-\tau_0,\tau]\subset D,\qquad \tau,\tau_0>0.
\]

It derives continuity on that whole segment from actual G/D and the actual
full frame. Future positivity is derived from the accepted normal on `I`;
the actual expansion zero is derived from the actual second fundamental
form. It then excludes the original conjunction:

1. the original QEI for every smooth compactly supported test inside
   `(-τ₀,τ)`, with positive line `qₘ` and nonnegative line `q₀` bounded by
   uniform `Qₘ,Q₀`;
2. the actual past lower bound `ρFK≥ρmin` on `[-τ₀,0]`;
3. the original non-strict contraction threshold `L₁+L₂≤−K=0`.

Uniform `Qₘ>0` is proved from `0<qₘ≤Qₘ`; it is not confused with `Qₘ≥0`.
The QEI is raised to uniform constants using the actual nonnegative squared
norm integrals. **The QEI alone is not claimed false.**

For the paper's past-extension representation `ψ:J→M`, the new wrapper
assumes an actual affine geodesic on open connected `J`, the same initial
point and velocity as G, and `[-τ₀,τ]⊆J`. The already constructed inclusion
`I⊆D` gives `0∈D`. Actual maximality and actual geodesic uniqueness give
`J⊆D` and `ψ=G` on J. Because J is open, their actual velocity germs and
actual Ricci densities agree there. The QEI and past lower bound therefore
transfer to G. The implementation does not infer domain membership from
equality of arbitrary total curve representatives.

This handles any original legal past extent in D, even if it exceeds the
known small negative part of I. The stored half-normal's outside-I clamp
is never interpreted as a past geodesic or a Ricci extension. No arbitrary
`rhoExt` parameter appears in the concrete consumers.

The earlier source correction remains explicit: the literal printed Eq.(63)
past cap has incompatible endpoint values; the reflected cap repairs the
test while preserving every derivative-square norm and the same threshold.
The sealed explanation distinguishes that formula issue from the repaired
same-threshold sufficiency. Neither that issue nor the present necessary
condition failure is a counterexample to original Theorem4.4.

## 5. Candidate modules and public declaration map

| Notes file | Intended production module | Main declarations |
|---|---|---|
| `SG_TIDAL_D2_GS_FG_FK_EXTENDED_SCALAR_20261126.lean.txt` | `Geometry.NormalExtendedScalar` | `GSProp2ImproperAbove`; `FG51LineCriterion`; `FK31LineCriterion`; `prefix_tendsto_actualHalfImproperValue`; `every_c_FG51_fails`; `every_c_FK31_fails`; actual initial scalar/squared-bound obstructions |
| `SG_TIDAL_D2_G2_NORMAL_LITERATURE_CONSUMER_20261126.lean.txt` | `Geometry.G2NormalLiteratureConsumer` | `actual_initial_tangent_frame`; `actual_GS_initial_reference_pairing`; `actualRadialMean_zero`; `GS_fullScreen_exists_on_actual_maximal`; `same_actual_maximal_normal_literature_failures`; `not_FG51MaximalNormalNecessary`; `not_FG51AmbientPWSRayNecessary`; `FK46_initial_square_bound_impossible` |
| `SG_TIDAL_D2_NORMAL_FK44_ACTUAL_PAST_CONSUMER_20261126.lean.txt` | `Geometry.NormalFK44ActualPastConsumer` | `genuine_past_extension_into_same_maximal_domain`; `actual_maximal_Ricci_continuousOn`; `same_maximal_actual_past_FK44_trigger_impossible`; `same_actual_past_FK44_with_original_line_constants`; `original_past_extension_FK44_trigger_impossible`; `FK44ActualPastTrigger`; `same_actual_maximal_normal_all_comparisons` |

The final theorem chooses `(G,D)` only once from the previously accepted
actual normal/S-ray theorem. It retains actual maximality, `I⊆D`, actual
curve equality, genuine future unit normality, ambient finite-PW S-ray
maximizing property, an actual tangent ON frame and actual zero mean, actual
Ricci `−12` at zero, future negative Ricci, and the GS/FG/FK3.1/initial/FK4.4
necessary-condition failures. It never combines unrelated independently
chosen test lines.

Dependency order is scalar module → geometric normal consumers → actual
past FK4.4 consumer. The last also depends on the earlier sealed eight-node
FK smooth-QEI DAG. Actual production inputs include NormalShape,
FutureNormal, NormalSRay, C2AlongFrame, C2AlongBridge, C2StrongCausalBase.
The new seal binds those production bytes as read; their prior PASS status
comes from root's receipts, not a test run by this worker.

## 6. Remaining obligations and promotion boundary

All three files contain explicit proof attempts, not elab-checked terms.
Root must serially promote dependencies and fix genuine elaboration/API
issues, record actual public types, root imports, dependency proof values,
and axiom output. The old smooth-QEI DAG is also awaiting root's full serial
acceptance; a notes seal is not a mathematical Lean receipt.

For a final statement choosing ambient AC/locally-Lipschitz S-rays, insert
the already accepted length/distance dictionary rather than renaming the
PW theorem. No new mathematical condition is being requested. If desired,
the norm constants may separately be converted to original factorial closed
forms; until then the consumer is explicitly the Eq.(36) actual-norm version.
The FK4.6 pointwise obstruction needs an actual codim-two normal witness
before it can negate a nonvacuous all-generator package. This delivery does
not construct such a surface, use S³ in its place, or assert FK4.6's global
geometric assumptions.

No claim here closes other source-specific global, quantum, or same-I
comparison obligations. D2 and the new final V remain under root's total
goal, and no total-goal status is changed by this delivery.
