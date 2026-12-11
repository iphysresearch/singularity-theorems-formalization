# Fixed actual G2 strictness instance and original-domain consumers

2026-11-25 +08. **SEALED NOTES CANDIDATE / NOTCOMPILED / NOT ROOTED / NO NEW LEAN RECEIPT.**
Source `SG_TIDAL_G2_STRICT_INSTANCE_20261125.lean.txt`: **195 lines / 34 public syntactic candidates**, SHA `689b408fdf6ec81f244246e0fb89992510fd398ad08c5d0e36938464714d2dea`.
Suggested production module `SingularityLab.Geometry.RadialWarpG2StrictInstance`.
Namespace `SingularityLab.Geometry.RadialWarp.G2Strict`.

Only new notes artifacts were written. No Lean/lake/compiler/build/validator/source scanner,
production/root/audit/scripts/HEAD/git/global-status/goal operation was performed. Byte readbacks
and public-name counts are not actual-type or kernel receipts. Root remains the unique compiler.

## Upstream contract is a proved theorem, never an external witness field

The prospective import `RadialWarpGateWholeLineMix` must define in the EXISTING namespace
`RadialWarp.ControlledTube.Gate` the no-argument theorem:

```lean
exists_gate_wholeLineMix :
  ∃ ε : ℝ, 0 < ε ∧
    G3WholeLine.WholeLineMix (gateSpacetime ε).toC2
      (MatrixODE.tidalUnitRampCutoff ControlProfile.pulseLength)
      (2*(ControlProfile.pulseLength+2))
```

Its full mathematical proof is the preceding actual ALL-line gate/initial-data/parallel-flow
construction. This packaging neither proves nor assumes that obligation: it imports its future
proof, exactly as a downstream module imports any proved theorem. No final theorem below takes
ε, a spacetime, ALL-N, a negative matrix or an endpoint as an input. No structure field is added.
The upstream candidate and smooth-H candidate still require root-only compilation.

`radius=Classical.choose Gate.exists_gate_wholeLineMix` fixes ONE positive real once and for all.
`Carrier=Gate.GateCarrier radius` is its real connected anchor-component carrier. `spacetime`
is the pre-existing actual smooth/time-oriented gate metric at that radius. Both test families,
all curvature data, actual compact hypersurface and endpoints use that ONE carrier and metric.
The radius cannot depend on a test curve, Jacobi field, focal point, or desired endpoint.

## Same original H and same actual initial carrier

`initial=.compactHypersurface (Gate.gateEmbeddedUnitSlice radius)` is an actual C² object.
`same_initial_carrier` proves its carrier is literally
`{x : Carrier | radiusSquare (x:E4)=1}`, including the full W=0 circle.
`same_initial_smooth_compact_hypersurface` consumes the prospective actual C-infinity raw-graph
bridge on this IDENTICAL carrier. No general C²-to-smooth regularity implication is asserted.

`original_H` is the original `P07PlusSpec.HFixed spacetime`, from the actual same-S smooth bridge.
`primary_chronological` and `all_maximal_HP_generic` retain the already proved primary HP
quantifiers on all actual maximal causal G/D. `carrier_connected` and `carrier_nonempty` are
actual component/anchor theorems, not external hypotheses. The primary core later receives the
same connectedness, chronology and genericity rather than a replacement global-core argument.

## Frozen N and actual nonempty families

`cutoff=tidalUnitRampCutoff pulseLength` and `frequency=2*(pulseLength+2)` are the identical preset
six tests used upstream, specified before Jacobi solutions. `wholeLineMix` is the second component
of the actual radius theorem; all its unit-TL/nonzero-NL complete-line quantifiers are retained.
`curvature_N` pairs this ALL-line assertion with `True`, because and ONLY because the selected
actual branch is the compact-hypersurface constructor. N itself and all other branch budgets
remain unchanged. No conclusion provider is installed in N.

`actual_complete_timelike_family` uses the already proved actual fast-timelike simultaneous-gate
hit theorem at the positive selected radius; `actual_complete_null_family` uses the actual
canonical complete nonzero null line. Neither existential is empty, independently of ALL-line N.
No isolated momentum family substitutes for the ALL quantifier.

## Exact same-line negative-Ricci failure and new matrix consumer

`negativeNullLine` is the actual canonical null line surviving in this same gated spacetime.
It is a true complete nonzero future test (`negativeNullLine_test`) and an actual maximal affine
geodesic (`negativeNullLine_maximal`) on its original complete test domain.

- `negativeNullLine_ricci_integrable` proves the actual scalar contraction is in L¹.
- `negativeNullLine_totalRicci_negative` proves its genuine whole-line integral is strictly negative.
- `negativeNullLine_sixMatrix_negative` retains the SAME preset cutoff, frequency and rotating
  coefficients on actual Riemann/full screen data of this SAME S.
- `negativeNullLine_actual_conjugate_pair` actually invokes the existing matrix criterion on
  this new carrier; it is not merely a numerical or transferred focal assertion.
- `negativeNullLine_fails_twoSidedHalfAverage` gives the precise frozen failure predicate:
  `¬ TwoSidedHalfPlateauAverage (spacetime.ricA negativeNullLine)`. After L¹ integrability is
  established, the existing iff would make BOTH half integrals at start 0 nonnegative; their
  actual sum is the strictly negative total. The argument uses no undefined infinite integral.
- `not_NewFixed` feeds the actual test line into the null component of the unchanged NewFixed
  and obtains that exact contradiction. `not_OldFixed` retains the independent proved failure.

This is a separation of NewFixed from the formal N on a global same-S instance, contingent on
all predecessor and current candidates actually compiling. It is not the independent plane-wave
control, and it makes no claim of exceeding an external literature theorem without its own
exact applicability/failure analysis.

## Strict comparison and actual finite end on the original maximal domain

`actual_global_strict_instance` is a direct theorem conjunction proving H/N/both actual families,
L¹ negative-total-Ricci and ¬NewFixed; it is not an input structure with desired results as fields.
`baseline_implies_same_N` actually calls the already proved smooth-to-C² NewFixed implication
for the SAME spacetime and typed initial witness, preserving the original equality cases.
`reverse_implication_fails` refutes H⇒N⇒New on this concrete S/I. `no_reverse_rule_on_common_H`
uses it to refute the corresponding universally quantified rule over smooth metrics on this
one actual four-dimensional carrier.

`finite_actual_affine_endpoint` invokes the production
`c2_tidalHP_finiteAffineEndpoint`, supplying actual connectedness, original primary chronology,
ALL-maximal HP genericity, actual preset-cutoff smoothness/end values and the frozen N. That
five-branch consumer uses the literal `c2_hp1970_causalCore_primaryCurves` path.
It outputs actual maximal G/D and actual nonzero future causal velocity at EVERY t∈D, together
with finite real T and

```lean
(IsLUB D T ∧ ∀ t∈D, t<T) ∨ (IsGLB D T ∧ ∀ t∈D, T<t).
```

No final premise sets D=ℝ, supplies a conjugate point, causal core, boundary exit,
incompleteness or an endpoint. No noncompact Cauchy surface or global hyperbolicity is added.
`finite_actual_affine_endpoint_smooth` uses the exact actual toC² dictionaries on the IDENTICAL
G and D; no replacement geodesic or maximal extension is chosen during language conversion.
An upper OR lower finite end is retained; no unjustified future-only conclusion is made.

## Remaining obligations and exact status

All predecessor notes, the upstream no-argument ALL-line theorem, smooth H bridge and this
candidate need actual Lean elaboration, true public-type/axiom consumers, production-root
integration, source/import/dependency scans, an independent acceptance receipt, and later the
new combined isolated clean/fresh verification. No component is promoted by this notes seal.
Potential routine elaboration issues include reducible carrier/factory Nonempty instances,
`Classical.choose_spec` simplification through cutoff/frequency aliases and same-carrier smooth
hypersurface definally matching the actual C² object. No new mathematical hypotheses should
be added to resolve such aliases. Goal G2/strict G3/new V remain OPEN until genuine receipts.

## Exact syntactic public inventory

1. `radius`
2. `radius_pos`
3. `Carrier`
4. `spacetime`
5. `cutoff`
6. `frequency`
7. `carrier_connected`
8. `carrier_nonempty`
9. `initial`
10. `same_initial_carrier`
11. `same_initial_smooth_compact_hypersurface`
12. `original_H`
13. `primary_chronological`
14. `all_maximal_HP_generic`
15. `wholeLineMix`
16. `curvature_N`
17. `actual_complete_timelike_family`
18. `actual_complete_null_family`
19. `negativeNullLine`
20. `negativeNullLine_test`
21. `negativeNullLine_maximal`
22. `negativeNullLine_ricci_integrable`
23. `negativeNullLine_totalRicci_negative`
24. `negativeNullLine_sixMatrix_negative`
25. `negativeNullLine_actual_conjugate_pair`
26. `negativeNullLine_fails_twoSidedHalfAverage`
27. `not_NewFixed`
28. `not_OldFixed`
29. `actual_global_strict_instance`
30. `baseline_implies_same_N`
31. `reverse_implication_fails`
32. `no_reverse_rule_on_common_H`
33. `finite_actual_affine_endpoint`
34. `finite_actual_affine_endpoint_smooth`
