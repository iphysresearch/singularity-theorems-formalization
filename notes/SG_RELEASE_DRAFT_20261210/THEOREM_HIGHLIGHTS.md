# Selected theorem map

This is a reader index, not a list of new discoveries. Every selected name was resolved in the actual Lean environment. All hypotheses and meanings of named predicates remain in the full printed types and their source definitions. Public source publication and platform acceptance are separate states.

| Project | Exact Lean declaration | Reading boundary | Source |
|---|---|---|---|
| C∞ | `SingularityLab.Scalar.budget_focusing` | Finite-interval scalar focusing under an integral comparison budget; genuine derivative and interval hypotheses. | [BudgetFocusing.lean:L176](../../SingularityLab/Scalar/BudgetFocusing.lean#L176) |
| C∞ | `SingularityLab.Scalar.budget_focusing_first_zero` | A first zero and transversal derivative bound under the same scalar budget assumptions. | [BudgetFocusing.lean:L230](../../SingularityLab/Scalar/BudgetFocusing.lean#L230) |
| C∞ | `SingularityLab.Scalar.classical_focusing` | Classical scalar concavity specialization with an initial negative derivative. | [ClassicalLimit.lean:L48](../../SingularityLab/Scalar/ClassicalLimit.lean#L48) |
| C∞ | `SingularityLab.Scalar.scalar_raychaudhuri_iff` | Scalar identity; the actual geometric Raychaudhuri identification is a separate bridge. | [ThetaBridge.lean:L54](../../SingularityLab/Scalar/ThetaBridge.lean#L54) |
| C∞ | `SingularityLab.Geometry.P07PlusSpec.p07Plus_goal_finite_endpoint` | General consumer of the defined same-spacetime goal package; the package is an explicit premise. | [P07PlusGoalWitness.lean:L64](../../SingularityLab/Geometry/P07PlusGoalWitness.lean#L64) |
| C∞ | `SingularityLab.Geometry.BounceWindow.actual_goalWitness` | Closed positive inhabitant of the defined P07PlusGoalWitness on one actual smooth window spacetime. | [BounceWindowGoalWitness.lean:L33](../../SingularityLab/Geometry/BounceWindowGoalWitness.lean#L33) |
| C∞ | `SingularityLab.Geometry.BounceWindow.spacetime_incomplete_endpoint` | A maximal causal geodesic and a finite unattained upper or lower endpoint in that same concrete spacetime. | [BounceWindowGoalWitness.lean:L40](../../SingularityLab/Geometry/BounceWindowGoalWitness.lean#L40) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_noCompactCausalDisconnection_of_HP` | No compact causal disconnection under chronology and the stated all-maximal-geodesic conjugacy hypothesis. | [C2HP1970CausalCoreProof.lean:L29](../../SingularityLab/Geometry/C2HP1970CausalCoreProof.lean#L29) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_causalCore_primaryCurves` | Primary-curve formulation of the causal core, with the actual time directions and curve classes. | [C2HP1970PrimaryCurves.lean:L61](../../SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L61) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_closedTrappedSurface_primaryCurves` | Closed trapped-surface branch with all stated curvature, genericity, causal and embedded-carrier hypotheses. | [C2HP1970PrimaryCurves.lean:L102](../../SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L102) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_pastCone_primaryCurves` | Past-cone branch using its typed all-ray Jacobi/expansion reconvergence condition. | [C2HP1970PrimaryCurves.lean:L113](../../SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L113) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_compactSpacelikeHypersurface_primaryCurves` | Compact embedded spacelike-hypersurface branch on the actual carrier. | [C2HP1970PrimaryCurves.lean:L124](../../SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L124) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_geometric_primaryCurves` | Combined typed geometric endpoint statement; actual maximal domain is retained. | [C2HP1970PrimaryCurves.lean:L73](../../SingularityLab/Geometry/C2HP1970PrimaryCurves.lean#L73) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_hp1970_ricci` | Ricci-form interface. Read the defining C2HP1970RicciStatement and its explicit geometric alternatives. | [C2HP1970RicciProof.lean:L22](../../SingularityLab/Geometry/C2HP1970RicciProof.lean#L22) |
| C² | `SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalHP_existsInitial_finiteAffineEndpoint` | Separate tidal criterion and nonempty initial-data consumer; its hypotheses are not a classical-Ricci weakening claim. | [C2TidalHPBranchTotal.lean:L107](../../SingularityLab/Geometry/C2TidalHPBranchTotal.lean#L107) |

The no-compact-disconnection theorem does not say that every spacetime has conjugate points; it uses a quantified conjugacy premise. The global endpoint consumers retain actual maximal domains and finite, unattained endpoints, without assuming that the domain is ℝ. The cone branch retains its formal Jacobi/expansion predicate. Independent witness and control spacetimes are never interchanged.

The proof inventory does not provide an Einstein–matter existence theorem, arbitrary Einstein initial data, an MGHD, SCC or WCCC. See the research gap ledgers for obligations outside the frozen production scope.

Counts in the full TSV files include generated structure accessors. Shared dependencies are uploaded once and reused by both Projects.
