**A∧B∧V最终验收完成（2026-11-24 +08）：** 验证时实际分支singularity-lab、两树HEAD/V `53eac5fa70a546c9e3fce3d862a55fcb0cbbe4e7`，数学 `5fd9cf1313b80ccc6d4294bece35b267241cf3d5`；A原HP p538因果核心/未来与过去trapped/time-reflection、p544三支/总定理和真实最大G/D有限未取到上OR下端全部由根导出，无外部global-core/GH/非紧Cauchy/最终完备假设；B为同一实际连通四维光滑BounceWindow的无参数actual_goalWitness及有限端点，H/New/¬Old、两类complete测试非空、同线负Ricci和冻结补偿/类光全部起点双方向均证。V run `logs/abv_final_20261124_r1` 29真实rc0+FINISHED+外部integrity/currentbytes PASS：1125项SHA307c4716e596cb355cad5e5eed7610cc2c97d0fb0c296c9f02988672ce27e537，589项目模块冷build9295jobs/MathlibBuilt0，全根fresh真实rc0（41分35秒），12702constants/9722public仅标准三公理，所有消费者/16目标依赖/5真正负控通过；独立最终审计SUPPORTED_FINAL_V_PASS且两树/依赖proof/工具哈希零差异。最终报告 `notes/SG_ABV_FINAL_CLOSEOUT_20261124.md`、汇总回执 `logs/abv_final_receipt_20261124.json`；交付当前HEAD/dirty与源码不变性见 `logs/abv_final_post_metadata_readback_20261124.json`（notes/logs元数据提交与验证源码V分开记录）。本goal内无剩余义务；P03经HP路线闭合，独立Penrose未来null/Cauchy投影及EFE/MGHD/曲率爆破/SCC/WCCC仍不作完成声明；B保smooth/Tipler交叠边界。未知.claude/旧PDF/解码中间件/其他工程及旧控制结果均保留。自动交接回读 `logs/abv_final_handoff_readback_20261124.json`。以下各旧阶段均历史。

**2026-11-24 独立审计补充（B保持已证）：** 同H下Old→New strict、BounceWindow一般GoalWitness/两complete测试族非空/同线负Ricci与补偿均保持正向证明。每条completeunitTL的L¹严格正总Ricci积分与NCC使此模型落在既有比较表Tipler1978 Thm4的条件交叠范围；不据该模型宣称超越Tipler适用时空或新文献优先性。贡献是明确严格弱化的非空同S Lean证书。原强both-negative证书不声称。

# Actual same-spacetime general B witness — proved

Status: **B PROVED / GENERAL_GOAL_WITNESS_CLOSED**. Original total **A∧B∧V remains ACTIVE**:
A OPEN; final isolated/fresh V OPEN. Mathematical source
`948846425ec4ff558ef0c7fd9ff994ddb9401a52`; partial acceptance receipt
`logs/bounce_general_goal_checkpoint/receipt.json`. No frozen predicate has been changed.

## Public Lean declarations, with no witness/provider argument

```
BounceWindow.spacetime_hFixed : HFixed BounceWindow.spacetime
BounceWindow.spacetime_goalPackage : P07PlusGoalPackage BounceWindow.spacetime
BounceWindow.actual_goalWitness : P07PlusGoalWitness
BounceWindow.spacetime_not_causallyComplete : ¬ BounceWindow.spacetime.IsCausallyComplete
```

`BounceWindow.spacetime_incomplete_endpoint` actually calls the existing
`p07Plus_goal_finite_endpoint`, and proves

```
∃ (G : ℝ → Window) (D : Set ℝ),
  spacetime.IsMaximalSpacetimeGeodesic G D ∧
  (∀ t ∈ D, spacetime.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
    (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t).
```

G and its actual open connected maximal affine domain D belong to the very same actual
Window spacetime. T is a finite real, unachieved upper or lower endpoint. No claim of a
future-only endpoint is made by this disjunction. The explicit TL16/null1 circles retain their
role as complete test curves; the endpoint theorem gives an incomplete causal geodesic in S.

## The same concrete connected smooth four-dimensional spacetime

The actual domain/metric were fixed before the witness was assembled:

```
A=1+t², B=1+|x|², q=2x₁/B,
U={(t,x) | (t≠−.1 or q<−.099) and (t≠.1 or .099<q)},
g=−dt²+4A/B² dx², time=e0,
Ric(V,W)=−3/A² V0W0+4(3+4t²)/(A B²)<Vsp,Wsp>.
```

`Window` is the actual open subtype U, with an actual smooth singleton inclusion atlas and
actual Lorentz metric. Its dimension is4. The original `windowConnectedSpace` and
`windowPathConnectedSpace` instances are proved by actual paths; origin gives Nonempty.
`audit/BounceWindowGoalCheck.lean` consumes the full GoalPackage AND ConnectedSpace on this
one displayed Window. Connectedness is an independently proved property of the explicit model;
it is not silently inferred from the existential witness type.

| Required B item | Public proved evidence, on this one S |
|---|---|
| actual Γ and Ricci | `Γ_zero`, `Γ_succ`, `fderiv_Γ_apply`, `ricci_eq`, `ricci_eq_g` |
| connected/nonempty/4D/smooth | actual Window topology/chart/metric; proved path/connected instances; actual origin and E4 dimension |
| chronology | `spacetime_isChronological`, strict actual time clock on the original finite PW causal class |
| ALL maximal causal domains generic | `spacetime_causalGeneric`; actually proved for every future causal geodesic on every nonempty open affine domain |
| complete timelike tests nonempty | `completeTimelikeCircle_line`, `completeTimelikeFamily_nonempty` |
| complete nonzero null tests nonempty | `completeNullCircle_line`, `completeNullFamily_nonempty`, original nonzero CCone retained |
| frozen universal timelike average | `spacetime_timelikePlateauAverage`, all complete tests/scales/centers |
| frozen null half-line average | `spacetime_nullHalfLinePlateauAverage`, every complete null test, every start, both directions |
| New | `spacetime_newFixed` |
| actual ¬Old | `spacetime_not_ricciConvergence`, `spacetime_not_oldFixed` |
| negative Ricci on a complete test | same TL16 circle has `completeTimelikeCircle_ricci_zero : ricA 0=−3` |
| SAME-LINE compensation | `completeTimelikeCircle_compensation`, original frozen plateau predicate on that actual TL16 curve |
| actual compact embedded trapped sphere | `isCompact_trappedSphere`, `trappedSphere_nonempty`, actual smooth `spherePatch` and `spherePatch_cover` |
| ALL future null normals/ALL orthonormal pairs | `sphere_normal_trace`, `spherePatch_isTrapped` |
| original HP trapping alternative | `spacetime_isClosedTrappedSurface`, `spacetime_hpTrappingCondition` |
| ALL H | `spacetime_hFixed` |
| unchanged FULL general package/witness | `spacetime_goalPackage`, `actual_goalWitness` |
| actual causal incompleteness/finite maximal endpoint | `spacetime_not_causallyComplete`, `spacetime_incomplete_endpoint` |

All construction, control, nonempty and same-spacetime obligations in this B table are proved.
There is no external regularity, compactness, chronology, genericity, curve/ODE, average,
trapping or maximal-endpoint provider. The witness fixes Window and spacetime explicitly.

## The last geometric obligation is actually proved

The actual sphere is the pure coordinate unit sphere translated to t=−2 and lifted into Window.
Every point belongs to U because −2 avoids both deleted time windows. Actual compactness and
nonemptiness are proved under the actual subtype embedding. Two explicit smooth stereographic
patches have actual windowChart targets/inverses, exact local images and continuous parameter
inverses, and cover the entire carrier. Only pure coordinate sphere facts are reused from
`FlrwTrapped`; the old control model's trapping statement is not used as this metric's geometry.

On this actual carrier g(V,W)=−V0W0+5< Vsp,Wsp >. The actual computed Γ and differentiated sphere
constraints give the actual contracted covariant Hessian. The actual Lorentz-form null-normal
dichotomy covers every null normal, using constructed actual null normals with inner product−1.
For every future null normal k and every induced orthonormal pair, the actual trace is

```
Σᵢ secondFFv(k,uᵢ,uᵢ) = (4/5) k0 > 0,
θk = −(4/5) k0 < 0.
```

The future condition gives k0>0. This proves the ORIGINAL smooth
`spacetime.IsClosedTrappedSurface trappedSphere`, with no selected-normal or selected-frame
weakening. The HP initial alternative is its first disjunct, with no Cauchy or global
hyperbolicity assumption. Hence the previously proved chronology and all-domain genericity
now give the unchanged HFixed.

## Complete tests, all averages and genericity are separate real proofs

The actual circles use (ε,p)=(1,16) and (0,1), with actual inverse integral clock τ,
τ′²=ε+p²/(1+τ²), θ′=p/(1+τ²), and coordinate curve
(τ,sinθ,cosθ,0). Actual first/second derivatives, Γ geodesic equation, strict two-window gates,
future orientation, unit/null norms and nonzero velocity hold for every real affine parameter.
They are complete curves in this same S, not formal solutions in another carrier.

Every actual complete unit future timelike curve has proved momentumSquared>16 from actual
window membership. Actual conserved momentum and actual Ricci identify its density with rTL;
the actual positive onto cosmic clock gives the exact Jacobian. Scalar L1 and the actual
rational compensator integral identity prove positive full-line total. Existing unit-affine
rescaling and the original L1 plateau classification establish the frozen universal average.
The null condition is proved from actual NCC and retains all starts and both directions.
No empty test family is used to obtain strictness.

Genericity is proved independently on every actual nonempty open causal-geodesic domain.
Actual energy conservation gives P²=A(τ′²+c); actual Ricci is
[3c+(3c+4P²)τ²]/A³. This cannot vanish on an open positive-clock domain. Actual timelike/null
screen trace identities imply the frozen generic tensor is nonzero somewhere. The maximal
domain quantifier is retained; genericity is not checked merely on the two complete circles.

## Frozen scope, controls and wider goals

The general package requires both nonempty test families and at least ONE type of same-line
negative Ricci compensation, exactly as registered in `P07PLUS_GOAL_WITNESS_C1.md`. The legacy
strong package asks for both compensation types. It is not claimed here: actual NCC excludes
negative null Ricci on this model. No strict mathematical comparison between certificate
classes is asserted. HFixed/OldFixed/NewFixed and both witness definitions remain unchanged.
The actual old→new theorem plus this H∧New∧¬Old witness gives the requested nonvacuous general
strictness example. Mathematical novelty or a literature-equivalence claim is outside this proof.

This is an actual smooth Lorentzian metric witness. Its window cuts are smoothly extendible;
no EFE matter solution, curvature blow-up or maximal physical development is claimed. SCC/WCCC
conclusions do not follow from these results. All earlier independent controls are preserved.

The B global endpoint conclusion uses the existing smooth HP average-condition consumer with
ALL original H and New proved above. A's GENERAL C² post-focal timelike construction, actual
horismos bridge, HP p.538 core and all p.544 branches remain OPEN. The original A∧B∧V goal is
not replaced by B and is not marked complete. No final isolated/fresh V runs until A also closes.

## Actual commands, production entry and fixed-source validation

All three new modules enter `SingularityLab.lean` explicitly. Successful development commands:

| Module | Source run | Module run |
|---|---|---|
| BounceWindowTrappedSphere | bounce_trapped_sphere_source_r2 | bounce_trapped_sphere_module_r1 |
| BounceWindowTrappedTrace | bounce_trapped_trace_source_r3 | bounce_trapped_trace_module_r1 |
| BounceWindowGoalWitness | bounce_goal_witness_source_r1 | bounce_goal_witness_module_r1 |

Each source command is `lake env lean -DautoImplicit=false
SingularityLab/Geometry/<Module>.lean`; each module command is `lake build
SingularityLab.Geometry.<Module>`, via `bash scripts/sg_scoped_verify.sh <tag>`. All failed
sphere/trace runs are preserved unchanged.

At committed source94884642, NINE SAME-SOURCE checks all return rc0/integrity PASS:

- `bg_committed_root_r1`: `lake build SingularityLab`,9178 jobs.
- `bg_committed_scan_r1`: production/audit source scan475 files, zero findings.
- `bg_committed_consumer_audit_r1`: public full general witness, same-S connected package and endpoint.
- `bg_committed_legacy_regression_r1`: old refutations and control/point-fiber regression retained.
- `bg_committed_frozen_goal_audit_r1`: original definitions and endpoint-consumer types retained.
- `bg_committed_global_audit_r1`:11598 constants/8900 public, standard three axioms only;
  local audit PASS.
- Three `bg_committed_kernel_<module-lowercase>_r1`: `lake env leanchecker
  SingularityLab.Geometry.<Module>`, all three new modules non-fresh.

All nine bind the SAME693-item source manifest SHA
`5fbcf987fe8d07d12fce9fe2c6235106687a33a99b8e622028416715edf06aa8`.
Aggregate: `logs/bounce_general_goal_checkpoint/receipt.json`; actual notes readback with SHA:
`logs/bounce_general_goal_checkpoint/readback.json`.
P07PlusSpec SHA remains
`b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`.
Earlier thirteen new modules keep their exact prior checks and unchanged source. This is full
mathematical B acceptance within the ongoing goal; final isolated clean/fresh whole closure V
is explicitly not performed. A OPEN / B PROVED / V FINAL_OPEN / total goal ACTIVE.
