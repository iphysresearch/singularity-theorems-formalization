# Stage21 actual sphere graph: coordinate draft / API readback

2026-11-25 +08. **NOT COMPILED; analytic/API draft only.** Author ran no Lean, lake, validator or source audit and changed no production/root/audit/scripts/HEAD. Parent is the unique validator. HEAD read `e8927e6f3f37b88db6d4fd691e602e97615a1423`, branch `singularity-lab`. The existing actual Tube hypersurface reader is only a read reference; this note does not add an embedded surface witness. G1/G2/G3/new final V remain OPEN.

Draft: `notes/SG_TIDAL_SPHERE_RAW_GRAPH_20261125.lean.txt` (150 lines), SHA256 `2f62af58b3268fbf65265194f8b2b911432b01efdafe61b0185e2fb65e6b5fca`.

## Actual functions and quantifiers

Namespace `SingularityLab.Geometry.RadialWarp.SphereChart`; `E3 = Fin 3 → ℝ`, using the existing Pi norm and actual `Minkowski.E4`. Define `r2 u = ∑ i, (u i)^2`, `D = {u | r2 u < 1}`, `rawGraph j q u = Fin.insertNth j (q * sqrt (1-r2 u)) u`, and `freeProjection j z i = z (j.succAbove i)`. Inputs are only `j : Fin 4`, `q : ℝ`, `hq : q^2=1` for radius/hemisphere assertions. Continuity, smoothness on D and injectivity need no hq. There is no global sign, smoothness or compactness field.

The proposed proof path first establishes the exact actual-coordinate identity

`radiusSquare (rawGraph j q u) = (q*sqrt(1-r2 u))^2 + r2 u`.

If `r2 u ≤ 1`, `Real.sq_sqrt` plus hq gives radius exactly 1. If `1 < r2 u`, the square of the inserted coordinate is nonnegative and the free-coordinate sum is already greater than 1. Thus **all u, including D's exterior, satisfy `1 ≤ radiusSquare (rawGraph j q u)`**, giving the total graph genuine membership in the punctured domain. It is not claimed to be radius one outside the closed unit ball.

On D, `q * rawGraph j q u j = sqrt(1-r2 u) > 0`; the free coordinates are exactly u. The graph is continuous globally because real sqrt is continuous globally. Its C∞At/C∞On assertions are restricted to D, where the sqrt input is strictly positive. No global C∞ assertion across `r2=1` is made.

The actual hemisphere inverse has inputs `radiusSquare z = 1`, `0 < q*z j`, hq. Splitting the radius at j gives `r2 (freeProjection j z)<1`. Using `sqrt((q*z j)^2)=q*z j` proves `abs(z j)=q*z j`; multiplying by q chooses the exact missing coordinate. `Fin.insertNth_eq_iff` then reconstructs z. This is the actual point inverse, without an assumed image/embedding field.

## Exact APIs read in this mathlib checkout

- `Data/Fin/Tuple/Basic.lean:829` `Fin.forall_iff_succAbove (p : Fin (n+1)) : (∀i, P i) ↔ P p ∧ ∀i, P(p.succAbove i)`. Use this for pointwise smoothness; no `succAboveCases` case-name guessing.
- Same file `:847` actual `Fin.removeNth p f i = f(p.succAbove i)` by definition; `:852` `Fin.insertNth`; `:857/:861` simp theorems `Fin.insertNth_apply_same` / `Fin.insertNth_apply_succAbove`.
- Same file `:905` `Fin.insertNth_eq_iff : insertNth p a f = g ↔ a=g p ∧ f=removeNth p g`; `:1041` `Fin.insertNth_self_removeNth p f`.
- `Algebra/BigOperators/Fin.lean:68` `Fin.prod_univ_succAbove` has `@[to_additive]`; its exact generated additive name is **`Fin.sum_univ_succAbove (f : Fin (n+1)→M) (x : Fin(n+1)) : ∑i, f i = f x + ∑i:Fin n, f(x.succAbove i)`**. The draft uses it directly on coordinate squares.
- Same file `:185/:189` generated `Fin.sum_insertNth` and `Fin.add_sum_removeNth` are alternatives; the former is simp. The draft does not need tuple-map/power transport.
- `Data/Fin/SuccPred.lean:863` `Fin.succAbove_predAbove {p : Fin n}{i : Fin(n+1)} (h : i ≠ castSucc p)` has gap `p.castSucc`, not arbitrary j silently. `:872` `succ_succAbove_predAbove` has gap `p.succ`. `:883` `predAbove_succAbove (p : Fin n)(i : Fin n)` also uses `(castSucc p).succAbove`. Therefore the draft uses arbitrary-j `removeNth`/`insertNth_eq_iff` instead of mixing these casts.
- `Topology/Constructions.lean:1034` `Continuous.finInsertNth (i) (hf) (hg)`; actual method invocation `hf.finInsertNth j hg`. No speculative smooth insertion lemma is needed.
- `Analysis/Calculus/ContDiff/Operations.lean:109` `contDiffAt_pi`, `:112` `contDiff_pi`; `:375/:386` finite-sum smoothness. Existing project `RadialWarpMetric.lean:58` already uses `ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2` for the exact E4 radius; the draft uses this same pattern for E3.
- `Analysis/SpecialFunctions/Sqrt.lean:150` `ContDiffAt.sqrt hf (hx : f x ≠0)`; the draft supplies strict positivity on D. `Analysis/Real/Sqrt.lean:178/:181/:189`: `Real.sq_sqrt`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`.
- Parent's next topological step is supported by `Topology/Maps/Basic.lean:218` `Topology.IsEmbedding.of_comp hf hg hgf`, where `g∘f` can be the actual subtype inclusion. This note does not execute that step.

## Parent integration boundary and residual risk

The draft is a proposed proof script, not a checked declaration inventory. Wrapper reducibility, exact type elaboration of the dependent tuple constructors, and any tactic normalization must be tested by root in a fresh production module. There are no proof placeholders in the script. No public type/kernel receipt is supplied for this draft.

Root can define the total same-Tube carrier graph from `rawGraph_mem_domain`. Restricted to D, the actual free projection is a continuous left inverse. Its derivative identity yields injectivity of the actual graph derivative; the actual radius-one identity on the open D yields radial orthogonality of that derivative. These are next proof obligations, **not** established production claims here. The new total carrier map must use the actual Tube metric's U/domain; no automatic identification of changing open carriers is assumed. Parent still must choose j and q locally at each actual radius-one point, prove exact image equality and same-carrier embedding, and supply the actual derivative facts to `Tube.c2_spacelikeHypersurfaceAt_of_coordinates` before building `C2EmbeddedCompactSpacelikeHypersurface`. No global G2 H/N or endpoint conclusion follows from this coordinate note.
