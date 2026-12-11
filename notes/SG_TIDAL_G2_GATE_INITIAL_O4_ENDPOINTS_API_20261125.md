# G2 bounded initial-state block: actual O4 symmetry and explicit bare endpoints

2026-11-25 +08. **NOTCOMPILED. Bounded notes candidate only.**
No Lean/lake/leanchecker/scanner/validator was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler. Candidate
`notes/SG_TIDAL_G2_GATE_INITIAL_O4_ENDPOINTS_20261125.lean.txt`, intended module
`RadialWarpGateInitialO4Endpoints`, 33 proposed public source declarations.

This deliberately stops before the full ALL-line endpoint identification and gate rigidity.
It uses no endpoint-formula, uniform-negative-M or allN provider. The exact unfinished declarations
needed downstream are stated as obligations in this API, not as unproved Lean constants/fields.

## Actual metric and connection O4 symmetry, in the correct topology

`EdotOrthogonal O` means that the actual continuous real linear equivalence
`O : E4 ≃L[ℝ] E4` preserves the explicit coordinate form

`edot V W=Σ_i V_i W_i`.

This is a precise orthogonal-group condition. It is NOT an assertion that O is an isometry for
E4's existing Pi/sup norm; no compatible InnerProductSpace instance is put on that normed type.
The draft proves actual radiusSquare, cosmicTime, radialU, angularQ and g invariance directly
from their coordinate definitions. It then proves

`Gam(a,Oz,OV,OW)=O Gam(a,z,V,W)`

and uses the already proved actual metric connection dictionary `Γ_eq` on the true punctured
domain to derive the identical statement for the actual Levi-Civita Γ. It is not merely a
symmetry of a candidate ODE disconnected from the metric.

The actual global bare-geodesic transport theorem applies the genuine continuous-linear-map
chain rule to γ and γ', and uses that actual Γ equality. Consequently the already proved complete
bare timelike and null circles, postcomposed with any such actual O, remain actual complete bare
geodesics on ℝ. Future orientation and squared speed can subsequently be read through g invariance;
no IsTimelikeFrameAlong is constructed on a rescaled curve here.

## Literal cosmic endpoints constructed from the actual clocks

For the actual rotated unit-p timelike circle, the actual homeomorphism inverse gives its point
at the actual cosmic clock Ψp(t). Direct coordinate algebra proves

`O γp(Ψp(t)) = exp(t)[cos(Bp(t)) Oe0 + sin(Bp(t)) Oe1]`.

The complete null circle similarly gives

`O γnull(Fnull(t)) = exp(t)[cos(Bnull(t)) Oe0 + sin(Bnull(t)) Oe1]`.

Every γ, Ψ, F and angular primitive is an existing actual definition. Neither endpoint formula
is an input assumption. A separate elementary real integral computation supplies the requested
v-form of the endpoints.

For 0≤v≤1 define, literally,

`E_v(t)=∫₀ᵗ [a(u)sqrt(v²+(1−v²)a(u)²)]⁻¹du`,
`Y_v(x,w,t)=cos(v E_v(t))x + E_v(t)sinc(v E_v(t))w`.

The radicand is proved ≥1 from the actual warp lower bound, for the entire allowed v interval.
For 0≤v<1, put r=sqrt(1−v²)>0 and p=v/r. Nonnegative square-root algebra proves

`sqrt(a(t)²+p²)=sqrt(v²+(1−v²)a(t)²)/r`.

It follows that the actual timelike angular density equals v times the literal E kernel, and
hence `Bp(t)=v E_v(t)` as an equality of actual signed primitive integrals.
For v=1, `E_1=Bnull` exactly. The actual sinc coefficient identity

`E sinc(vE) v = sin(vE)`

is proved also when vE=0; no division by v or E is imposed on the endpoint expression.
The resulting public endpoint theorems prove

`O γp(Ψp(t))=exp(t)Y_v(Oe0,v Oe1,t)` for 0≤v<1,
`O γnull(Fnull(t))=exp(t)Y_1(Oe0,Oe1,t)` for v=1.

Thus the formula is proved for the actual rotated complete bare families, including the v=0
unit-p=0 radial case. The arbitrary normalized (x,w) reduction is a remaining actual construction,
not silently assumed from this formula.

## Actual warp and collar facts

The draft proves `collarWarp(0)=1` and global evenness directly from its actual cutoff/square-root
definition. The true whole-inner-collar perturbation germ is located in
`RadialWarpControlledSliceRicci.metric_inner_collar_germ`, not in `RadialWarpCollarInnerJets`.
The latter provides the actual derivatives and square of the warp on its inner interval.

For cosmic t²≤1/64 the draft explicitly proves the actual Q(t)=L(t)=0. For any actual punctured
ambient z with cosmicTime(z)²<1/64, the existing true AMBIENT metric germ is differentiated first;
`Γ_eq_of_firstJet` proves actual perturbed Γ equals actual bare collar Γ there. This is a genuine
neighborhood equality, not an attempted differentiation of a pointwise coincidence.
No identification of arbitrary complete perturbed geodesics with the bare family is claimed yet.

## Actual compact normalized initial-state set

The draft defines the literal set

`K={(x,w)∈E4×E4 : radiusSquare x=1, edot x w=0, radiusSquare w≤1}`

and proves it compact in the actual existing product Pi topology. Its x factor is the already
actual whole S³ carrier, not the Pi-norm unit sphere. Its w factor is bounded in the actual Pi
norm because each coordinate square is bounded by the sum of coordinate squares. The conditions
are closed by the actual continuous coordinate polynomials. The canonical actual state (e0,e1)
is proved to belong to K. No compactness/orthogonal-extension theorem is left as a control field.

## Affine scale constraint for the next block

To normalize the initial cosmic speed of the unit-p timelike family with p=v/sqrt(1−v²), use

`c(v)=sqrt(1−v²)/sqrt2 >0`, `γhat(s)=O γp(c(v)s)`.

Since a(0)=1, direct initial clock algebra gives `τhat'(0)=1/sqrt2` and angular initial speed
`v/sqrt2`. Thus its physical initial velocity is `(x+w)/sqrt2`, with x=Oe0,w=v Oe1.
Its metric square is **−c(v)²=(v²−1)/2**, not −1. The affine rescaling/source-velocity wrapper
has not been supplied in this bounded file and remains to be compiled. One must not build an
IsTimelikeFrameAlong on γhat by pretending it is unit timelike.

For later finite-window openness, use only actual two parallel orthonormal fields and actual
Riemann on γhat; transfer a proved negative M by the actual tidalA/positive-affine matrix identities
back to the original unit timelike γp and then use its actual full-three frame. This block does
not add that continuity or negativity as a hypothesis.

## Exact remaining proof chain

1. Construct, from every actual K state (x,w), an edot-orthogonal continuous linear equivalence O
   with Oe0=x and, if v=sqrt(radiusSquare w)>0, Oe1=w/v. Use the genuine EuclideanSpace (Fin 4)
   equivalence/orthonormal extension, not an incompatible E4 inner-product instance. At v=0 prove
   w=0 and extend x alone. No continuity of the selected O is needed because the endpoint formula
   itself contains only x,w and the continuous sinc expression.
2. Prove the actual positive-affine normalization above and use actual bare geodesic IVP uniqueness
   to identify the maximal curve with the same normalized initial state. This must be a theorem,
   not an endpoint-formula field.
3. Prove joint/compact-window continuity of E_v and the actual endpoint pair on K. The kernel's
   proven radicand≥1 and actual smooth warp give a direct dominated integral proof, including v=0.
4. From actual warp evenness derive E_v(-h)=−E_v(h). Let D(v)=v E_v(h). Prove 0≤D(v)≤D(1)≤h<π/4
   and strict D(v)<D(1) when v<1 by the strict positive integrand comparison on the actual finite h
   interval (h=1/32). Prove the endpoint-direction dot product equals cos(2D(v)); exact reference
   endpoint equality then forces v=1 by strict cosine on [0,π]. Recover x=e0,w=e1 from the sum and
   difference using the proved positive cos(D1),sin(D1). These rigidity statements are NOT yet
   declarations in this candidate.
5. Use the actual compact K and the continuous endpoint-pair map to show every neighborhood of
   (e0,e1) contains all states whose two endpoint points lie in sufficiently small actual caps.
6. For arbitrary actual complete causal curves in the perturbed gated metric, first prove their
   cosmic clock crosses both gates. On the ACTUAL preimage of the open inner collar, use the true
   metric-germ/Γ equality, actual monotone clock and geodesic uniqueness to identify the curve with
   the same bare normalized state. Do not assume it stays in the collar until a predicted time.
7. Actual finite-window two-parallel-field/Riemann continuity and negative-M openness, ALL-line N,
   same-spacetime global G2 strict witness and new final V remain OPEN.

This file closes a bounded preparatory route only. Every proposed declaration, import and axiom
still needs root-only Lean receipts; no old ABV/G1 receipt counts as its validation.
