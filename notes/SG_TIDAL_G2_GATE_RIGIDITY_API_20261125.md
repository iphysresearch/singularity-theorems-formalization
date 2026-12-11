# G2 actual endpoint pair: continuity, exact rigidity and compact cap forcing

2026-11-25 +08. **NOTCOMPILED. Pure notes analysis, not a kernel receipt.**
No Lean/lake/leanchecker/scanner/validator was invoked. No production/root/audit/scripts/HEAD
mutation. Root remains sole serial compiler. Candidate
`notes/SG_TIDAL_G2_GATE_RIGIDITY_20261125.lean.txt`, intended module
`RadialWarpGateRigidity`, 33 proposed public source declarations.
It depends on the preceding NOTCOMPILED `RadialWarpGateInitialO4Endpoints` and
`RadialWarpGateComponent` candidates; this note does not relabel either as validated.

## Fixed actual state set and endpoint map

The state set is the actual compact coordinate set already defined in the preceding candidate:

`K={(x,w): radiusSquare(x)=1, edot(x,w)=0, radiusSquare(w)≤1}`,
`v=sqrt(radiusSquare(w))∈[0,1]`.

The fixed cosmic height is exactly Gate.height=1/32 and the warp is the actual collarWarp.
For this actual warp define

`E_v(t)=∫₀ᵗ [a(u)sqrt(v²+(1−v²)a(u)²)]⁻¹du`,
`D(v)=v E_v(h)`, `F(v)=E_v(h)sinc(D(v))`.

The raw endpoint pair on K is exactly

`Φ(x,w)=(exp(h)[cos D(v)x+F(v)w], exp(-h)[cos D(v)x−F(v)w])`.

No endpoint formula for an arbitrary geodesic is an input. These expressions are defined by the
actual fixed finite integrals and literal coordinate operations, independently of any Jacobi or
focal solution. The preceding actual rotated TL/NL endpoint theorem is the geometric route for
subsequently identifying this fixed map with actual geodesic endpoints; the remaining all-line
identification is listed separately below.

## Actual continuous extension, not an assumption beyond the physical interval

Outside v∈[0,1], the literal radicand need not stay positive. The draft therefore explicitly defines
`clampSpeed(v)=max(0,min(1,v))` ONLY to extend the integration kernel continuously. It proves the
clamp lies in [0,1] and equals v on the physical interval. The actual warp lower bound implies

`v²+(1−v²)a(t)² ≥1`

throughout that interval, so every denominator is proved nonzero. The extended kernel is jointly
continuous on all ℝ². Actual fixed-interval parametric integration on compact Icc, with the genuine
Icc/Ioc/interval-integral dictionaries and both signed orientations, proves the extended E is
continuous in its parameter. It equals the original E on K.

Composing with the actual continuous speed sqrt(radiusSquare(w)), continuous sin/cos/sinc and
literal coordinate operations proves a globally continuous extension Φ:E4×E4→E4×E4. On K it is
proved equal to the exact formula above. The clamp is not silently applied to an actual physical
curve or to D on K, and no continuity/negative-M neighborhood is supplied as a provider.

## Actual signed even-warp primitive and strict scalar angle

The previously drafted actual collarWarp evenness gives kernel(-t)=kernel(t). The true signed
`intervalIntegral.integral_comp_neg` identity then proves `E_v(-h)=-E_v(h)` without assuming it.
Together with cos(-x)=cos x and sinc(-x)=sinc x, this identifies the second component of Φ with the
literal raw endpoint formula at cosmic -h.

For every v∈[0,1], the actual positive continuous kernel has a strictly positive finite integral
on [0,h]. In particular D1=D(1)>0. At v=1 the actual E is the canonical null angular primitive;
the actual warp a≥1 gives `D1≤h<π/4`.

For 0≤v<1, put R=sqrt(v²+(1−v²)a(t)²). Since a>0 and 1−v²>0, the draft proves **R>v** and hence

`v/[a(t)R] < 1/a(t)`

at every t. Both integrands are actually continuous/finite-integrable. The existing strict finite
interval integral theorem then proves `D(v)<D1`. Thus for every physical speed

`0≤D(v)≤D1`, with equality D(v)=D1 forcing v=1.

This does not infer strict integral inequalities from a default-zero integral or from mere
pointwise nonnegativity.

## Exact two-point rigidity, including v=0

The elementary coefficient identity `F(v)v=sin D(v)` holds also when v=0. Literal edot algebra gives

`edot(cos D x+F w,cos D x−F w)=cos²D−F²v²=cos(2D)`.

No division by v is made; the v=0 branch is included in this same proof. For the canonical actual
state (e0,e1), v=1 and the fixed raw endpoint pair is proved equal to the actual Gate points
`(pointPlus,pointMinus)`, including the negative-time angular primitive identity.

If a state in K has exactly that endpoint pair, the two nonzero exp factors are canceled using
actual inverse scalar multiplication. Taking the actual edot of the normalized endpoint directions
gives cos(2D(v))=cos(2D1). Both arguments are proved to lie in [0,π]; the existing strictly decreasing
cosine on that interval is injective. Therefore D(v)=D1, and strict finite-integral comparison gives
v=1. The sum and difference of the two endpoint equations then recover x=e0 and w=e1, because the
actual bounds 0<D1<π/4 prove cos D1>0 and sin D1>0.

`endpointPair_fiber_canonical` thus proves the exact target fiber on the compact physical K is the
singleton canonical state. It is not a fiber predicate assumed by the final cap theorem.

## Small caps force any actual initial-state neighborhood

`small_caps_force_initial_neighborhood` takes any actual open W⊆E4×E4 containing (e0,e1) and proves

`∃ε>0, ∀z∈K, dist(Φ(z).1,pointPlus)<ε →`
`                    dist(Φ(z).2,pointMinus)<ε → z∈W`.

The proof constructs B=Φ''(K\W). The actual compactness of K, openness of W and actual continuity
of the SPECIFIC Φ prove B compact and closed. The proved singleton target fiber shows the actual
reference pair is outside B. A genuine positive metric ball in Bᶜ then supplies ε; the actual
product metric formula max(dist₁,dist₂) turns the two cap inequalities into membership in that
ball. This is a compact topology proof, not an informal assertion that approximate endpoint equality
must approximate initial data.

W is arbitrary in this pure theorem. If later it is a negative-M initial-data neighborhood, that
neighborhood must first be proved from actual flow/parallel-field/Riemann continuity; no such
condition is defined or assumed here, and this theorem does not supply it.

## Precise remaining geometric obligations

The preceding/current candidates need actual Lean elaboration/root/public-type/axiom receipts and
independent review. No compiler acceptance is claimed here; tactic/elaboration issues may remain.
The actual O4 extension for arbitrary K states, positive-affine normalization of the initial cosmic
speed, and actual bare geodesic IVP uniqueness are still OPEN. For a normalized timelike curve the
metric square is −c², not −1; this block constructs no inappropriate unit timelike frame.

For arbitrary complete causal geodesics of the perturbed gated spacetime one must still prove
cosmic gate crossing, normalize the actual same initial data, use the true ambient inner-collar
metric germ/actual Γ equality on its actual preimage, and identify the endpoints by genuine geodesic
uniqueness. Only then may the above SPECIFIC Φ-cap theorem control those physical initial states.
No such arbitrary-geodesic endpoint formula is a hypothesis or conclusion of this draft.

Actual finite-window two-parallel-field/Riemann dependence, negative-M openness, positive-affine
transport back to unit TL, all prescribed lines satisfying N, the final same-spacetime G2 strict
witness and new combined final V remain OPEN. The plane wave and independent controls are not
substituted for that instance, and no old ABV receipt is reused.
