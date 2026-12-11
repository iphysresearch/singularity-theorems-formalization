import SingularityLab.Geometry.SG28Root
import SingularityLab.Geometry.C2CompactBase

/-!
# SG-29 C1 (main): length-maximality, the actual corner surgery and affine splice rigidity

Written and type-checked **before** any SG-29 main proof (contract §8, execution §4).  Every
target is a transparent `Prop` built only from actual inputs, the frozen SG-27/SG-28 data
(`CCPiece`, `IsPWFutureCausalC2`, `properTimeC2`, `IsSpacetimeGeodesic`,
`IsMaximalSpacetimeGeodesic`) and the pure splice of `SG28Spec`.  No target takes a proportionality
certificate, an already-given common geodesic, a replacement/existence certificate, a convexity or
geodesic-convexity hypothesis, a chronology condition, or a length-improvement certificate as an
input: each of those is an output.

* `LengthMaxIn` (§3): the actual comparison class — an actual finite piecewise future causal curve
  on its own parameter interval, entirely in the open set `C`, that is not shorter than **every**
  such competitor in `C` with the same two endpoints.  The competitor interval `[u,v]` and its
  parametrisation are arbitrary.  This is deliberately a different name from
  `IsMaximalSpacetimeGeodesic`, which is only maximality of the ODE domain at the same affine
  parameter and says nothing about proper-time length.
* `threeSplice` (§4 construction): the actual three-piece curve `σ₀` on `[a,a']`, the reparametrised
  radial `r` on `(a',b']`, `σ₁` on `(b',b]`.
* `CornerSurgeryProps` (§4): for any open `C`, two actual `C¹` future causal pieces on `[a,m]` and
  `[m,b]` with a common join, all values in `C`, and same-point actual velocities that are not
  positive multiples, and any window `a < α < m < β < b`, there are `α < a' < m < b' < β` and an
  actual future timelike radial `r` on `[0,1]` with the shortened endpoints, all of `r` in `C`, and
  the shortened chain strictly shorter than `r`; the three-piece spliced curve is an actual finite
  piecewise future causal curve on the **original** `[a,b]`, stays in `C`, keeps both original
  endpoints, agrees with the two original pieces on the two closed outer segments, and its actual
  length is the sum of the three piece lengths and is strictly larger than the original splice.
* `MaxForcesProportionalProps` (§5): for the same two actual `C¹` causal pieces, if the original
  splice is length-maximal in `C`, then the two actual join velocities are positively proportional.
  Only this necessary condition for two causal pieces; no geodesic conclusion.
* `geodesicShift` / `geodesicTheta` (§6 constructions): `φ(s) = m + (s−m)/k` and the piecewise
  affine `θ(t) = t` (`t ≤ m`), `m + k(t−m)` (`m ≤ t`).
* `GeodesicSpliceRigidityProps` (§6): if the two original pieces are moreover actual space-time
  geodesics on parameter sets containing the closed pieces and the splice is length-maximal in `C`,
  then there are `k > 0` and one actual maximal space-time geodesic `Γ` on `J` with the same
  position and preferred velocity at `m` that contains `I₀` and `φ⁻¹(I₁)` and agrees with `γ₀` and
  `γ₁ ∘ φ` there; hence `T = m + k(b−m)`, the whole `[a,T]` lies in `J`, the segment `[a,T]` is an
  actual nonzero future causal piece of actual length equal to the original splice, and the original
  splice is `Γ ∘ θ`.  Nothing is claimed about the ODE domain `J` as a whole being length-maximal,
  complete, or timelike.

Nothing here claims that an arbitrary finite piecewise length-maximal curve is a pregeodesic, that
an arbitrary corner-free `C¹` curve is a geodesic, or any part of the complete `C²` Hawking–Penrose
statement.  The two original pieces are given as actual affine geodesics.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- §3 **length maximality inside an open set**: `c` is an actual finite piecewise future causal
curve on `[a,b]`, stays in `C`, and no actual finite piecewise future causal competitor in `C`
with the same two endpoints (arbitrary interval and parametrisation) is longer.  `C` may be `univ`;
no convexity, geodesic convexity or chronology condition is assumed.  This is not
`IsMaximalSpacetimeGeodesic`: the latter constrains the ODE domain at a fixed affine parameter and
makes no proper-time comparison. -/
def LengthMaxIn (S : LorentzSpacetimeC2 E X) (C : Set X) (c : ℝ → X) (a b : ℝ) : Prop :=
  S.IsPWFutureCausalC2 c a b ∧
  (∀ t ∈ Icc a b, c t ∈ C) ∧
  ∀ (d : ℝ → X) (u v : ℝ), S.IsPWFutureCausalC2 d u v →
    (∀ t ∈ Icc u v, d t ∈ C) → d u = c a → d v = c b →
    S.properTimeC2 d u v ≤ S.properTimeC2 c a b

/-- (Construction) §4 the three-piece candidate: the first original piece up to `a'`, the actual
radial reparametrised to `[a', b']`, and the second original piece from `b'`. -/
noncomputable def threeSplice (σ₀ r σ₁ : ℝ → X) (a' b' : ℝ) : ℝ → X :=
  fun t => if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t

/-- §4 **actual corner surgery at an arbitrary open `C`**: two actual `C¹` future causal pieces with
a common join, both entirely in `C`, and same-point actual velocities that are not positive
multiples, produce for every window `a < α < m < β < b` internal parameters `α < a' < m < b' < β`
and an actual future timelike radial `r` on `[0,1]` from `σ₀ a'` to `σ₁ b'`, entirely in `C`, with
the shortened chain strictly shorter than `r`; and the three-piece curve is an actual finite
piecewise future causal curve on the original `[a,b]`, stays in `C`, keeps the original endpoints,
agrees with `σ₀` on `[a,a']` and with `σ₁` on `[b',b]`, has the additive actual length and is
strictly longer than the original splice.  All of `a'`, `b'`, `r`, the chart and the comparison data
are outputs; `C`-containment of the radial is proved internally, not assumed. -/
def CornerSurgeryProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ C) → (∀ t ∈ Icc m b, σ₁ t ∈ C) →
    (∀ c : ℝ, 0 < c → vel (E := E) σ₁ m ≠ c • vel (E := E) σ₀ m) →
    ∀ α β : ℝ, a < α → α < m → m < β → β < b →
      ∃ (a' b' : ℝ) (r : ℝ → X),
        α < a' ∧ a' < m ∧ m < b' ∧ b' < β ∧
        S.TLPiece r 0 1 ∧ r 0 = σ₀ a' ∧ r 1 = σ₁ b' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, r t ∈ C) ∧
        S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' < S.properTimeC2 r 0 1 ∧
        S.IsPWFutureCausalC2 (threeSplice σ₀ r σ₁ a' b') a b ∧
        (∀ t ∈ Icc a b, threeSplice σ₀ r σ₁ a' b' t ∈ C) ∧
        threeSplice σ₀ r σ₁ a' b' a = σ₀ a ∧
        threeSplice σ₀ r σ₁ a' b' b = σ₁ b ∧
        EqOn (threeSplice σ₀ r σ₁ a' b') σ₀ (Icc a a') ∧
        EqOn (threeSplice σ₀ r σ₁ a' b') σ₁ (Icc b' b) ∧
        S.properTimeC2 (threeSplice σ₀ r σ₁ a' b') a b
          = S.properTimeC2 σ₀ a a' + S.properTimeC2 r 0 1 + S.properTimeC2 σ₁ b' b ∧
        S.properTimeC2 (splice σ₀ σ₁ m) a b < S.properTimeC2 (threeSplice σ₀ r σ₁ a' b') a b

/-- §5 **maximality forces positive proportionality** for two actual `C¹` causal pieces: if their
splice is length-maximal in the open `C`, the two actual join velocities are positively
proportional.  No geodesic conclusion: this only forces the proportionality at the join. -/
def MaxForcesProportionalProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ), a < m → m < b →
    S.CCPiece σ₀ a m → S.CCPiece σ₁ m b → σ₀ m = σ₁ m →
    (∀ t ∈ Icc a m, σ₀ t ∈ C) → (∀ t ∈ Icc m b, σ₁ t ∈ C) →
    LengthMaxIn S C (splice σ₀ σ₁ m) a b →
    ∃ k : ℝ, 0 < k ∧ vel (E := E) σ₁ m = k • vel (E := E) σ₀ m

/-- (Construction) §6 the positive affine reparametrisation `s ↦ m + (s − m)/k`. -/
noncomputable def geodesicShift (m k s : ℝ) : ℝ := m + (s - m) / k

/-- (Construction) §6 the piecewise positive affine parameter relation: identity on `(−∞,m]` and
`t ↦ m + k(t − m)` on `[m,∞)`. -/
noncomputable def geodesicTheta (m k t : ℝ) : ℝ := if t ≤ m then t else m + k * (t - m)

/-- §6 **actual affine splice rigidity**: given actual space-time geodesics `γ₀` on `I₀` and `γ₁`
on `I₁` whose restrictions to `[a,m]`/`[m,b]` are actual `C¹` causal pieces with a common join, all
in the open `C`, and whose splice is length-maximal in `C`, there are `k > 0` and one actual maximal
space-time geodesic `Γ` on `J` with `Γ m = γ₀ m` and the same preferred velocity at `m`, containing
`I₀` and `φ⁻¹(I₁)` and agreeing with `γ₀` and `γ₁ ∘ φ` on them.  Consequently `T = m + k(b−m)`,
`[a,T] ⊆ J`, `Γ a = γ₀ a`, `Γ T = γ₁ b`, the actual length of `Γ` on `[a,T]` equals the length of
the original splice, and the original splice is `Γ ∘ θ`.  Nothing is claimed about `J` as a whole
(length-maximality, completeness, timelike), and for `k ≠ 1` the original parametrisation is not
claimed to be `C¹` or affine. -/
def GeodesicSpliceRigidityProps (S : LorentzSpacetimeC2 E X) : Prop :=
  ∀ (C : Set X), IsOpen C →
  ∀ (γ₀ : ℝ → X) (I₀ : Set ℝ) (γ₁ : ℝ → X) (I₁ : Set ℝ),
    S.IsSpacetimeGeodesic γ₀ I₀ → S.IsSpacetimeGeodesic γ₁ I₁ →
  ∀ a m b : ℝ, a < m → m < b → Icc a m ⊆ I₀ → Icc m b ⊆ I₁ →
    S.CCPiece γ₀ a m → S.CCPiece γ₁ m b → γ₀ m = γ₁ m →
    (∀ t ∈ Icc a m, γ₀ t ∈ C) → (∀ t ∈ Icc m b, γ₁ t ∈ C) →
    LengthMaxIn S C (splice γ₀ γ₁ m) a b →
    ∃ (k : ℝ) (Γ : ℝ → X) (J : Set ℝ),
      0 < k ∧ S.IsMaximalSpacetimeGeodesic Γ J ∧ m ∈ J ∧ Γ m = γ₀ m ∧
      vel (E := E) Γ m = vel (E := E) γ₀ m ∧
      I₀ ⊆ J ∧ {s : ℝ | geodesicShift m k s ∈ I₁} ⊆ J ∧
      EqOn γ₀ Γ I₀ ∧ EqOn (fun s => γ₁ (geodesicShift m k s)) Γ {s : ℝ | geodesicShift m k s ∈ I₁} ∧
      Icc a (m + k * (b - m)) ⊆ J ∧
      Γ a = γ₀ a ∧ Γ (m + k * (b - m)) = γ₁ b ∧
      S.IsPWFutureCausalC2 Γ a (m + k * (b - m)) ∧
      (∀ t ∈ Icc a (m + k * (b - m)), Γ t ∈ C) ∧
      S.properTimeC2 Γ a (m + k * (b - m)) = S.properTimeC2 (splice γ₀ γ₁ m) a b ∧
      ∀ t ∈ Icc a b, splice γ₀ γ₁ m t = Γ (geodesicTheta m k t)

/-- **Main root** (§3, §4, §5, §6): a single space-time carries length maximality semantics, the
actual corner surgery, the join proportionality consequence and the actual affine splice rigidity. -/
def MainRoot (S : LorentzSpacetimeC2 E X) : Prop :=
  CornerSurgeryProps S ∧ MaxForcesProportionalProps S ∧ GeodesicSpliceRigidityProps S

end SG29Spec

end SingularityLab.Geometry
