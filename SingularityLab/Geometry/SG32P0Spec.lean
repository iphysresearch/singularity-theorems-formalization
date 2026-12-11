import SingularityLab.Geometry.SG31CtlSpec

/-!
# SG-32 P0 C1: consumer control and positive genericity witnesses on the actual plane wave `Spw`

Registered and type-checked **before** any SG-32 P0 proof (P0 C1 commit).  The P0 round only
repairs the SG31-R semantic findings S2 (the contract §2.6 consumer control instance was missing;
no machine witness that the M1/M2/M4/consumer premises are jointly satisfiable, the only
genericity control being negative); the S3 chronology correction is in the P0 notes.  Nothing here
touches the trapped-surface bridge.

Only the frozen actual `C²` plane wave `SG23Spec.Spw` (`q ≡ 2`, metric
`g = −H du² − 2 du dv + dx² + dy²`, `H = q (x² + y²)/2`) and its axes `PlaneWave.gamT` (unit
timelike, velocity `vT = (1, 1/2, 0, 0)`), `PlaneWave.gamN` (null, velocity `∂_u`) and
`PlaneWave.gamK` (null, velocity `∂_v`) are used.

Explicit objects (transparent constructions; no conclusion is stored in them):

* `lPW = ∂_v`, `ePW = (∂_x, ∂_y)` along `gamN` (constant fields; the null frame is `(γ', l, e)`);
* `jPS j t = sin t • ePW j t`: the point-source screen Jacobi fields `sin t e_j`;
* `wT = (1, −1/2, 0, 0)`, `eTPW = (wT, ∂_x, ∂_y)` along `gamT` (constant fields);
* premise bundles `M1Premises`, `M2Premises`, `M4Premises`, `ConsumerPremises`: the hypotheses of
  the frozen SG-31 roots `C2ActualTimelikeFocusing`, `C2ActualNullFocusing`, `CompleteFocusNoMax`,
  `C2ActualFocusingConsumer` at one instance, binder by binder in the same order;
  `M1Conclusion`, `M2Conclusion`, `M4Conclusion`, `ConsumerFirstAlt` are their conclusions.

Registered control targets (P0-1 … P0-12):

* P0-1 `P0NullFrame`: `(gamN, lPW, ePW)` is an actual parallel null frame on `ℝ`.
* P0-2 `P0PointSource`: `jPS` are actual `C²` Jacobi fields with `J(0) = 0`, `D_tJ_j(0) = e_j(0)`,
  and `A(t) = sin t • 1`, `P(t) = cos t • 1`.
* P0-3 `P0ReconvergingAt`: with this explicit frame `det A(3π/4) ≠ 0` and `θ(3π/4) = −2`, and
  `C2ReconvergingAt Spw 2 gamN univ (3π/4) (−2)` (contract §2.6 data).
* P0-4 `P0ConsumerPremises`: every hypothesis of `C2ActualFocusingConsumer` holds at
  `(d, G, D, t₁, θ₁) = (2, gamN, univ, 3π/4, −2)`.
* P0-5 `P0ConsumerOutcome`: the future-incompleteness alternative fails on `D = univ`, and the
  first alternative holds with the consumer bound `t₁ + d/(−θ₁) = 3π/4 + 1`: some `b` with
  `3π/4 < b ≤ 3π/4 + 1`, `[0,b] ⊆ D`, actual conjugacy `(0,b)`, and no segment `[0,c]`, `c > b`,
  length-maximal in any open set containing it.  The statement does **not** say `b = π`.
* P0-6 `P0PiWitness` (separate from the consumer): `π` lies in `(3π/4, 3π/4 + 1]`, `(0, π)` is an
  actual conjugate pair, the explicit tensor has `det A(π) = 0` and `det A(t) ≠ 0` on `(0, π)`,
  and no segment `[0,c]`, `c > π`, is length-maximal in any open set containing it.
* P0-7 `P0GenericNull`: the screen tidal matrix along `gamN` is `1`, and `gamN` is generic
  (`IsGenericAtC2`) at every parameter.
* P0-8 `P0TimelikeFrame`: `(gamT, eTPW)` is an actual parallel timelike orthonormal frame on `ℝ`.
* P0-9 `P0GenericTimelike`: the tidal matrix along `gamT` is `diag(0,1,1)`, and `gamT` is generic
  at every parameter.
* P0-10 `P0JointPremises`: in the one actual space-time `Spw`, the M1 premises hold on `gamT`
  (`d = 3`), the M2 premises on `gamN` (`d = 2`), the M4 premises on both `gamT` and `gamN`
  (`d = 2`), and the consumer premises on `gamN` — separate geodesic witnesses (see P0-12).
* P0-11 `P0RootsFire`: the M1 conclusion on `gamT`, the M2 conclusion on `gamN` and the M4
  conclusion on `gamT` and on `gamN`.
* P0-12 negative controls `P0NegControls`: (a) the explicit tensor has `θ(π/4) = +2` (no
  reconvergence before `π/2` in this frame); (b) `gamK` satisfies every M2 premise except
  genericity, and is generic at no parameter; (c) for every actual `S`, no curve satisfies both the
  M1 and the M2 premise bundles (timelike vs null speed), so one geodesic cannot serve both.

Intended proofs (to be checked by the binding file): P0-3/P0-7/P0-9 through the explicit frames and
the frozen `genericTidalIff`; P0-5 by applying the frozen `c2ActualFocusingConsumer`; P0-11 by
applying the frozen `c2ActualTimelikeFocusing`, `c2ActualNullFocusing`, `completeFocusNoMax`.
Nothing here proves the trapped-surface `B₀` identification, global causality, the three HP
triggers or the complete `C²` Hawking–Penrose statement; P-03 stays OPEN.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32P0Spec

open Set MatrixODE SG31Spec
open Minkowski (E4 ev)

/-! ### Premise and conclusion bundles of the frozen SG-31 roots (one instance) -/

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Hypotheses of `C2ActualTimelikeFocusing` at `(d, γ)`. -/
def M1Premises (S : LorentzSpacetimeC2 E X) (d : ℕ) (γ : ℝ → X) : Prop :=
  Module.finrank ℝ E = d + 1 ∧ S.IsSpacetimeGeodesic γ univ ∧
    (∀ t, S.gA γ (vel γ) (vel γ) t < 0) ∧ PlateauAverageNonneg (S.ricA γ) ∧
    ∃ t, IsGenericAtC2 S (γ t) (vel γ t)

/-- Conclusion of `C2ActualTimelikeFocusing` at `γ`. -/
def M1Conclusion (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) : Prop :=
  S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b

/-- Hypotheses of `C2ActualNullFocusing` at `(d, γ)`. -/
def M2Premises (S : LorentzSpacetimeC2 E X) (d : ℕ) (γ : ℝ → X) : Prop :=
  Module.finrank ℝ E = d + 1 + 1 ∧ S.IsSpacetimeGeodesic γ univ ∧
    (∀ t, S.gA γ (vel γ) (vel γ) t = 0) ∧ (∃ t₀, vel (E := E) γ t₀ ≠ 0) ∧
    PlateauAverageNonneg (S.ricA γ) ∧ ∃ t, IsGenericAtC2 S (γ t) (vel γ t)

/-- Conclusion of `C2ActualNullFocusing` at `γ`. -/
def M2Conclusion (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) : Prop :=
  S.IsMaximalSpacetimeGeodesic γ univ ∧ ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
    ∃ J : ℝ → E, S.IsJacobiAlong γ J univ ∧ J a = 0 ∧ J b = 0 ∧
      ∀ μ : ℝ, S.covDA γ J a ≠ μ • vel γ a

/-- Hypotheses of `CompleteFocusNoMax` at `(d, γ)`. -/
def M4Premises (S : LorentzSpacetimeC2 E X) (d : ℕ) (γ : ℝ → X) : Prop :=
  Module.finrank ℝ E = d + 1 + 1 ∧ S.IsSpacetimeGeodesic γ univ ∧
    (∀ t, S.gA γ (vel γ) (vel γ) t ≤ 0) ∧ (∃ t₀, vel (E := E) γ t₀ ≠ 0) ∧
    PlateauAverageNonneg (S.ricA γ) ∧ ∃ t, IsGenericAtC2 S (γ t) (vel γ t)

/-- Conclusion of `CompleteFocusNoMax` at `γ`. -/
def M4Conclusion (S : LorentzSpacetimeC2 E X) (γ : ℝ → X) : Prop :=
  ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
    ∀ a' c : ℝ, a' ≤ a → b < c → S.CCPiece γ a' c → ∀ C : Set X, IsOpen C →
      (∀ t ∈ Icc a' c, γ t ∈ C) → ¬ SG29Spec.LengthMaxIn S C γ a' c

/-- Hypotheses of `C2ActualFocusingConsumer` at `(d, G, D, t₁, θ₁)`. -/
def ConsumerPremises (S : LorentzSpacetimeC2 E X) (d : ℕ) (G : ℝ → X) (D : Set ℝ)
    (t₁ θ₁ : ℝ) : Prop :=
  Module.finrank ℝ E = d + 1 + 1 ∧ 0 < d ∧ S.IsMaximalSpacetimeGeodesic G D ∧ (0 : ℝ) ∈ D ∧
    S.gA G (vel G) (vel G) 0 = 0 ∧ C2ReconvergingAt S d G D t₁ θ₁ ∧
    ∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t

/-- First (conjugate-point) alternative of `C2ActualFocusingConsumer` with bound `T`. -/
def ConsumerFirstAlt (S : LorentzSpacetimeC2 E X) (G : ℝ → X) (D : Set ℝ) (t₁ T : ℝ) : Prop :=
  ∃ b ∈ D, t₁ < b ∧ b ≤ T ∧ Icc 0 b ⊆ D ∧ S.IsConjugateAlong G D 0 b ∧
    ∀ c ∈ D, b < c → S.CCPiece G 0 c → ∀ C : Set X, IsOpen C →
      (∀ t ∈ Icc 0 c, G t ∈ C) → ¬ SG29Spec.LengthMaxIn S C G 0 c

end Bundles

/-! ### Explicit objects on `Spw` -/

/-- (Construction) null partner `l = ∂_v` along `gamN`. -/
noncomputable def lPW : ℝ → E4 := fun _ => ev 1

/-- (Construction) screen frame `(∂_x, ∂_y)` along `gamN`. -/
noncomputable def ePW : Fin 2 → ℝ → E4 := fun i _ => ![ev 2, ev 3] i

/-- (Construction) point-source screen Jacobi fields `J_j(t) = sin t • e_j`. -/
noncomputable def jPS : Fin 2 → ℝ → E4 := fun j t => Real.sin t • ePW j t

/-- (Construction) the unit spatial vector `(1, −1/2, 0, 0)` orthogonal to `vT`. -/
noncomputable def wT : E4 := ![1, -1 / 2, 0, 0]

/-- (Construction) spatial frame `(wT, ∂_x, ∂_y)` along `gamT`. -/
noncomputable def eTPW : Fin 3 → ℝ → E4 := fun i _ => ![wT, ev 2, ev 3] i

/-! ### Registered P0 control targets -/

/-- P0-1: explicit parallel null frame along the null axis. -/
def P0NullFrame : Prop :=
  SG23Spec.Spw.IsNullFrameAlong PlaneWave.gamN lPW ePW univ

/-- P0-2: explicit point-source screen tensor `A = sin t • 1`, `P = cos t • 1`. -/
def P0PointSource : Prop :=
  (∀ j, SG23Spec.Spw.IsJacobiAlong PlaneWave.gamN (jPS j) univ) ∧ (∀ j, jPS j 0 = 0) ∧
    (∀ j, SG23Spec.Spw.covDA PlaneWave.gamN (jPS j) 0 = ePW j 0) ∧
    ∀ t : ℝ, SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS t =
        Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      SG23Spec.Spw.jacobiMatA' PlaneWave.gamN ePW jPS t =
        Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- P0-3: contract §2.6 reconverging data `θ(3π/4) = −2` on `gamN`. -/
def P0ReconvergingAt : Prop :=
  ((SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS (3 * Real.pi / 4)).det ≠ 0 ∧
    theta (SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS (3 * Real.pi / 4))
      (SG23Spec.Spw.jacobiMatA' PlaneWave.gamN ePW jPS (3 * Real.pi / 4)) = -2) ∧
    C2ReconvergingAt SG23Spec.Spw 2 PlaneWave.gamN univ (3 * Real.pi / 4) (-2)

/-- P0-4: all hypotheses of the consumer at `(2, gamN, univ, 3π/4, −2)`. -/
def P0ConsumerPremises : Prop :=
  ConsumerPremises SG23Spec.Spw 2 PlaneWave.gamN univ (3 * Real.pi / 4) (-2)

/-- P0-5: the consumer outcome at this data (incompleteness alternative excluded; bound
`3π/4 + 2/2`); `b` is not claimed to equal `π`. -/
def P0ConsumerOutcome : Prop :=
  (¬ ∀ t ∈ (univ : Set ℝ), t < 3 * Real.pi / 4 + 1) ∧
    ConsumerFirstAlt SG23Spec.Spw PlaneWave.gamN univ (3 * Real.pi / 4) (3 * Real.pi / 4 + 1)

/-- P0-6: the explicit conjugate point `π` (separate witness, not forced by the consumer). -/
def P0PiWitness : Prop :=
  3 * Real.pi / 4 < Real.pi ∧ Real.pi ≤ 3 * Real.pi / 4 + 1 ∧
    SG23Spec.Spw.IsConjugateAlong PlaneWave.gamN univ 0 Real.pi ∧
    (SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS Real.pi).det = 0 ∧
    (∀ t ∈ Ioo 0 Real.pi, (SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS t).det ≠ 0) ∧
    ∀ c : ℝ, Real.pi < c → SG23Spec.Spw.CCPiece PlaneWave.gamN 0 c → ∀ C : Set E4, IsOpen C →
      (∀ t ∈ Icc 0 c, PlaneWave.gamN t ∈ C) →
        ¬ SG29Spec.LengthMaxIn SG23Spec.Spw C PlaneWave.gamN 0 c

/-- P0-7: positive genericity along the null axis (screen tidal matrix `1`). -/
def P0GenericNull : Prop :=
  (∀ t : ℝ, SG23Spec.Spw.tidalA PlaneWave.gamN ePW t = 1) ∧
    ∀ t : ℝ, IsGenericAtC2 SG23Spec.Spw (PlaneWave.gamN t) (vel PlaneWave.gamN t)

/-- P0-8: explicit parallel timelike orthonormal frame along the timelike axis. -/
def P0TimelikeFrame : Prop :=
  SG23Spec.Spw.IsTimelikeFrameAlong PlaneWave.gamT eTPW univ

/-- P0-9: positive genericity along the timelike axis (tidal matrix `diag(0,1,1)`). -/
def P0GenericTimelike : Prop :=
  (∀ t : ℝ, SG23Spec.Spw.tidalA PlaneWave.gamT eTPW t = Matrix.diagonal ![0, 1, 1]) ∧
    ∀ t : ℝ, IsGenericAtC2 SG23Spec.Spw (PlaneWave.gamT t) (vel PlaneWave.gamT t)

/-- P0-10: joint satisfiability of the M1/M2/M4/consumer premises in `Spw` (separate geodesic
witnesses `gamT`, `gamN`). -/
def P0JointPremises : Prop :=
  M1Premises SG23Spec.Spw 3 PlaneWave.gamT ∧ M2Premises SG23Spec.Spw 2 PlaneWave.gamN ∧
    M4Premises SG23Spec.Spw 2 PlaneWave.gamT ∧ M4Premises SG23Spec.Spw 2 PlaneWave.gamN ∧
    ConsumerPremises SG23Spec.Spw 2 PlaneWave.gamN univ (3 * Real.pi / 4) (-2)

/-- P0-11: the conclusions of M1 (`gamT`), M2 (`gamN`), M4 (`gamT`, `gamN`). -/
def P0RootsFire : Prop :=
  M1Conclusion SG23Spec.Spw PlaneWave.gamT ∧ M2Conclusion SG23Spec.Spw PlaneWave.gamN ∧
    M4Conclusion SG23Spec.Spw PlaneWave.gamT ∧ M4Conclusion SG23Spec.Spw PlaneWave.gamN

/-- P0-12: negative controls. -/
def P0NegControls : Prop :=
  theta (SG23Spec.Spw.jacobiMatA PlaneWave.gamN ePW jPS (Real.pi / 4))
      (SG23Spec.Spw.jacobiMatA' PlaneWave.gamN ePW jPS (Real.pi / 4)) = 2 ∧
    (SG23Spec.Spw.IsSpacetimeGeodesic PlaneWave.gamK univ ∧
      (∀ t, SG23Spec.Spw.gA PlaneWave.gamK (vel PlaneWave.gamK) (vel PlaneWave.gamK) t = 0) ∧
      (∃ t₀, vel (E := E4) PlaneWave.gamK t₀ ≠ 0) ∧
      PlateauAverageNonneg (SG23Spec.Spw.ricA PlaneWave.gamK) ∧
      ¬ ∃ t, IsGenericAtC2 SG23Spec.Spw (PlaneWave.gamK t) (vel PlaneWave.gamK t)) ∧
    ∀ (S : LorentzSpacetimeC2 E4 E4) (d d' : ℕ) (γ : ℝ → E4),
      ¬ (M1Premises S d γ ∧ M2Premises S d' γ)

end SG32P0Spec

end SingularityLab.Geometry
