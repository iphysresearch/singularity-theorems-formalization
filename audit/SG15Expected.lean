import SingularityLab.Geometry.EnergyControls

/-!
# SG-15: the fixed expected types

Each `example` states the **complete** expected type of an SG-15 target and closes it by bare
application of the production theorem (exact-type check, not a name check): a weakened or added
hypothesis, a changed conclusion or a missing parameter fails to compile.

Checkpoint discipline: these statements were elaborated as `example … : Prop := …` **before** any
proof was written (`scratch/sg15_expected_types.lean`, SG-15 checkpoint C1, commit `0d36317`);
this file is the mechanical conversion `example … : T := NAME <explicit binders>` of that list
(`scratch/sg15/gen/gen_expected.py`; three `∀`-stated controls close by their eta-expansion).
Inputs: arbitrary `S : LorentzSpacetime E X`, independent `T : StressTensorField`, full
`EinsteinEquation`, pointwise `TypeIFrame` data only.
-/

set_option maxSynthPendingDepth 2

open SingularityLab.Geometry Set
open Minkowski (E4 ev eta kN)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

/-! ### T: metric trace and frame readings (arbitrary `E`) -/

-- ⟶ TypeI.IsFrame.formTrace_eq
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGs : IsSymmForm G) (hBs : IsSymmForm B) (hG : G.IsInvertible) :
    LorentzMetric.formTrace G B = -ρ + ∑ i, p i :=
  TypeI.IsFrame.formTrace_eq h hGs hBs hG
-- ⟶ TypeI.decomp
example (b : Module.Basis (Fin 4) ℝ E) (v : E) :
    v = TypeI.frameVec b (b.repr v 0) (fun i => b.repr v i.succ) :=
  TypeI.decomp b v
-- ⟶ TypeI.IsFrame.metric_quad
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGs : IsSymmForm G) (α : ℝ) (β : Fin 3 → ℝ) :
    G (TypeI.frameVec b α β) (TypeI.frameVec b α β) = -α ^ 2 + ∑ i, β i ^ 2 :=
  TypeI.IsFrame.metric_quad h hGs α β
-- ⟶ TypeI.IsFrame.stress_quad
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hBs : IsSymmForm B) (α : ℝ) (β : Fin 3 → ℝ) :
    B (TypeI.frameVec b α β) (TypeI.frameVec b α β) = ρ * α ^ 2 + ∑ i, p i * β i ^ 2 :=
  TypeI.IsFrame.stress_quad h hBs α β
-- ⟶ TypeI.IsFrame.sec_quad
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGs : IsSymmForm G) (hBs : IsSymmForm B) (hG : G.IsInvertible) (α : ℝ) (β : Fin 3 → ℝ) :
    B (TypeI.frameVec b α β) (TypeI.frameVec b α β) -
        LorentzMetric.formTrace G B / 2 * G (TypeI.frameVec b α β) (TypeI.frameVec b α β) =
      (ρ + ∑ i, p i) / 2 * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, (ρ + p i) * β i ^ 2 :=
  TypeI.IsFrame.sec_quad h hGs hBs hG α β
-- ⟶ TypeI.IsFrame.ricci_quad
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGs : IsSymmForm G) (hBs : IsSymmForm B) (hG : G.IsInvertible) {κ Λ : ℝ} {Q : E → ℝ} (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v) (α : ℝ) (β : Fin 3 → ℝ) :
    Q (TypeI.frameVec b α β) =
      TypeI.dCoef κ Λ ρ p * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, κ * (ρ + p i) * β i ^ 2 :=
  TypeI.IsFrame.ricci_quad h hGs hBs hG hQ α β

/-! ### P: pointwise necessary and sufficient criteria (algebraic) -/

-- ⟶ TypeI.IsFrame.null_witness
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) (i : Fin 3) :
    b 0 + b i.succ ≠ 0 ∧ G (b 0 + b i.succ) (b 0 + b i.succ) = 0 ∧ G τ (b 0 + b i.succ) < 0 :=
  TypeI.IsFrame.null_witness h hGl hτ hτ0 i
-- ⟶ TypeI.IsFrame.boost_witness
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) (i : Fin 3) {l : ℝ} (hl : 1 < l) :
    G (l • b 0 + b i.succ) (l • b 0 + b i.succ) = 1 - l ^ 2 ∧ G τ (l • b 0 + b i.succ) < 0 :=
  TypeI.IsFrame.boost_witness h hGl hτ hτ0 i hl
-- ⟶ TypeI.IsFrame.nullPos_stress_iff
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) :
    TypeI.NullPos G τ (fun k => B k k) ↔ TypeI.NullCriterion ρ p :=
  TypeI.IsFrame.nullPos_stress_iff h hGl hBs hτ hτ0
-- ⟶ TypeI.IsFrame.timelikePos_sec_iff
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) :
    TypeI.TimelikePos G τ (fun v => B v v - LorentzMetric.formTrace G B / 2 * G v v) ↔
      TypeI.SECCriterion ρ p :=
  TypeI.IsFrame.timelikePos_sec_iff h hGl hBs hτ hτ0
-- ⟶ TypeI.IsFrame.causalPos_ricci_iff
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) {κ Λ : ℝ} (hκ : 0 < κ) {Q : E → ℝ} (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v) :
    TypeI.CausalPos G τ Q ↔ TypeI.PressureCriterion κ Λ ρ p :=
  TypeI.IsFrame.causalPos_ricci_iff h hGl hBs hτ hτ0 hκ hQ
-- ⟶ TypeI.IsFrame.nullPos_ricci_iff
example {G B : E →L[ℝ] E →L[ℝ] ℝ} {b : Module.Basis (Fin 4) ℝ E} {ρ : ℝ} {p : Fin 3 → ℝ} (h : TypeI.IsFrame G B b ρ p) (hGl : IsLorentzian G) (hBs : IsSymmForm B) {τ : E} (hτ : G τ τ < 0) (hτ0 : G τ (b 0) < 0) {κ Λ : ℝ} (hκ : 0 < κ) {Q : E → ℝ} (hQ : ∀ v, Q v = κ * (B v v - LorentzMetric.formTrace G B / 2 * G v v) + Λ * G v v) :
    TypeI.NullPos G τ Q ↔ TypeI.NullCriterion ρ p :=
  TypeI.IsFrame.nullPos_ricci_iff h hGl hBs hτ hτ0 hκ hQ

/-! ### C: chart point and point level on an arbitrary space-time -/

-- ⟶ LorentzSpacetime.TypeIFrame.traceT_eq
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E} (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U) :
    S.traceT T e he y = -F.ρ + ∑ i, F.p i :=
  LorentzSpacetime.TypeIFrame.traceT_eq F hy
-- ⟶ LorentzSpacetime.TypeIFrame.metric_quad
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E} (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U) (α : ℝ) (β : Fin 3 → ℝ) :
    (S.metric e he).g y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) = -α ^ 2 + ∑ i, β i ^ 2 :=
  LorentzSpacetime.TypeIFrame.metric_quad F hy α β
-- ⟶ LorentzSpacetime.TypeIFrame.stress_quad
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E} (F : S.TypeIFrame T e he y) (α : ℝ) (β : Fin 3 → ℝ) :
    T.T e he y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) = F.ρ * α ^ 2 + ∑ i, F.p i * β i ^ 2 :=
  LorentzSpacetime.TypeIFrame.stress_quad F α β
-- ⟶ LorentzSpacetime.TypeIFrame.ricci_quad
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E} (F : S.TypeIFrame T e he y) (hy : y ∈ (S.metric e he).U) {κ Λ : ℝ} (hefe : S.EinsteinEquationAt T κ Λ e he y) (α : ℝ) (β : Fin 3 → ℝ) :
    (S.metric e he).ricci y (TypeI.frameVec F.b α β) (TypeI.frameVec F.b α β) =
      TypeI.dCoef κ Λ F.ρ F.p * (α ^ 2 - ∑ i, β i ^ 2) + ∑ i, κ * (F.ρ + F.p i) * β i ^ 2 :=
  LorentzSpacetime.TypeIFrame.ricci_quad F hy hefe α β
-- ⟶ LorentzSpacetime.matterNECAt_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {x : X} (F : S.TypeIFrameAt T x) :
    S.MatterNECAt T x ↔ TypeI.NullCriterion F.ρ F.p :=
  LorentzSpacetime.matterNECAt_iff_typeI F
-- ⟶ LorentzSpacetime.matterSECAt_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {x : X} (F : S.TypeIFrameAt T x) :
    S.MatterSECAt T x ↔ TypeI.SECCriterion F.ρ F.p :=
  LorentzSpacetime.matterSECAt_iff_typeI F
-- ⟶ LorentzSpacetime.ricciConvergenceAt_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) {x : X} (F : S.TypeIFrameAt T x) :
    S.RicciConvergenceAt x ↔ TypeI.PressureCriterion κ Λ F.ρ F.p :=
  LorentzSpacetime.ricciConvergenceAt_iff_typeI hκ hefe F
-- ⟶ LorentzSpacetime.nullRicciConvergenceAt_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) {x : X} (F : S.TypeIFrameAt T x) :
    S.NullRicciConvergenceAt x ↔ TypeI.NullCriterion F.ρ F.p :=
  LorentzSpacetime.nullRicciConvergenceAt_iff_typeI hκ hefe F

/-! ### G: general space-time bridges (arbitrary `T`, no type-I input unless stated) -/

-- ⟶ LorentzSpacetime.ricciConvergence_iff_forall_at
example (S : LorentzSpacetime E X) :
    S.RicciConvergence ↔ ∀ x : X, S.RicciConvergenceAt x :=
  LorentzSpacetime.ricciConvergence_iff_forall_at S
-- ⟶ LorentzSpacetime.nullRicciConvergence_iff_forall_at
example (S : LorentzSpacetime E X) :
    S.NullRicciConvergence ↔ ∀ x : X, S.NullRicciConvergenceAt x :=
  LorentzSpacetime.nullRicciConvergence_iff_forall_at S
-- ⟶ LorentzSpacetime.matterSECUnitAt_iff
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X)) (x : X) :
    S.MatterSECUnitAt T x ↔ S.MatterSECAt T x :=
  LorentzSpacetime.matterSECUnitAt_iff S T x
-- ⟶ LorentzSpacetime.matterSECUnit_iff_matterSEC
example (S : LorentzSpacetime E X) (T : StressTensorField (E := E) (X := X)) :
    S.MatterSECUnit T ↔ S.MatterSEC T :=
  LorentzSpacetime.matterSECUnit_iff_matterSEC S T
-- ⟶ LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (x : X) :
    S.MatterNECAt T x ↔ S.NullRicciConvergenceAt x :=
  LorentzSpacetime.matterNECAt_iff_nullRicciConvergenceAt hκ hefe x
-- ⟶ LorentzSpacetime.matterNEC_iff_nullRicciConvergence
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) :
    S.MatterNEC T ↔ S.NullRicciConvergence :=
  LorentzSpacetime.matterNEC_iff_nullRicciConvergence hκ hefe
-- ⟶ LorentzSpacetime.lambdaThreshold_iff_ricciConvergence
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) :
    S.LambdaThreshold T κ Λ ↔ S.RicciConvergence :=
  LorentzSpacetime.lambdaThreshold_iff_ricciConvergence hefe
-- ⟶ LorentzSpacetime.matterSEC_iff_ricciConvergence
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ 0) :
    S.MatterSEC T ↔ S.RicciConvergence :=
  LorentzSpacetime.matterSEC_iff_ricciConvergence hκ hefe
-- ⟶ LorentzSpacetime.ricciConvergence_of_matterSEC
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0) (hefe : S.EinsteinEquation T κ Λ) (hsec : S.MatterSEC T) :
    S.RicciConvergence :=
  LorentzSpacetime.ricciConvergence_of_matterSEC hκ hΛ hefe hsec
-- ⟶ LorentzSpacetime.ricciConvergence_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.RicciConvergence ↔ ∀ x : X, TypeI.PressureCriterion κ Λ (F x).ρ (F x).p :=
  LorentzSpacetime.ricciConvergence_iff_typeI hκ hefe F
-- ⟶ LorentzSpacetime.nullRicciConvergence_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ) (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.NullRicciConvergence ↔ ∀ x : X, TypeI.NullCriterion (F x).ρ (F x).p :=
  LorentzSpacetime.nullRicciConvergence_iff_typeI hκ hefe F
-- ⟶ LorentzSpacetime.matterNEC_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.MatterNEC T ↔ ∀ x : X, TypeI.NullCriterion (F x).ρ (F x).p :=
  LorentzSpacetime.matterNEC_iff_typeI F
-- ⟶ LorentzSpacetime.matterSEC_iff_typeI
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.MatterSEC T ↔ ∀ x : X, TypeI.SECCriterion (F x).ρ (F x).p :=
  LorentzSpacetime.matterSEC_iff_typeI F
-- ⟶ LorentzSpacetime.hawking_penrose_matterSEC
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} (hchr : S.IsChronological) (hgen : S.CausalGeneric) (htrap : S.HPTrappingCondition) (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0) (hefe : S.EinsteinEquation T κ Λ) (hsec : S.MatterSEC T) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T₀ : ℝ,
        (IsLUB D T₀ ∧ ∀ t ∈ D, t < T₀) ∨ (IsGLB D T₀ ∧ ∀ t ∈ D, T₀ < t) :=
  LorentzSpacetime.hawking_penrose_matterSEC hchr hgen htrap hκ hΛ hefe hsec

/-! ### H: HP 1970 sign-convention dictionary (same tangent space, algebraic) -/

-- ⟶ HPConvention.trace_eq
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    LorentzMetric.formTrace (-G) B = -LorentzMetric.formTrace G B :=
  HPConvention.trace_eq hG B
-- ⟶ HPConvention.scalar_eq
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R : E →L[ℝ] E →L[ℝ] ℝ) :
    LorentzMetric.formTrace (-G) (-R) = LorentzMetric.formTrace G R :=
  HPConvention.scalar_eq hG R
-- ⟶ HPConvention.einstein_eq
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R : E →L[ℝ] E →L[ℝ] ℝ) :
    -R - (LorentzMetric.formTrace (-G) (-R) / 2) • (-G) = -(R - (LorentzMetric.formTrace G R / 2) • G) :=
  HPConvention.einstein_eq hG R
-- ⟶ HPConvention.efe_iff
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R B : E →L[ℝ] E →L[ℝ] ℝ) (κ lam : ℝ) :
    (-R - (LorentzMetric.formTrace (-G) (-R) / 2) • (-G) + lam • (-G) = -(κ • B)) ↔
      (R - (LorentzMetric.formTrace G R / 2) • G + lam • G = κ • B) :=
  HPConvention.efe_iff hG R B κ lam
-- ⟶ HPConvention.unit_iff
example (G : E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    (-G) u u = 1 ↔ G u u = -1 :=
  HPConvention.unit_iff G u
-- ⟶ HPConvention.timelike_iff
example (G : E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    0 < (-G) u u ↔ G u u < 0 :=
  HPConvention.timelike_iff G u
-- ⟶ HPConvention.convergence_iff
example (R : E →L[ℝ] E →L[ℝ] ℝ) (u : E) :
    (-R) u u ≤ 0 ↔ 0 ≤ R u u :=
  HPConvention.convergence_iff R u
-- ⟶ HPConvention.sec_iff
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) {u : E} (hu : (-G) u u = 1) :
    (LorentzMetric.formTrace (-G) B / 2 * (-G) u u ≤ B u u) ↔ 0 ≤ B u u + LorentzMetric.formTrace G B / 2 :=
  HPConvention.sec_iff hG B hu
-- ⟶ HPConvention.effective_efe_iff
example {κ : ℝ} (hκ : κ ≠ 0) (Λ : ℝ) (R G B : E →L[ℝ] E →L[ℝ] ℝ) (s : ℝ) :
    (R - (s / 2) • G + Λ • G = κ • B) ↔ (R - (s / 2) • G = κ • (B - (Λ / κ) • G)) :=
  HPConvention.effective_efe_iff hκ Λ R G B s
-- ⟶ HPConvention.effective_sec_iff
example {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) {u : E} (hu : G u u = -1) :
    (0 ≤ (B - (Λ / κ) • G) u u + LorentzMetric.formTrace G (B - (Λ / κ) • G) / 2) ↔
      Λ ≤ κ * (B u u + LorentzMetric.formTrace G B / 2) :=
  HPConvention.effective_sec_iff hG B hκ Λ hu
-- ⟶ LorentzSpacetime.einsteinEquationAt_iff_hp
example {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)} {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E} (hy : y ∈ (S.metric e he).U) :
    S.EinsteinEquationAt T κ Λ e he y ↔
      -(S.metric e he).ricciForm y -
          (LorentzMetric.formTrace (-(S.metric e he).g y) (-(S.metric e he).ricciForm y) / 2) •
            (-(S.metric e he).g y) + Λ • (-(S.metric e he).g y) = -(κ • T.T e he y) :=
  LorentzSpacetime.einsteinEquationAt_iff_hp hy

/-! ### A: Minkowski, independent `T = η`, `κ = Λ = 1` -/

-- ⟶ minkowski_typeI_control
example :
    minkowskiSpacetime.EinsteinEquation minkowskiT 1 1 ∧ ∀ x : E4,
      (minkowskiFrame x).ρ = -1 ∧ (minkowskiFrame x).p = (fun _ => 1) ∧
        minkowskiSpacetime.traceAt minkowskiT x = -(minkowskiFrame x).ρ + ∑ i, (minkowskiFrame x).p i ∧
        minkowskiSpacetime.traceAt minkowskiT x = 4 ∧
        TypeI.dCoef 1 1 (minkowskiFrame x).ρ (minkowskiFrame x).p = 0 ∧
        TypeI.PressureCriterion 1 1 (minkowskiFrame x).ρ (minkowskiFrame x).p :=
  minkowski_typeI_control
-- ⟶ minkowski_old_via_typeI
example :
    minkowskiSpacetime.RicciConvergence :=
  minkowski_old_via_typeI
-- ⟶ minkowski_lambda_pos_old
example :
    minkowskiSpacetime.EinsteinEquation minkowskiT 1 1 ∧ (0 : ℝ) < 1 ∧
      minkowskiSpacetime.MatterSEC minkowskiT ∧ minkowskiSpacetime.RicciConvergence :=
  minkowski_lambda_pos_old

/-! ### B: actual `a = exp` cosmic-time FLRW, independent `T = 0`, `κ = 1`, `Λ = 3` -/

-- ⟶ CosmicFlrw.exp_ricci_eq
example :
    ∀ z V W : E4, (CosmicFlrw.metric Real.exp Real.contDiff_exp Real.exp_pos).ricci z V W =
      3 * CosmicFlrw.g Real.exp z V W :=
  fun z V W => CosmicFlrw.exp_ricci_eq z V W
-- ⟶ CosmicFlrw.exp_scalar
example :
    ∀ z : E4, (CosmicFlrw.metric Real.exp Real.contDiff_exp Real.exp_pos).scalarCurvature z = 12 :=
  fun z => CosmicFlrw.exp_scalar z
-- ⟶ CosmicFlrw.exp_EFE
example :
    (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).EinsteinEquation
      StressTensorField.zero 1 3 :=
  CosmicFlrw.exp_EFE
-- ⟶ CosmicFlrw.exp_zero_energy
example :
    (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).MatterSEC StressTensorField.zero ∧
      (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).MatterNEC StressTensorField.zero :=
  CosmicFlrw.exp_zero_energy
-- ⟶ CosmicFlrw.exp_line_ricci
example :
    ∀ s : ℝ, (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).IsMaximalSpacetimeGeodesic
        (CosmicFlrw.line 0) univ ∧
      (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).TCone (CosmicFlrw.line 0 s)
        (vel (CosmicFlrw.line 0) s) ∧
      (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).gA (CosmicFlrw.line 0)
        (vel (CosmicFlrw.line 0)) (vel (CosmicFlrw.line 0)) s = -1 ∧
      (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).ricA (CosmicFlrw.line 0) s = -3 :=
  fun s => CosmicFlrw.exp_line_ricci s
-- ⟶ CosmicFlrw.exp_not_ricciConvergence
example :
    ¬ (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).RicciConvergence :=
  CosmicFlrw.exp_not_ricciConvergence
-- ⟶ CosmicFlrw.exp_not_lambdaThreshold
example :
    ¬ (CosmicFlrw.spacetime Real.exp Real.contDiff_exp Real.exp_pos).LambdaThreshold
      StressTensorField.zero 1 3 :=
  CosmicFlrw.exp_not_lambdaThreshold
-- ⟶ CosmicFlrw.matterSEC_not_implies_old
example :
    ¬ ∀ (S : LorentzSpacetime E4 E4) (T : StressTensorField (E := E4) (X := E4)) (κ Λ : ℝ),
      0 < κ → S.EinsteinEquation T κ Λ → S.MatterSEC T → S.RicciConvergence :=
  CosmicFlrw.matterSEC_not_implies_old

/-! ### C: pointwise pressure counter-forms on the vector space of `η` (no EFE claimed) -/

-- ⟶ TypeI.diagE4_isFrame
example (c : Fin 4 → ℝ) :
    TypeI.IsFrame eta (TypeI.diagE4 c) (Pi.basisFun ℝ (Fin 4)) (c 0) (fun i => c i.succ) :=
  TypeI.diagE4_isFrame c
-- ⟶ TypeI.stressA_control
example :
    TypeI.IsFrame eta TypeI.stressA (Pi.basisFun ℝ (Fin 4)) 1 (fun _ => -1) ∧
      LorentzMetric.formTrace eta TypeI.stressA = -4 ∧ TypeI.NullCriterion 1 (fun _ => -1) ∧
      (1 : ℝ) + ∑ _i : Fin 3, (-1 : ℝ) = -2 ∧ ¬ TypeI.SECCriterion 1 (fun _ => -1) ∧
      eta (ev 0) (ev 0) = -1 ∧
      TypeI.stressA (ev 0) (ev 0) -
          LorentzMetric.formTrace eta TypeI.stressA / 2 * eta (ev 0) (ev 0) = -1 ∧
      ¬ TypeI.TimelikePos eta (ev 0)
          (fun v => TypeI.stressA v v - LorentzMetric.formTrace eta TypeI.stressA / 2 * eta v v) ∧
      ¬ minkowskiSpacetime.MatterSEC TypeI.stressAT ∧ minkowskiSpacetime.MatterNEC TypeI.stressAT :=
  TypeI.stressA_control
-- ⟶ TypeI.stressB_control
example :
    TypeI.IsFrame eta TypeI.stressB (Pi.basisFun ℝ (Fin 4)) 0 ![-1, 1, 1] ∧
      LorentzMetric.formTrace eta TypeI.stressB = 1 ∧ (0 : ℝ) + ∑ i, ![(-1 : ℝ), 1, 1] i = 1 ∧
      (0 : ℝ) + ![(-1 : ℝ), 1, 1] 0 < 0 ∧ ¬ TypeI.NullCriterion 0 ![-1, 1, 1] ∧
      kN ≠ 0 ∧ eta kN kN = 0 ∧ eta (ev 0) kN < 0 ∧ TypeI.stressB kN kN = -1 ∧
      ¬ TypeI.NullPos eta (ev 0) (fun k => TypeI.stressB k k) ∧
      eta (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) = -1 ∧
      eta (ev 0) (Real.sqrt 2 • ev 0 + ev 1) < 0 ∧
      TypeI.stressB (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) +
          LorentzMetric.formTrace eta TypeI.stressB / 2 = -1 / 2 ∧
      ¬ TypeI.TimelikePos eta (ev 0)
          (fun v => TypeI.stressB v v - LorentzMetric.formTrace eta TypeI.stressB / 2 * eta v v) ∧
      ¬ minkowskiSpacetime.MatterNEC TypeI.stressBT ∧ ¬ minkowskiSpacetime.MatterSEC TypeI.stressBT :=
  TypeI.stressB_control

/-! ### D: `κ = 0` range control (old `negDtT`) -/

-- ⟶ kappa_zero_NEC_control
example :
    minkowskiSpacetime.EinsteinEquation negDtT 0 0 ∧ minkowskiSpacetime.NullRicciConvergence ∧
      ¬ minkowskiSpacetime.MatterNEC negDtT :=
  kappa_zero_NEC_control
