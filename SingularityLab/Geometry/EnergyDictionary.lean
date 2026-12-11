import SingularityLab.Geometry.PrincipalPressure
import SingularityLab.Geometry.ClassicalHP

/-!
# SG-15 D: the general matter/Λ dictionary on an arbitrary space-time, the HP 1970 sign
convention, and one closed application of the classical Hawking–Penrose theorem

**General space-time `S`, arbitrary independent `T`, full Einstein equation** (no type-I input):
* `matterSECUnitAt_iff`, `matterSECUnit_iff_matterSEC`: the unit form `T(u,u) + tr_g T/2 ≥ 0` is
  equivalent to the all-timelike form `T(v,v) − (tr_g T/2) g(v,v) ≥ 0` (normalisation by
  `(−g(v,v))^{−1/2}`, which keeps the vector future timelike; both sides are quadratic).
* `matterNECAt_iff_nullRicciConvergenceAt`, `matterNEC_iff_nullRicciConvergence` (`κ > 0`, any `Λ`):
  matter NEC ↔ `NullRicciConvergence` (on null `k`: `Ric(k,k) = κ T(k,k)`).
* `lambdaThreshold_iff_ricciConvergence` (any `κ`, any `Λ`): the exact threshold
  `Λ ≤ κ (T(u,u) + tr_g T/2)` on every future unit timelike `u` ↔ `RicciConvergence` (Old).  The
  old `ricciConvergence_iff_timelike` supplies the null directions by continuity.
* `matterSEC_iff_ricciConvergence` (`κ > 0`, `Λ = 0`): SEC ↔ Old.
* `ricciConvergence_of_matterSEC` (`κ ≥ 0`, `Λ ≤ 0`): SEC ⇒ Old.  `Λ ≤ 0` is sufficient, not
  necessary (control A: Minkowski, `Λ = 1`, Old holds), and SEC alone does not give Old for
  `Λ > 0` (control B: actual `a = exp` FLRW, `T = 0`, `Λ = 3`).
* With a **pointwise** type-I frame at every point (`F : ∀ x, S.TypeIFrameAt T x`; no continuity):
  `ricciConvergence_iff_typeI` (Old ↔ `∀ x, D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`), `nullRicciConvergence_iff_typeI`,
  `matterNEC_iff_typeI`, `matterSEC_iff_typeI`.
* `hawking_penrose_matterSEC`: chronology + `CausalGeneric` + `HPTrappingCondition` + full EFE with
  `κ ≥ 0`, `Λ ≤ 0` + matter SEC ⟹ a maximal geodesic with future causal velocity whose maximal
  affine domain has a finite, unattained supremum or infimum (the old classical root
  `hawking_penrose_classical_witness`; the conclusion is for the arbitrary `S`).

**HP 1970 sign convention** (`HPConvention`, algebra on one tangent space; it does **not**
construct a reversed-signature `LorentzSpacetime`, whose signature is fixed in this library).  HP
use `g_HP = −g` (`+−−−`), state convergence as `R_HP(K,K) ≤ 0` and the field equation as
`R_HP − ½ R_HP g_HP + λ g_HP = −κ T`.  The translation `R_HP = −Ric` is the **curvature
convention** of HP (sign of the Riemann/Ricci contraction), not a consequence of `g ↦ −g` alone (a
constant rescaling of the metric does not change the Levi-Civita connection or the mixed Ricci
contraction); it is taken as the dictionary entry and recorded, together with `T_HP = T` (same
covariant form) and `λ = Λ`.  Proved here: `tr_{−G} B = −tr_G B` (`trace_eq`, real inverse
`(−G)⁻¹ = −G⁻¹`), `Scal_HP = Scal` (`scalar_eq`), `Ein_HP = −Ein` (`einstein_eq`), the HP field
equation ↔ `Ein + Λg = κT` (`efe_iff`, chart point: `einsteinEquationAt_iff_hp`), unit/timelike
sign flips (`unit_iff`, `timelike_iff`), `R_HP(u,u) ≤ 0 ↔ Ric(u,u) ≥ 0` (`convergence_iff`), HP
(3.6) `T(u,u) ≥ ½ tr_HP T · g_HP(u,u)` for `g_HP(u,u) = 1` ↔ `T(u,u) + tr_g T/2 ≥ 0` (`sec_iff`),
and the effective stress `T_eff = T − (Λ/κ) g` (`effective_efe_iff`, `effective_sec_iff`: unit SEC
of `T_eff` ↔ the Λ threshold).  HP (3.9), called "weak energy condition" there, is the formula
`R_HP(K,K) ≤ 0` on null `K`, i.e. the null convergence condition (NCC); with `κ > 0` and the
field equation it is the matter NEC (`matterNEC_iff_nullRicciConvergence`).  It is not the modern
WEC `T(t,t) ≥ 0`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap

/-! ### HP 1970 sign-convention dictionary (one tangent space) -/

namespace HPConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem neg_isInvertible {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) : (-G).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := -G.inverse) ?_ ?_
  · ext φ v; simp [hG.self_apply_inverse]
  · ext u; simp [hG.inverse_apply_self]

/-- The real inverse of `−G` is `−G⁻¹`. -/
theorem neg_inverse {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) :
    (-G).inverse = -G.inverse := by
  ext φ
  rw [(neg_isInvertible hG).inverse_apply_eq]
  simp [hG.self_apply_inverse]

/-- `tr_{−G} B = −tr_G B`. -/
theorem trace_eq {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    LorentzMetric.formTrace (-G) B = -LorentzMetric.formTrace G B := by
  simp [LorentzMetric.formTrace, neg_inverse hG]

/-- `Scal_HP = tr_{−g}(−Ric) = tr_g Ric = Scal`. -/
theorem scalar_eq {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R : E →L[ℝ] E →L[ℝ] ℝ) :
    LorentzMetric.formTrace (-G) (-R) = LorentzMetric.formTrace G R := by
  rw [trace_eq hG]
  simp [LorentzMetric.formTrace]

/-- `Ein_HP = −Ein`. -/
theorem einstein_eq {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R : E →L[ℝ] E →L[ℝ] ℝ) :
    -R - (LorentzMetric.formTrace (-G) (-R) / 2) • (-G) =
      -(R - (LorentzMetric.formTrace G R / 2) • G) := by
  rw [scalar_eq hG, smul_neg]
  abel

/-- **HP field equation ↔ library field equation**: `R_HP − ½Scal_HP g_HP + λ g_HP = −κT` ↔
`Ric − ½Scal g + λ g = κT`. -/
theorem efe_iff {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (R B : E →L[ℝ] E →L[ℝ] ℝ)
    (κ lam : ℝ) :
    (-R - (LorentzMetric.formTrace (-G) (-R) / 2) • (-G) + lam • (-G) = -(κ • B)) ↔
      (R - (LorentzMetric.formTrace G R / 2) • G + lam • G = κ • B) := by
  rw [einstein_eq hG, smul_neg, ← neg_add, neg_inj]

theorem unit_iff (G : E →L[ℝ] E →L[ℝ] ℝ) (u : E) : (-G) u u = 1 ↔ G u u = -1 := by
  simp only [neg_apply]
  exact neg_eq_iff_eq_neg

theorem timelike_iff (G : E →L[ℝ] E →L[ℝ] ℝ) (u : E) : 0 < (-G) u u ↔ G u u < 0 := by
  simp only [neg_apply]
  exact neg_pos

theorem convergence_iff (R : E →L[ℝ] E →L[ℝ] ℝ) (u : E) : (-R) u u ≤ 0 ↔ 0 ≤ R u u := by
  simp only [neg_apply]
  exact neg_nonpos

/-- **HP (3.6)** `T(u,u) ≥ ½ tr_HP T · g_HP(u,u)` (`g_HP(u,u) = 1`) ↔ `T(u,u) + tr_g T/2 ≥ 0`. -/
theorem sec_iff {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) {u : E}
    (hu : (-G) u u = 1) :
    (LorentzMetric.formTrace (-G) B / 2 * (-G) u u ≤ B u u) ↔
      0 ≤ B u u + LorentzMetric.formTrace G B / 2 := by
  rw [hu, trace_eq hG]
  constructor <;> intro h <;> linarith

/-- The Λ term as an effective stress: `Ric − ½Scal g + Λg = κB` ↔ `Ric − ½Scal g = κ(B − (Λ/κ)g)`. -/
theorem effective_efe_iff {κ : ℝ} (hκ : κ ≠ 0) (Λ : ℝ) (R G B : E →L[ℝ] E →L[ℝ] ℝ) (s : ℝ) :
    (R - (s / 2) • G + Λ • G = κ • B) ↔ (R - (s / 2) • G = κ • (B - (Λ / κ) • G)) := by
  have hk : κ * (Λ / κ) = Λ := by field_simp
  rw [smul_sub, smul_smul, hk, eq_sub_iff_add_eq]

/-- **Unit SEC of the effective stress `T − (Λ/κ) g` ↔ the Λ threshold** (dimension four). -/
theorem effective_sec_iff [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 4)]
    {G : E →L[ℝ] E →L[ℝ] ℝ} (hG : G.IsInvertible) (B : E →L[ℝ] E →L[ℝ] ℝ) {κ : ℝ} (hκ : 0 < κ)
    (Λ : ℝ) {u : E} (hu : G u u = -1) :
    (0 ≤ (B - (Λ / κ) • G) u u + LorentzMetric.formTrace G (B - (Λ / κ) • G) / 2) ↔
      Λ ≤ κ * (B u u + LorentzMetric.formTrace G B / 2) := by
  have h4 : LorentzMetric.formTrace G G = 4 := by
    have h : (G.inverse ∘L G : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := hG.inverse_comp_self
    rw [LorentzMetric.formTrace, h]
    simp [(Fact.out : Module.finrank ℝ E = 4)]
  have hlin : LorentzMetric.formTrace G (B - (Λ / κ) • G) =
      LorentzMetric.formTrace G B - Λ / κ * LorentzMetric.formTrace G G := by
    simp [LorentzMetric.formTrace]
  have e : (B - (Λ / κ) • G) u u + (LorentzMetric.formTrace G B - Λ / κ * 4) / 2 =
      (B u u + LorentzMetric.formTrace G B / 2) - Λ / κ := by
    simp only [sub_apply, smul_apply, smul_eq_mul, hu]; ring
  rw [hlin, h4, e, sub_nonneg, div_le_iff₀ hκ, mul_comm κ]

end HPConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

/-- **The full Einstein equation at a chart point in HP's convention** (`g_HP = −g`,
`R_HP = −Ric`, `T_HP = T`, `λ = Λ`). -/
theorem einsteinEquationAt_iff_hp {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)}
    {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E}
    (hy : y ∈ (S.metric e he).U) :
    S.EinsteinEquationAt T κ Λ e he y ↔
      -(S.metric e he).ricciForm y -
          (LorentzMetric.formTrace (-(S.metric e he).g y) (-(S.metric e he).ricciForm y) / 2) •
            (-(S.metric e he).g y) + Λ • (-(S.metric e he).g y) = -(κ • T.T e he y) := by
  rw [HPConvention.efe_iff ((S.metric e he).isInvertible hy)]
  constructor
  · intro h
    exact S.einsteinForm_eq_of_at T Fact.out hy h
  · intro h v w
    have := congrArg (fun F : E →L[ℝ] E →L[ℝ] ℝ => F v w) h
    show (S.metric e he).ricci y v w -
        (LorentzMetric.formTrace ((S.metric e he).g y) ((S.metric e he).ricciForm y) / 2) *
          (S.metric e he).g y v w + Λ * (S.metric e he).g y v w = κ * T.T e he y v w
    simpa only [sub_apply, add_apply, smul_apply, smul_eq_mul, LorentzMetric.ricciForm_apply]
      using this

/-! ### General space-time bridges -/

theorem ricciConvergence_iff_forall_at (S : LorentzSpacetime E X) :
    S.RicciConvergence ↔ ∀ x : X, S.RicciConvergenceAt x := Iff.rfl

theorem nullRicciConvergence_iff_forall_at (S : LorentzSpacetime E X) :
    S.NullRicciConvergence ↔ ∀ x : X, S.NullRicciConvergenceAt x := Iff.rfl

variable {S : LorentzSpacetime E X} {T : StressTensorField (E := E) (X := X)}

/-- Trace reversal read in the preferred chart at `x`. -/
theorem ricci_pref {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) (x : X) (v : E) :
    (S.met x).ricci (chartAt E x x) v v =
      κ * (T.pref x v v - S.traceAt T x / 2 * (S.met x).g (chartAt E x x) v v) +
        Λ * (S.met x).g (chartAt E x x) v v :=
  S.ricci_eq_traceReversed T Fact.out (S.met_mem_U x) (hefe _ _ _ (S.met_mem_U x)) v v

/-- Normalisation of a future timelike vector to unit length. -/
theorem exists_unit_smul {x : X} {v : E} (hv : S.TCone x v) :
    ∃ c : ℝ, 0 < c ∧ c ^ 2 * (-(S.met x).g (chartAt E x x) v v) = 1 ∧ S.TCone x (c • v) ∧
      (S.met x).g (chartAt E x x) (c • v) (c • v) = -1 := by
  set g := (S.met x).g (chartAt E x x)
  have hneg : 0 < -(g v v) := by linarith [hv.1]
  have hs : 0 < Real.sqrt (-(g v v)) := Real.sqrt_pos.2 hneg
  refine ⟨(Real.sqrt (-(g v v)))⁻¹, inv_pos.2 hs, ?_, TCone.smul S (inv_pos.2 hs) hv, ?_⟩
  · rw [inv_pow, Real.sq_sqrt hneg.le, inv_mul_cancel₀ hneg.ne']
  · have h2 : ((Real.sqrt (-(g v v)))⁻¹) ^ 2 * (-(g v v)) = 1 := by
      rw [inv_pow, Real.sq_sqrt hneg.le, inv_mul_cancel₀ hneg.ne']
    simp only [map_smul, smul_apply, smul_eq_mul]
    linear_combination (-1 : ℝ) * h2

theorem pref_smul (x : X) (c : ℝ) (v : E) : T.pref x (c • v) (c • v) = c ^ 2 * T.pref x v v := by
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

variable (S T) in
/-- **Unit SEC ↔ SEC at a point** (all future timelike vectors). -/
theorem matterSECUnitAt_iff (x : X) : S.MatterSECUnitAt T x ↔ S.MatterSECAt T x := by
  constructor
  · intro h v hv
    obtain ⟨c, -, hcs, hu, hgu⟩ := exists_unit_smul hv
    have h1 := h (c • v) hu hgu
    rw [pref_smul] at h1
    have key : T.pref x v v - S.traceAt T x / 2 * (S.met x).g (chartAt E x x) v v =
        (-(S.met x).g (chartAt E x x) v v) * (c ^ 2 * T.pref x v v + S.traceAt T x / 2) := by
      linear_combination (-(T.pref x v v)) * hcs
    rw [key]
    exact mul_nonneg (by linarith [hv.1]) h1
  · intro h u hu hgu
    have h1 := h u hu
    rw [hgu] at h1
    linarith

variable (S T) in
/-- **Unit SEC ↔ SEC**. -/
theorem matterSECUnit_iff_matterSEC : S.MatterSECUnit T ↔ S.MatterSEC T :=
  forall_congr' fun x => matterSECUnitAt_iff S T x

/-- **Matter NEC ↔ null Ricci convergence at a point** (`κ > 0`, full EFE, any `Λ`). -/
theorem matterNECAt_iff_nullRicciConvergenceAt {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) (x : X) :
    S.MatterNECAt T x ↔ S.NullRicciConvergenceAt x := by
  constructor
  · intro h k hk hkk
    rw [ricci_pref hefe, hkk]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_nonneg hκ.le (h k hk hkk)
  · intro h k hk hkk
    have h1 := h k hk hkk
    rw [ricci_pref hefe, hkk] at h1
    simp only [mul_zero, sub_zero, add_zero] at h1
    exact (mul_nonneg_iff_of_pos_left hκ).1 h1

/-- **Matter NEC ↔ `NullRicciConvergence`** (`κ > 0`, full EFE, any `Λ`, any `T`). -/
theorem matterNEC_iff_nullRicciConvergence {κ Λ : ℝ} (hκ : 0 < κ)
    (hefe : S.EinsteinEquation T κ Λ) : S.MatterNEC T ↔ S.NullRicciConvergence :=
  (forall_congr' fun x => matterNECAt_iff_nullRicciConvergenceAt hκ hefe x).trans
    (nullRicciConvergence_iff_forall_at S).symm

/-- **The exact Λ threshold ↔ Ricci convergence (Old)** (full EFE, any `κ`, any `Λ`, any `T`). -/
theorem lambdaThreshold_iff_ricciConvergence {κ Λ : ℝ} (hefe : S.EinsteinEquation T κ Λ) :
    S.LambdaThreshold T κ Λ ↔ S.RicciConvergence := by
  rw [ricciConvergence_iff_timelike]
  constructor
  · intro h x v hv
    obtain ⟨c, -, hcs, hu, hgu⟩ := exists_unit_smul hv
    have h1 := h x (c • v) hu hgu
    rw [pref_smul] at h1
    rw [ricci_pref hefe]
    have key : κ * (T.pref x v v - S.traceAt T x / 2 * (S.met x).g (chartAt E x x) v v) +
          Λ * (S.met x).g (chartAt E x x) v v =
        (-(S.met x).g (chartAt E x x) v v) *
          (κ * (c ^ 2 * T.pref x v v + S.traceAt T x / 2) - Λ) := by
      linear_combination (-(κ * T.pref x v v)) * hcs
    rw [key]
    exact mul_nonneg (by linarith [hv.1]) (by linarith)
  · intro h x u hu hgu
    have h1 := h x u hu
    rw [ricci_pref hefe, hgu] at h1
    linarith

/-- **SEC ↔ Old for `Λ = 0`** (`κ > 0`). -/
theorem matterSEC_iff_ricciConvergence {κ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ 0) :
    S.MatterSEC T ↔ S.RicciConvergence := by
  rw [← matterSECUnit_iff_matterSEC, ← lambdaThreshold_iff_ricciConvergence hefe]
  constructor
  · intro h x u hu hgu; exact mul_nonneg hκ.le (h x u hu hgu)
  · intro h x u hu hgu; exact (mul_nonneg_iff_of_pos_left hκ).1 (h x u hu hgu)

/-- **SEC and `Λ ≤ 0` ⇒ Old** (`κ ≥ 0`).  A sufficient condition only. -/
theorem ricciConvergence_of_matterSEC {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0)
    (hefe : S.EinsteinEquation T κ Λ) (hsec : S.MatterSEC T) : S.RicciConvergence :=
  (lambdaThreshold_iff_ricciConvergence hefe).1 fun x u hu hgu =>
    le_trans hΛ (mul_nonneg hκ ((matterSECUnit_iff_matterSEC S T).2 hsec x u hu hgu))

/-! ### Global type-I criteria (pointwise frames) -/

/-- **Old ↔ `∀ x, D ≥ 0 ∧ ∀ i, ρ + pᵢ ≥ 0`** for a pointwise type-I frame field (`κ > 0`). -/
theorem ricciConvergence_iff_typeI {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.RicciConvergence ↔ ∀ x : X, TypeI.PressureCriterion κ Λ (F x).ρ (F x).p :=
  (ricciConvergence_iff_forall_at S).trans
    (forall_congr' fun x => ricciConvergenceAt_iff_typeI hκ hefe (F x))

/-- **NCC ↔ `∀ x i, ρ + pᵢ ≥ 0`** for a pointwise type-I frame field (`κ > 0`, any `Λ`). -/
theorem nullRicciConvergence_iff_typeI {κ Λ : ℝ} (hκ : 0 < κ) (hefe : S.EinsteinEquation T κ Λ)
    (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.NullRicciConvergence ↔ ∀ x : X, TypeI.NullCriterion (F x).ρ (F x).p :=
  (nullRicciConvergence_iff_forall_at S).trans
    (forall_congr' fun x => nullRicciConvergenceAt_iff_typeI hκ hefe (F x))

theorem matterNEC_iff_typeI (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.MatterNEC T ↔ ∀ x : X, TypeI.NullCriterion (F x).ρ (F x).p :=
  forall_congr' fun x => matterNECAt_iff_typeI (F x)

theorem matterSEC_iff_typeI (F : ∀ x : X, S.TypeIFrameAt T x) :
    S.MatterSEC T ↔ ∀ x : X, TypeI.SECCriterion (F x).ρ (F x).p :=
  forall_congr' fun x => matterSECAt_iff_typeI (F x)

/-! ### One closed application of the classical Hawking–Penrose theorem -/

/-- **Hawking–Penrose from the original physical hypotheses** (HP 1970 (3.5)/(3.6) with `λ ≤ 0`):
chronology, causal genericity, the trapping alternative, the full Einstein equation with `κ ≥ 0`,
`Λ ≤ 0` and the matter SEC give a maximal causal geodesic with a finite, unattained end of its
maximal affine domain. -/
theorem hawking_penrose_matterSEC {κ Λ : ℝ} (hchr : S.IsChronological) (hgen : S.CausalGeneric)
    (htrap : S.HPTrappingCondition) (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0)
    (hefe : S.EinsteinEquation T κ Λ) (hsec : S.MatterSEC T) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T₀ : ℝ,
        (IsLUB D T₀ ∧ ∀ t ∈ D, t < T₀) ∨ (IsGLB D T₀ ∧ ∀ t ∈ D, T₀ < t) :=
  hawking_penrose_classical_witness hchr (ricciConvergence_of_matterSEC hκ hΛ hefe hsec) hgen htrap

end LorentzSpacetime

end SingularityLab.Geometry
