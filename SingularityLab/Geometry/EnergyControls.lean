import SingularityLab.Geometry.EnergyDictionary
import SingularityLab.Geometry.EnergyControlData

/-!
# SG-15 E: controls of the energy—pressure—Λ dictionary

* **A (Λ cancellation, actual trace).**  Old independent `minkowskiT = η` on the actual Minkowski
  space-time, `κ = Λ = 1`, full Einstein equation (old `minkowski_EFE_gT`).  The standard basis is
  a type-I frame with `ρ = −1`, `pᵢ = 1`; the actual trace `tr_g T = −ρ + Σpᵢ = 4` (through
  `TypeIFrame.traceT_eq`; the old `minkowski_traceT` gives `4` independently), `D = 0`, the
  pressure criterion holds, and Old follows through the type-I iff (`minkowski_old_via_typeI`).
  With `Λ = 1 > 0`, SEC and Old both hold (`minkowski_lambda_pos_old`): `Λ ≤ 0` is not necessary.
  No Hawking–Penrose hypothesis is claimed for this space-time.
* **B (SEC without Λ does not give Old).**  The actual SG-14 cosmic-time FLRW space-time with
  `a = exp`, independent zero stress field, `κ = 1`, `Λ = 3`: actual `Ric = 3g`
  (`exp_ricci_eq`, from the constructed Ricci formula), `Scal = 12` (real trace `tr_g g = 4`), the
  full Einstein equation in **every** atlas chart (`exp_EFE`), SEC and NEC of `T = 0`, the actual
  complete unit comoving line with `Ric(G′,G′) = −3`, hence `¬ Old`, `¬ LambdaThreshold`, and the
  refutation of "SEC ⇒ Old for every `Λ`" (`matterSEC_not_implies_old`).  This is not claimed to be
  the maximal de Sitter space-time, and no global causal completeness is claimed.
* **C (pointwise pressure counter-forms; no Einstein equation claimed).**  On the vector space of
  the Minkowski form `η`: `stressA = diag(1,−1,−1,−1)` (`ρ + pᵢ = 0`, `ρ + Σp = −2`, actual trace
  `−4`; `b₀` breaks SEC; NEC holds) and `stressB = diag(0,−1,1,1)` (`ρ + Σp = 1 > 0`,
  `ρ + p₁ = −1 < 0`, actual trace `1`; the null `b₀ + b₁` breaks NEC, the unit timelike
  `√2 b₀ + b₁` breaks SEC).  Also as constant stress fields on the actual Minkowski space-time
  (`¬ MatterSEC stressAT`, `MatterNEC stressAT`, `¬ MatterNEC stressBT`, `¬ MatterSEC stressBT`).
* **D (`κ > 0` cannot be dropped).**  Old `negDtT`, `κ = Λ = 0`: full EFE, `Ric = 0` (so NCC
  holds), but the matter NEC fails at the actual null `kN`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Set
open Minkowski (E4 ev eta kN minkowski)

/-! ### The zero stress field on an arbitrary space-time -/

section Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

namespace LorentzSpacetime

theorem traceAt_zero (S : LorentzSpacetime E X) (x : X) :
    S.traceAt StressTensorField.zero x = 0 :=
  (S.met x).traceG_zero _

theorem matterSEC_zero (S : LorentzSpacetime E X) : S.MatterSEC StressTensorField.zero :=
  fun x v _ => by
    show 0 ≤ (0 : E →L[ℝ] E →L[ℝ] ℝ) v v -
      S.traceAt StressTensorField.zero x / 2 * (S.met x).g (chartAt E x x) v v
    rw [traceAt_zero]; simp

theorem matterNEC_zero (S : LorentzSpacetime E X) : S.MatterNEC StressTensorField.zero :=
  fun _ k _ _ => by show (0 : ℝ) ≤ (0 : E →L[ℝ] E →L[ℝ] ℝ) k k; simp

end LorentzSpacetime

end Zero

/-! ### A: Minkowski, `T = η`, `κ = Λ = 1` -/

/-- **Control A**: full EFE, type-I readings `ρ = −1`, `pᵢ = 1`, actual trace `4`, `D = 0`, the
pressure criterion. -/
theorem minkowski_typeI_control :
    minkowskiSpacetime.EinsteinEquation minkowskiT 1 1 ∧ ∀ x : E4,
      (minkowskiFrame x).ρ = -1 ∧ (minkowskiFrame x).p = (fun _ => 1) ∧
        minkowskiSpacetime.traceAt minkowskiT x =
          -(minkowskiFrame x).ρ + ∑ i, (minkowskiFrame x).p i ∧
        minkowskiSpacetime.traceAt minkowskiT x = 4 ∧
        TypeI.dCoef 1 1 (minkowskiFrame x).ρ (minkowskiFrame x).p = 0 ∧
        TypeI.PressureCriterion 1 1 (minkowskiFrame x).ρ (minkowskiFrame x).p := by
  refine ⟨minkowski_EFE_gT, fun x => ?_⟩
  have htr : minkowskiSpacetime.traceAt minkowskiT x =
      -(minkowskiFrame x).ρ + ∑ i, (minkowskiFrame x).p i :=
    (minkowskiFrame x).traceT_eq (minkowskiSpacetime.met_mem_U x)
  have hρ : (minkowskiFrame x).ρ = -1 := rfl
  have hp : (minkowskiFrame x).p = fun _ => 1 := rfl
  refine ⟨hρ, hp, htr, ?_, ?_, ?_⟩
  · rw [htr, hρ, hp]; norm_num
  · rw [hρ, hp]; norm_num [TypeI.dCoef]
  · rw [hρ, hp]
    refine ⟨?_, fun i => ?_⟩ <;> norm_num [TypeI.dCoef]

/-- The frame trace agrees with the old independent computation `tr_η η = 4`. -/
theorem minkowski_trace_crosscheck (x : E4) :
    -(minkowskiFrame x).ρ + ∑ i, (minkowskiFrame x).p i =
      minkowskiSpacetime.traceT minkowskiT (chartAt E4 x) (chart_mem_atlas E4 x) (chartAt E4 x x) :=
  ((minkowskiFrame x).traceT_eq (minkowskiSpacetime.met_mem_U x)).symm

/-- Old for Minkowski with `Λ = 1`, through the type-I iff. -/
theorem minkowski_old_via_typeI : minkowskiSpacetime.RicciConvergence :=
  (LorentzSpacetime.ricciConvergence_iff_typeI one_pos minkowski_EFE_gT minkowskiFrame).2
    fun x => (minkowski_typeI_control.2 x).2.2.2.2.2

/-- **`Λ ≤ 0` is not necessary**: `Λ = 1 > 0`, SEC and Old both hold. -/
theorem minkowski_lambda_pos_old :
    minkowskiSpacetime.EinsteinEquation minkowskiT 1 1 ∧ (0 : ℝ) < 1 ∧
      minkowskiSpacetime.MatterSEC minkowskiT ∧ minkowskiSpacetime.RicciConvergence := by
  refine ⟨minkowski_EFE_gT, one_pos, ?_, minkowski_old_via_typeI⟩
  refine (LorentzSpacetime.matterSEC_iff_typeI minkowskiFrame).2 fun x => ?_
  show 0 ≤ (-1 : ℝ) + ∑ _i : Fin 3, (1 : ℝ) ∧ ∀ _i : Fin 3, 0 ≤ (-1 : ℝ) + 1
  refine ⟨?_, fun _ => ?_⟩ <;> norm_num

/-! ### B: actual `a = exp` cosmic-time FLRW, `T = 0`, `κ = 1`, `Λ = 3` -/

namespace CosmicFlrw

open Flrw (sdot)

/-- **Actual Ricci tensor of `a = exp`**: `Ric = 3g`. -/
theorem exp_ricci_eq (z V W : E4) :
    (metric Real.exp Real.contDiff_exp Real.exp_pos).ricci z V W = 3 * g Real.exp z V W := by
  rw [ricci_eq, g_apply, Real.deriv_exp, Real.deriv_exp, div_self (Real.exp_pos _).ne']
  ring

theorem exp_ricciForm (z : E4) :
    (metric Real.exp Real.contDiff_exp Real.exp_pos).ricciForm z =
      (3 : ℝ) • (metric Real.exp Real.contDiff_exp Real.exp_pos).g z :=
  ContinuousLinearMap.ext fun V => ContinuousLinearMap.ext fun W => by
    rw [LorentzMetric.ricciForm_apply, exp_ricci_eq, smul_apply, smul_apply, smul_eq_mul]
    rfl

/-- **Actual scalar curvature of `a = exp`**: `Scal = tr_g (3g) = 12`. -/
theorem exp_scalar (z : E4) :
    (metric Real.exp Real.contDiff_exp Real.exp_pos).scalarCurvature z = 12 := by
  rw [LorentzMetric.scalarCurvature, exp_ricciForm, LorentzMetric.traceG_smul,
    LorentzMetric.traceG_self_four _ (Set.mem_univ z) Minkowski.finrank_E4]
  norm_num

/-- **The full Einstein equation `Ein + 3g = 1·0`** in every atlas chart at every point. -/
theorem exp_EFE :
    (spacetime Real.exp Real.contDiff_exp Real.exp_pos).EinsteinEquation
      StressTensorField.zero 1 3 := by
  intro e he y _ v w
  show (metric Real.exp Real.contDiff_exp Real.exp_pos).ricci y v w -
      ((metric Real.exp Real.contDiff_exp Real.exp_pos).scalarCurvature y / 2) *
        (metric Real.exp Real.contDiff_exp Real.exp_pos).g y v w +
      3 * (metric Real.exp Real.contDiff_exp Real.exp_pos).g y v w =
        1 * (0 : E4 →L[ℝ] E4 →L[ℝ] ℝ) v w
  rw [exp_ricci_eq, exp_scalar, metric_g, zero_apply, zero_apply]
  ring

/-- SEC and NEC of the zero stress field hold on `S_exp`. -/
theorem exp_zero_energy :
    (spacetime Real.exp Real.contDiff_exp Real.exp_pos).MatterSEC StressTensorField.zero ∧
      (spacetime Real.exp Real.contDiff_exp Real.exp_pos).MatterNEC StressTensorField.zero :=
  ⟨LorentzSpacetime.matterSEC_zero _, LorentzSpacetime.matterNEC_zero _⟩

/-- The actual complete maximal unit comoving line `G₀` of `S_exp` has `Ric(G₀′,G₀′) = −3`. -/
theorem exp_line_ricci (s : ℝ) :
    (spacetime Real.exp Real.contDiff_exp Real.exp_pos).IsMaximalSpacetimeGeodesic (line 0) univ ∧
      (spacetime Real.exp Real.contDiff_exp Real.exp_pos).TCone (line 0 s) (vel (line 0) s) ∧
      (spacetime Real.exp Real.contDiff_exp Real.exp_pos).gA (line 0) (vel (line 0))
        (vel (line 0)) s = -1 ∧
      (spacetime Real.exp Real.contDiff_exp Real.exp_pos).ricA (line 0) s = -3 :=
  ⟨line_maximal _ _ 0, (line_unit _ _ 0 s).1, (line_unit _ _ 0 s).2, congrFun exp_ricA_line s⟩

/-- **Old fails on `S_exp`.** -/
theorem exp_not_ricciConvergence :
    ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).RicciConvergence := by
  intro h
  have hc := (exp_line_ricci 0).2.1
  have h1 : 0 ≤ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).ricA (line 0) 0 :=
    h _ _ (hc.cCone _)
  rw [(exp_line_ricci 0).2.2.2] at h1
  norm_num at h1

/-- The Λ threshold fails (consistent with the general iff). -/
theorem exp_not_lambdaThreshold :
    ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).LambdaThreshold
      StressTensorField.zero 1 3 := fun h =>
  exp_not_ricciConvergence ((LorentzSpacetime.lambdaThreshold_iff_ricciConvergence exp_EFE).1 h)

/-- **"SEC ⇒ Old for every Λ" is false.** -/
theorem matterSEC_not_implies_old :
    ¬ ∀ (S : LorentzSpacetime E4 E4) (T : StressTensorField (E := E4) (X := E4)) (κ Λ : ℝ),
      0 < κ → S.EinsteinEquation T κ Λ → S.MatterSEC T → S.RicciConvergence := fun h =>
  exp_not_ricciConvergence (h _ StressTensorField.zero 1 3 one_pos exp_EFE exp_zero_energy.1)

end CosmicFlrw

/-! ### C: pointwise pressure counter-forms on the vector space of `η` -/

namespace TypeI

theorem eta_symm : IsSymmForm eta := Minkowski.eta_isLorentzian.1

theorem eta_ev00 : eta (ev 0) (ev 0) = -1 := by simp [Minkowski.eta_apply, Minkowski.ev]

/-- The standard basis is a type-I frame of every diagonal form against `η`. -/
theorem diagE4_isFrame (c : Fin 4 → ℝ) :
    IsFrame eta (diagE4 c) (Pi.basisFun ℝ (Fin 4)) (c 0) (fun i => c i.succ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Minkowski.eta_apply]
  · intro i; fin_cases i <;> simp [Minkowski.eta_apply]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Minkowski.eta_apply]
  · simp [diagE4_apply]
  · intro i; fin_cases i <;> simp [diagE4_apply]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [diagE4_apply]

theorem diagE4_isFrame_of {c : Fin 4 → ℝ} {ρ : ℝ} {p : Fin 3 → ℝ} (hρ : c 0 = ρ)
    (hp : ∀ i, c i.succ = p i) : IsFrame eta (diagE4 c) (Pi.basisFun ℝ (Fin 4)) ρ p := by
  have h := diagE4_isFrame c
  have hp' : (fun i => c i.succ) = p := funext hp
  rw [hρ, hp'] at h
  exact h

/-- `b₀ = e₀` is future directed in the actual Minkowski space-time (any chart point). -/
theorem minkowski_future_e0 (x : E4) :
    (minkowskiSpacetime.metric (chartAt E4 x) (chart_mem_atlas E4 x)).g (chartAt E4 x x)
      (minkowskiSpacetime.timeField (chartAt E4 x) (chart_mem_atlas E4 x) (chartAt E4 x x))
      (Pi.basisFun ℝ (Fin 4) 0) < 0 := by
  simp [minkowskiSpacetime, Minkowski.minkowski, Minkowski.eta_apply, Minkowski.ev]

/-- A constant diagonal stress field with a type-I frame against `η` has a type-I frame at every
point of the actual Minkowski space-time. -/
noncomputable def constFrame {B : E4 →L[ℝ] E4 →L[ℝ] ℝ} (hB : IsSymmForm B) {ρ : ℝ}
    {p : Fin 3 → ℝ} (h : IsFrame eta B (Pi.basisFun ℝ (Fin 4)) ρ p) (x : E4) :
    minkowskiSpacetime.TypeIFrameAt (constStress B hB) x where
  b := Pi.basisFun ℝ (Fin 4)
  ρ := ρ
  p := p
  frame := h
  future := minkowski_future_e0 x

theorem stressA_frame : IsFrame eta stressA (Pi.basisFun ℝ (Fin 4)) 1 (fun _ => -1) :=
  diagE4_isFrame_of (by simp) (fun i => by fin_cases i <;> simp)

theorem stressA_trace : LorentzMetric.formTrace eta stressA = -4 := by
  rw [stressA_frame.formTrace_eq eta_symm (diagE4_symm _) Minkowski.eta_isLorentzian.isInvertible]
  norm_num

theorem stressA_sec_e0 :
    stressA (ev 0) (ev 0) - LorentzMetric.formTrace eta stressA / 2 * eta (ev 0) (ev 0) = -1 := by
  rw [stressA_trace, eta_ev00]
  simp [stressA, diagE4_apply, Minkowski.ev]; norm_num

/-- **Counter-form A**: `ρ + pᵢ = 0` but `ρ + Σp = −2`; `b₀` breaks SEC, NEC holds. -/
theorem stressA_control :
    IsFrame eta stressA (Pi.basisFun ℝ (Fin 4)) 1 (fun _ => -1) ∧
      LorentzMetric.formTrace eta stressA = -4 ∧ NullCriterion 1 (fun _ => -1) ∧
      (1 : ℝ) + ∑ _i : Fin 3, (-1 : ℝ) = -2 ∧ ¬ SECCriterion 1 (fun _ => -1) ∧
      eta (ev 0) (ev 0) = -1 ∧
      stressA (ev 0) (ev 0) - LorentzMetric.formTrace eta stressA / 2 * eta (ev 0) (ev 0) = -1 ∧
      ¬ TimelikePos eta (ev 0)
          (fun v => stressA v v - LorentzMetric.formTrace eta stressA / 2 * eta v v) ∧
      ¬ minkowskiSpacetime.MatterSEC stressAT ∧ minkowskiSpacetime.MatterNEC stressAT := by
  refine ⟨stressA_frame, stressA_trace, fun _ => by norm_num, by simp; norm_num, ?_, eta_ev00,
    stressA_sec_e0, ?_, ?_, ?_⟩
  · intro h; have := h.1; norm_num at this
  · intro h
    have := h (ev 0) (by rw [eta_ev00]; norm_num) (by rw [eta_ev00]; norm_num)
    simp only at this; rw [stressA_sec_e0] at this; norm_num at this
  · intro h
    have := h 0 (ev 0) ⟨by show eta (ev 0) (ev 0) < 0; rw [eta_ev00]; norm_num,
      by show eta (ev 0) (ev 0) < 0; rw [eta_ev00]; norm_num⟩
    change 0 ≤ stressA (ev 0) (ev 0) - LorentzMetric.formTrace eta stressA / 2 *
      eta (ev 0) (ev 0) at this
    rw [stressA_sec_e0] at this; norm_num at this
  · exact (LorentzSpacetime.matterNEC_iff_typeI (constFrame (diagE4_symm _) stressA_frame)).2
      fun _ _ => by show (0 : ℝ) ≤ 1 + -1; norm_num

theorem stressB_frame : IsFrame eta stressB (Pi.basisFun ℝ (Fin 4)) 0 ![-1, 1, 1] :=
  diagE4_isFrame_of (by simp) (fun i => by fin_cases i <;> simp)

theorem stressB_trace : LorentzMetric.formTrace eta stressB = 1 := by
  rw [stressB_frame.formTrace_eq eta_symm (diagE4_symm _) Minkowski.eta_isLorentzian.isInvertible]
  simp [Fin.sum_univ_three]

theorem stressB_kN : stressB kN kN = -1 := by
  show stressB (ev 0 + ev 1) (ev 0 + ev 1) = -1
  simp [stressB, diagE4_apply, Minkowski.ev]

theorem sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem eta_w : eta (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) = -1 := by
  simp [Minkowski.eta_apply, Minkowski.ev]; norm_num

theorem eta_e0_w : eta (ev 0) (Real.sqrt 2 • ev 0 + ev 1) < 0 := by
  simp [Minkowski.eta_apply, Minkowski.ev]

theorem stressB_w :
    stressB (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) +
      LorentzMetric.formTrace eta stressB / 2 = -1 / 2 := by
  rw [stressB_trace]
  simp [stressB, diagE4_apply, Minkowski.ev]; norm_num

theorem stressB_sec_w :
    stressB (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) -
      LorentzMetric.formTrace eta stressB / 2 *
        eta (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) = -1 / 2 := by
  rw [eta_w, ← stressB_w]; ring

/-- **Counter-form B**: `ρ + Σp = 1 > 0` but `ρ + p₁ < 0`; the actual null `b₀ + b₁` breaks NEC and
the actual unit timelike `√2 b₀ + b₁` breaks SEC. -/
theorem stressB_control :
    IsFrame eta stressB (Pi.basisFun ℝ (Fin 4)) 0 ![-1, 1, 1] ∧
      LorentzMetric.formTrace eta stressB = 1 ∧ (0 : ℝ) + ∑ i, ![(-1 : ℝ), 1, 1] i = 1 ∧
      (0 : ℝ) + ![(-1 : ℝ), 1, 1] 0 < 0 ∧ ¬ NullCriterion 0 ![-1, 1, 1] ∧
      kN ≠ 0 ∧ eta kN kN = 0 ∧ eta (ev 0) kN < 0 ∧ stressB kN kN = -1 ∧
      ¬ NullPos eta (ev 0) (fun k => stressB k k) ∧
      eta (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) = -1 ∧
      eta (ev 0) (Real.sqrt 2 • ev 0 + ev 1) < 0 ∧
      stressB (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) +
          LorentzMetric.formTrace eta stressB / 2 = -1 / 2 ∧
      ¬ TimelikePos eta (ev 0)
          (fun v => stressB v v - LorentzMetric.formTrace eta stressB / 2 * eta v v) ∧
      ¬ minkowskiSpacetime.MatterNEC stressBT ∧ ¬ minkowskiSpacetime.MatterSEC stressBT := by
  have hk0 : kN ≠ 0 := (negDt_kN_cCone 0).1
  have hkf : eta (ev 0) kN < 0 := by rw [negDt_eta_ev0_kN]; norm_num
  refine ⟨stressB_frame, stressB_trace, by simp [Fin.sum_univ_three], by simp,
    fun h => by have := h 0; norm_num at this, hk0, negDt_kN_null, hkf, stressB_kN, ?_, eta_w,
    eta_e0_w, stressB_w, ?_, ?_, ?_⟩
  · intro h
    have := h kN hk0 negDt_kN_null hkf
    simp only at this; rw [stressB_kN] at this; norm_num at this
  · intro h
    have := h _ (by rw [eta_w]; norm_num) eta_e0_w
    simp only at this; rw [stressB_sec_w] at this; norm_num at this
  · intro h
    have := h 0 kN (negDt_kN_cCone 0) (by show eta kN kN = 0; exact negDt_kN_null)
    change 0 ≤ stressB kN kN at this
    rw [stressB_kN] at this; norm_num at this
  · intro h
    have := h 0 (Real.sqrt 2 • ev 0 + ev 1)
      ⟨by show eta _ _ < 0; rw [eta_w]; norm_num, by show eta (ev 0) _ < 0; exact eta_e0_w⟩
    change 0 ≤ stressB (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) -
      LorentzMetric.formTrace eta stressB / 2 *
        eta (Real.sqrt 2 • ev 0 + ev 1) (Real.sqrt 2 • ev 0 + ev 1) at this
    rw [stressB_sec_w] at this; norm_num at this

end TypeI

/-! ### D: `κ = 0` range control -/

/-- **`κ > 0` cannot be dropped in NEC ↔ NCC**: `κ = Λ = 0`, full EFE, NCC holds (`Ric = 0`), the
matter NEC fails at the actual null `kN`. -/
theorem kappa_zero_NEC_control :
    minkowskiSpacetime.EinsteinEquation negDtT 0 0 ∧ minkowskiSpacetime.NullRicciConvergence ∧
      ¬ minkowskiSpacetime.MatterNEC negDtT := by
  refine ⟨negDt_EFE, fun x v _ _ => ?_, fun h => ?_⟩
  · show 0 ≤ minkowski.ricci (chartAt E4 x x) v v
    exact le_of_eq (Minkowski.minkowski_ricci _ _ _).symm
  · have := h 0 kN (negDt_kN_cCone 0) (by show eta kN kN = 0; exact negDt_kN_null)
    exact absurd this (not_le.2 negT_kN_negative)

end SingularityLab.Geometry
