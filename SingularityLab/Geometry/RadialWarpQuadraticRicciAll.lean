import SingularityLab.Geometry.RadialWarpQuadraticRicci
import SingularityLab.Geometry.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

noncomputable def quadraticHessianAt (a : ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (t φ : ℝ) (U V : E4) : ℝ :=
  fderiv ℝ (fderiv ℝ (quadraticAmplitude a Q)) (nullCirclePoint t φ) U V

theorem quadraticHessianAt_k_zero {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (V : E4) :
    quadraticHessianAt a Q t φ (nullPointK a t φ) V = 0 ∧
      quadraticHessianAt a Q t φ V (nullPointK a t φ) = 0 := by
  constructor <;> unfold quadraticHessianAt <;> rw [quadraticAmplitude_secondJet ha hQ] <;>
    simp [nullPointK, nullCircleVector, nullCirclePoint, nullCircleTangent,
      nullUnitPoint, nullUnitTangent, Pi.smul_apply, smul_eq_mul]

theorem quadraticHessianAt_l_zero {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ) (V : E4) :
    quadraticHessianAt a Q t φ (nullPointL a t φ) V = 0 ∧
      quadraticHessianAt a Q t φ V (nullPointL a t φ) = 0 := by
  constructor <;> unfold quadraticHessianAt <;> rw [quadraticAmplitude_secondJet ha hQ] <;>
    simp [nullPointL, nullCirclePoint, nullCircleTangent, nullUnitPoint, nullUnitTangent,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

theorem quadraticHessianAt_screen {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j)) (t φ : ℝ)
    (hA : a t ≠ 0) (i j : Fin 2) :
    quadraticHessianAt a Q t φ (nullPointScreen a t i) (nullPointScreen a t j) =
      Q t i j + Q t j i :=
  quadraticAmplitude_secondJet_screen ha hQ t φ hA i j

private theorem c2_at_for_allRicci {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} {U : Set E4} {x : E4} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hU : IsOpen U) (hx : x ∈ U) : ContDiffAt ℝ 2 f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

section SameMetricGerm
variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))
variable (N : LorentzMetric E4) (t φ : ℝ) (hN : nullCirclePoint t φ ∈ N.U)
variable (hform : N.g =ᶠ[𝓝 (nullCirclePoint t φ)] quadraticMetricField a Q L)

include ha hp hQ hL N t φ hform in
theorem quadraticMetric_secondJet_all (U V W Z : E4) :
    LorentzMetric.secondMetricJetDifference (metric a ha hp) N (nullCirclePoint t φ) U V W Z =
      -quadraticHessianAt a Q t φ U V * doubleNullPlus a (nullCirclePoint t φ) W *
        doubleNullPlus a (nullCirclePoint t φ) Z -
      quadraticHessianAt a L t φ U V * doubleNullMinus a (nullCirclePoint t φ) W *
        doubleNullMinus a (nullCirclePoint t φ) Z := by
  exact LorentzMetric.doubleCoframe_metric_secondJet
    (M := metric a ha hp) (N := N)
    (c2_at_for_allRicci (quadraticAmplitude_contDiffOn ha hQ) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at_for_allRicci (quadraticAmplitude_contDiffOn ha hL) isOpen_domain (nullCirclePoint_mem_domain t φ))
    (c2_at_for_allRicci (doubleNullPlus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (c2_at_for_allRicci (doubleNullMinus_contDiffOn ha) isOpen_angularDomain (nullCirclePoint_mem_angularDomain t φ))
    (quadraticAmplitude_zeroJet a Q t φ) (quadraticAmplitude_zeroJet a L t φ)
    (quadraticAmplitude_firstJet ha hQ t φ) (quadraticAmplitude_firstJet ha hL t φ)
    (nullCirclePoint_mem_domain t φ) hform U V W Z

include ha hp hQ hL N t φ hN hform in
theorem quadraticMetric_Rm_vv (U v Z : E4) :
    N.Rm (nullCirclePoint t φ) U v v Z - (metric a ha hp).Rm (nullCirclePoint t φ) U v v Z =
      (1 / 2 : ℝ) *
        (-quadraticHessianAt a Q t φ U v * doubleNullPlus a (nullCirclePoint t φ) v * doubleNullPlus a (nullCirclePoint t φ) Z +
          quadraticHessianAt a Q t φ U Z * (doubleNullPlus a (nullCirclePoint t φ) v)^2 +
          quadraticHessianAt a Q t φ v v * doubleNullPlus a (nullCirclePoint t φ) U * doubleNullPlus a (nullCirclePoint t φ) Z -
          quadraticHessianAt a Q t φ v Z * doubleNullPlus a (nullCirclePoint t φ) U * doubleNullPlus a (nullCirclePoint t φ) v +
          (-quadraticHessianAt a L t φ U v * doubleNullMinus a (nullCirclePoint t φ) v * doubleNullMinus a (nullCirclePoint t φ) Z +
          quadraticHessianAt a L t φ U Z * (doubleNullMinus a (nullCirclePoint t φ) v)^2 +
          quadraticHessianAt a L t φ v v * doubleNullMinus a (nullCirclePoint t φ) U * doubleNullMinus a (nullCirclePoint t φ) Z -
          quadraticHessianAt a L t φ v Z * doubleNullMinus a (nullCirclePoint t φ) U * doubleNullMinus a (nullCirclePoint t φ) v)) := by
  have hfirst := quadraticMetric_firstJet ha hp hQ hL N t φ hform
  have hR := LorentzMetric.Rm_sub_of_firstJet (M := metric a ha hp) (N := N)
    (nullCirclePoint_mem_domain t φ) hN hfirst.1 hfirst.2 U v v Z
  rw [quadraticMetric_secondJet_all ha hp hQ hL N t φ hform,
    quadraticMetric_secondJet_all ha hp hQ hL N t φ hform,
    quadraticMetric_secondJet_all ha hp hQ hL N t φ hform,
    quadraticMetric_secondJet_all ha hp hQ hL N t φ hform] at hR
  convert hR using 1 <;> ring

include ha hp hQ hL N t φ hN hform in
theorem quadraticMetric_Rm_null_cross (v : E4) :
    (N.Rm (nullCirclePoint t φ) (nullPointK a t φ) v v (nullPointL a t φ) -
      (metric a ha hp).Rm (nullCirclePoint t φ) (nullPointK a t φ) v v (nullPointL a t φ) = 0) ∧
    (N.Rm (nullCirclePoint t φ) (nullPointL a t φ) v v (nullPointK a t φ) -
      (metric a ha hp).Rm (nullCirclePoint t φ) (nullPointL a t φ) v v (nullPointK a t φ) = 0) := by
  have hA : a t ≠ 0 := (hp t).ne'
  constructor
  · rw [quadraticMetric_Rm_vv ha hp hQ hL N t φ hN hform]
    simp only [(quadraticHessianAt_k_zero ha hQ t φ v).1,
      (quadraticHessianAt_k_zero ha hQ t φ (nullPointL a t φ)).1,
      (quadraticHessianAt_l_zero ha hQ t φ v).2,
      (quadraticHessianAt_k_zero ha hL t φ v).1,
      (quadraticHessianAt_k_zero ha hL t φ (nullPointL a t φ)).1,
      (quadraticHessianAt_l_zero ha hL t φ v).2,
      doubleNullPlus_nullPointL, doubleNullMinus_nullPointK a t φ hA,
      zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
  · rw [quadraticMetric_Rm_vv ha hp hQ hL N t φ hN hform]
    simp only [(quadraticHessianAt_l_zero ha hQ t φ v).1,
      (quadraticHessianAt_l_zero ha hQ t φ (nullPointK a t φ)).1,
      (quadraticHessianAt_k_zero ha hQ t φ v).2,
      (quadraticHessianAt_l_zero ha hL t φ v).1,
      (quadraticHessianAt_l_zero ha hL t φ (nullPointK a t φ)).1,
      (quadraticHessianAt_k_zero ha hL t φ v).2,
      doubleNullPlus_nullPointL, doubleNullMinus_nullPointK a t φ hA,
      zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]

include ha hp hQ hL N t φ hN hform in
theorem quadraticMetric_Rm_screen_all (v : E4) (i : Fin 2) :
    N.Rm (nullCirclePoint t φ) (nullPointScreen a t i) v v (nullPointScreen a t i) -
      (metric a ha hp).Rm (nullCirclePoint t φ) (nullPointScreen a t i) v v (nullPointScreen a t i) =
      Q t i i * (doubleNullPlus a (nullCirclePoint t φ) v)^2 +
        L t i i * (doubleNullMinus a (nullCirclePoint t φ) v)^2 := by
  rw [quadraticMetric_Rm_vv ha hp hQ hL N t φ hN hform]
  simp only [doubleNullPlus_nullPointScreen, doubleNullMinus_nullPointScreen,
    zero_mul, mul_zero, neg_zero, add_zero, zero_add, sub_zero]
  rw [quadraticHessianAt_screen ha hQ t φ (hp t).ne',
    quadraticHessianAt_screen ha hL t φ (hp t).ne']
  ring

include ha hp hQ hL N t φ hN hform in
theorem quadraticMetric_ricci_all (v : E4) :
    N.ricci (nullCirclePoint t φ) v v - (metric a ha hp).ricci (nullCirclePoint t φ) v v =
      (Q t).trace * (doubleNullPlus a (nullCirclePoint t φ) v)^2 +
        (L t).trace * (doubleNullMinus a (nullCirclePoint t φ) v)^2 := by
  let P := nullCirclePoint t φ
  let M := metric a ha hp
  let k := nullPointK a t φ
  let l := nullPointL a t φ
  let e := nullPointScreen a t
  have hP : P ∈ M.U := nullCirclePoint_mem_domain t φ
  have hA : a t ≠ 0 := (hp t).ne'
  have h0 : N.g P = M.g P := (quadraticMetric_firstJet ha hp hQ hL N t φ hform).1
  have hk : M.g P k k = 0 := nullPointK_g_zero a t φ hA
  have hl : M.g P l l = 0 := nullPointL_g_self a t φ
  have hkl : M.g P k l = -1 := nullPointK_g_l a t φ hA
  have hke : ∀ i : Fin 2, M.g P k (e i) = 0 := by
    intro i
    change g a (nullCirclePoint t φ) (nullPointK a t φ) (nullPointScreen a t i) = 0
    rw [g_symm]
    exact nullPointScreen_g_k a t φ i
  have hle : ∀ i : Fin 2, M.g P l (e i) = 0 := by
    intro i
    change g a (nullCirclePoint t φ) (nullPointL a t φ) (nullPointScreen a t i) = 0
    rw [g_symm]
    exact nullPointScreen_g_l a t φ i
  have hee : ∀ i j : Fin 2, M.g P (e i) (e j) = if i = j then 1 else 0 :=
    nullPointScreen_g a t φ hA
  have hdual := M.null_dual (d := 2) hP hk hl hkl hke hle hee
  have htrace := dual_trace (m := 3) hdual (by simpa using Minkowski.finrank_E4)
    (N.riemOp P v v - M.riemOp P v v)
  have hEval (U Z : E4) :
      M.g P Z ((N.riemOp P v v - M.riemOp P v v) U) =
        N.Rm P U v v Z - M.Rm P U v v Z := by
    simp only [LinearMap.sub_apply, LorentzMetric.riemOp_apply, map_sub, LorentzMetric.Rm, h0]
    rw [M.symm hP Z (N.riem P U v v), M.symm hP Z (M.riem P U v v)]
  rw [map_sub] at htrace
  change N.ricci P v v - M.ricci P v v = _ at htrace
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at htrace
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, neg_apply] at htrace
  simp_rw [hEval] at htrace
  dsimp only [P, M, k, l, e] at htrace
  have hcross := quadraticMetric_Rm_null_cross ha hp hQ hL N t φ hN hform v
  simp only [hcross.1, hcross.2, neg_zero, zero_add, add_zero] at htrace
  simp_rw [quadraticMetric_Rm_screen_all ha hp hQ hL N t φ hN hform v] at htrace
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply] using htrace

end SameMetricGerm
end SingularityLab.Geometry.RadialWarp
