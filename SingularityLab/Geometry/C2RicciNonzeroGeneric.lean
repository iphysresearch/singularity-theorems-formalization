import SingularityLab.Geometry.C2HPGenericAntisym
import SingularityLab.Geometry.NegativeCausalRicciOpen

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set SG31Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace LorentzMetricC2
variable (M : LorentzMetricC2 E) {x T : E}

/-- In a non-null direction, a nonzero actual Ricci trace forces genericity. -/
theorem isGenericVecC2_of_ricci_ne_zero_of_not_null (hx : x ∈ M.U)
    (hTT : M.g x T T ≠ 0) (hRic : M.ricci x T T ≠ 0) : IsGenericVecC2 M x T := by
  by_contra hgen
  have hzero (a b c d : E) : genTensorC2 M x T a b c d = 0 := by
    by_contra hn
    exact hgen ⟨a,b,c,d,hn⟩
  have hrho (a b : E) : tidalFormC2 M x T a b = 0 := by
    have h := hzero T a b T
    simp only [genTensorC2, M.tidalFormC2_self_left,
      M.tidalFormC2_self_right hx, mul_zero, zero_mul, sub_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hTT)).resolve_left hTT
  have hop : M.riemOp x T T = 0 := by
    ext a
    change M.riem x a T T = 0
    exact (M.lorentz x hx).eq_zero_of_forall fun b => hrho a b
  apply hRic
  change LinearMap.trace ℝ E (M.riemOp x T T) = 0
  rw [hop]
  simp

/-- The null case uses an actual two-dimensional screen, not an assumed frame. -/
theorem isGenericVecC2_of_ricci_ne_zero_of_null (hdim : Module.finrank ℝ E = 4)
    (hx : x ∈ M.U) (hTT : M.g x T T = 0) (hT : T ≠ 0)
    (hRic : M.ricci x T T ≠ 0) : IsGenericVecC2 M x T := by
  obtain ⟨l,e,hll,hkl,hke,hle,hee⟩ := FormAlg.exists_null_frame (d := 2)
    (M.lorentz x hx) hTT hT (by simpa using hdim)
  by_contra hgen
  have hz (i : Fin 2) : M.g x (e i) (M.riem x (e i) T T) = 0 := by
    have hρ : tidalFormC2 M x T (e i) (e i) = 0 := by
      by_contra hn
      exact hgen ((M.isGenericVecC2_iff_null hx hTT hll hkl hke hle hee
        (by simpa using hdim)).mpr ⟨i,i,hn⟩)
    rw [tidalFormC2, M.symm hx] at hρ
    exact hρ
  apply hRic
  rw [M.ricci_null hx hTT hll hkl hke hle hee (by simpa using hdim)]
  exact Finset.sum_eq_zero fun i _ => hz i

theorem isGenericVecC2_of_ricci_ne_zero (hdim : Module.finrank ℝ E = 4)
    (hx : x ∈ M.U) (hT : T ≠ 0) (hRic : M.ricci x T T ≠ 0) : IsGenericVecC2 M x T := by
  by_cases ht : M.g x T T = 0
  · exact M.isGenericVecC2_of_ricci_ne_zero_of_null hdim hx ht hT hRic
  · exact M.isGenericVecC2_of_ricci_ne_zero_of_not_null hx ht hRic

theorem hpIsGenericVecAntisym_of_ricci_ne_zero (hdim : Module.finrank ℝ E = 4)
    (hx : x ∈ M.U) (hT : T ≠ 0) (hRic : M.ricci x T T ≠ 0) :
    M.HPIsGenericVecAntisym x T :=
  (M.hpIsGenericVecAntisym_iff hx T).mpr (M.isGenericVecC2_of_ricci_ne_zero hdim hx hT hRic)

theorem hpIsGenericVecAntisym_of_mem_negativeRegion (hdim : Module.finrank ℝ E = 4)
    (hx : x ∈ M.strictNegativeCausalRicciRegion) (hT : T ≠ 0) (hc : M.g x T T ≤ 0) :
    M.HPIsGenericVecAntisym x T :=
  M.hpIsGenericVecAntisym_of_ricci_ne_zero hdim hx.1 hT (hx.2 T hT hc).ne

end LorentzMetricC2
end SingularityLab.Geometry
