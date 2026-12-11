import SingularityLab.Geometry.C2SelectedNullRayClassification

/-!
# Actual normalized future null-normal fibers

At one selected spacelike surface point, the unit future normal fiber consists of exactly
the two normalized selected normals.  Its nonemptiness and compactness are proved, not supplied.
The normal fields used for expansion are rescaled by constants fixed at that point; no
differentiability of the ambient norm or of a pointwise norm-normalization map is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace SG32Spec

/-- Constant nonzero rescaling preserves the actual local null-normal field predicate. -/
theorem IsNullNormalSurfaceAt.const_smul {S : LorentzSpacetimeC2 E X} {d : ℕ}
    {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (h : IsNullNormalSurfaceAt S σ ell u₀) {a : ℝ} (ha : a ≠ 0) :
    IsNullNormalSurfaceAt S σ (fun u => a • ell u) u₀ := by
  rcases h with ⟨hsource, hσ, hell, hspace, hnormal, hne⟩
  refine ⟨hsource, hσ, hell.const_smul a, hspace, ?_, smul_ne_zero ha hne⟩
  filter_upwards [hnormal] with u hu
  constructor
  · simp [map_smul, _root_.smul_apply, hu.1]
  · intro w
    simp [map_smul, _root_.smul_apply, hu.2 w]

end SG32Spec

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- The plus normal field with a constant normalization factor fixed at the selected point. -/
noncomputable def C2SelectedFutureNullPair.unitPlusField (P : C2SelectedFutureNullPair S) :
    (Fin 2 → ℝ) → E :=
  fun u => ‖P.ellPlus P.u₀‖⁻¹ • P.ellPlus u

/-- The minus normal field with a constant normalization factor fixed at the selected point. -/
noncomputable def C2SelectedFutureNullPair.unitMinusField (P : C2SelectedFutureNullPair S) :
    (Fin 2 → ℝ) → E :=
  fun u => ‖P.ellMinus P.u₀‖⁻¹ • P.ellMinus u

/-- The normalized plus normal at the selected point. -/
noncomputable def C2SelectedFutureNullPair.unitPlus (P : C2SelectedFutureNullPair S) : E :=
  P.unitPlusField P.u₀

/-- The normalized minus normal at the selected point. -/
noncomputable def C2SelectedFutureNullPair.unitMinus (P : C2SelectedFutureNullPair S) : E :=
  P.unitMinusField P.u₀

/-- All unit future null vectors normal to the same selected tangent plane. -/
def C2SelectedFutureNullPair.unitFutureNormalFiber (P : C2SelectedFutureNullPair S) : Set E :=
  {n | ‖n‖ = 1 ∧ gBase S P.σ P.u₀ n n = 0 ∧
    (∀ w : Fin 2 → ℝ, gBase S P.σ P.u₀ n (surfTan P.σ P.u₀ w) = 0) ∧
      S.IsFutureVecC2 (P.σ P.u₀) n}

theorem C2SelectedFutureNullPair.unitPlusField_normal (P : C2SelectedFutureNullPair S) :
    IsNullNormalSurfaceAt S P.σ P.unitPlusField P.u₀ :=
  P.plus_normal.const_smul (inv_ne_zero (norm_ne_zero_iff.mpr P.plus_normal.2.2.2.2.2))

theorem C2SelectedFutureNullPair.unitMinusField_normal (P : C2SelectedFutureNullPair S) :
    IsNullNormalSurfaceAt S P.σ P.unitMinusField P.u₀ :=
  P.minus_normal.const_smul (inv_ne_zero (norm_ne_zero_iff.mpr P.minus_normal.2.2.2.2.2))

theorem C2SelectedFutureNullPair.unitPlus_mem (P : C2SelectedFutureNullPair S) :
    P.unitPlus ∈ P.unitFutureNormalFiber := by
  have hk := P.plus_normal.2.2.2.2.2
  have hpos : 0 < ‖P.ellPlus P.u₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hk)
  refine ⟨?_, gBase_ell_ell S P.unitPlusField_normal,
    gBase_ell_tan S P.unitPlusField_normal, ?_⟩
  · simp [unitPlus, unitPlusField, norm_smul, norm_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  · change (S.met (P.σ P.u₀)).g (chartAt E (P.σ P.u₀) (P.σ P.u₀))
      (S.timeVecC2 (P.σ P.u₀)) (‖P.ellPlus P.u₀‖⁻¹ • P.ellPlus P.u₀) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hpos P.plus_future

theorem C2SelectedFutureNullPair.unitMinus_mem (P : C2SelectedFutureNullPair S) :
    P.unitMinus ∈ P.unitFutureNormalFiber := by
  have hk := P.minus_normal.2.2.2.2.2
  have hpos : 0 < ‖P.ellMinus P.u₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hk)
  refine ⟨?_, gBase_ell_ell S P.unitMinusField_normal,
    gBase_ell_tan S P.unitMinusField_normal, ?_⟩
  · simp [unitMinus, unitMinusField, norm_smul, norm_inv,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  · change (S.met (P.σ P.u₀)).g (chartAt E (P.σ P.u₀) (P.σ P.u₀))
      (S.timeVecC2 (P.σ P.u₀)) (‖P.ellMinus P.u₀‖⁻¹ • P.ellMinus P.u₀) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hpos P.minus_future

/-- The two normalized future null normals remain different. -/
theorem C2SelectedFutureNullPair.unitPlus_ne_unitMinus (P : C2SelectedFutureNullPair S) :
    P.unitPlus ≠ P.unitMinus := by
  intro heq
  have hk : 0 < ‖P.ellPlus P.u₀‖ := norm_pos_iff.mpr P.plus_normal.2.2.2.2.2
  have hl : 0 < ‖P.ellMinus P.u₀‖ := norm_pos_iff.mpr P.minus_normal.2.2.2.2.2
  have hmul := congrArg (fun v : E => ‖P.ellMinus P.u₀‖ • v) heq
  simp only [unitPlus, unitMinus, unitPlusField, unitMinusField, smul_smul,
    mul_inv_cancel₀ hl.ne', one_smul] at hmul
  exact P.different_rays (‖P.ellMinus P.u₀‖ * ‖P.ellPlus P.u₀‖⁻¹)
    (mul_pos hl (inv_pos.mpr hk)) hmul.symm

/-- In four dimensions the actual unit future normal fiber has exactly these two vectors. -/
theorem C2SelectedFutureNullPair.unitFutureNormalFiber_eq_pair
    (P : C2SelectedFutureNullPair S) (hdim : Module.finrank ℝ E = 4) :
    P.unitFutureNormalFiber = {P.unitPlus, P.unitMinus} := by
  have eq_unit {k n : E} {a : ℝ} (hk : k ≠ 0) (ha : 0 < a)
      (heq : n = a • k) (hnorm : ‖n‖ = 1) : n = ‖k‖⁻¹ • k := by
    have hn := congrArg norm heq
    rw [hnorm, norm_smul, Real.norm_of_nonneg ha.le] at hn
    have ha' : a = 1 / ‖k‖ := (eq_div_iff (norm_ne_zero_iff.mpr hk)).mpr hn.symm
    simpa only [ha', one_div] using heq
  ext n
  constructor
  · rintro ⟨hnorm, hnull, hnormal, hfuture⟩
    rcases P.covers_future_null_normals hdim hnormal hnull hfuture with
      ⟨a, ha, heq⟩ | ⟨a, ha, heq⟩
    · have hn : n = P.unitPlus := eq_unit P.plus_normal.2.2.2.2.2 ha heq hnorm
      simp [hn]
    · have hn : n = P.unitMinus := eq_unit P.minus_normal.2.2.2.2.2 ha heq hnorm
      simp [hn]
  · intro hn
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hn) with h | h
    · exact h ▸ P.unitPlus_mem
    · exact h ▸ P.unitMinus_mem

/-- Nonemptiness is supplied by the actual selected normal, not by a type-level witness field. -/
theorem C2SelectedFutureNullPair.unitFutureNormalFiber_nonempty
    (P : C2SelectedFutureNullPair S) : P.unitFutureNormalFiber.Nonempty :=
  ⟨P.unitPlus, P.unitPlus_mem⟩

/-- Compactness of the actual normal fiber follows from the proved two-ray classification. -/
theorem C2SelectedFutureNullPair.isCompact_unitFutureNormalFiber
    (P : C2SelectedFutureNullPair S) (hdim : Module.finrank ℝ E = 4) :
    IsCompact P.unitFutureNormalFiber := by
  rw [P.unitFutureNormalFiber_eq_pair hdim]
  exact isCompact_singleton.insert P.unitPlus

/-- Constant normalization at the selected point preserves the contracting plus expansion. -/
theorem C2SelectedFutureTrappedPoint.unitPlusField_expansion_neg
    (P : C2SelectedFutureTrappedPoint S) :
    nullExpansion S P.σ P.toC2SelectedFutureNullPair.unitPlusField P.u₀ P.frame < 0 := by
  rw [nullExpansion_eq_mul_of_value_eq_smul S P.plus_normal
    P.toC2SelectedFutureNullPair.unitPlusField_normal
    (a := ‖P.ellPlus P.u₀‖⁻¹) rfl P.frame]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr P.plus_normal.2.2.2.2.2))
    P.plus_contracting

/-- Constant normalization at the selected point preserves the contracting minus expansion. -/
theorem C2SelectedFutureTrappedPoint.unitMinusField_expansion_neg
    (P : C2SelectedFutureTrappedPoint S) :
    nullExpansion S P.σ P.toC2SelectedFutureNullPair.unitMinusField P.u₀ P.frame < 0 := by
  rw [nullExpansion_eq_mul_of_value_eq_smul S P.minus_normal
    P.toC2SelectedFutureNullPair.unitMinusField_normal
    (a := ‖P.ellMinus P.u₀‖⁻¹) rfl P.frame]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr P.minus_normal.2.2.2.2.2))
    P.minus_contracting

end LorentzSpacetimeC2
end SingularityLab.Geometry
