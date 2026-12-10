import SingularityLab.Geometry.C2OrientedTrappedFocal
import SingularityLab.Geometry.NullNormalPair

/-!
# The two selected future null rays exhaust the normal directions

This is pointwise Lorentzian linear algebra on the tangent plane of one actual C² local
surface.  The selected normals need not be normalized: their different future rays suffice.
No curvature, completeness, compactness or global causal hypothesis is used.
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

/-- For two actual local null normal fields to the same surface, expansion at the base point
depends linearly on the value of the normal there.  No relation between the derivatives of the
two fields is assumed: normality and the proved Weingarten identity remove those derivatives. -/
theorem nullExpansion_eq_mul_of_value_eq_smul
    (S : LorentzSpacetimeC2 E X) {d : ℕ} {σ : (Fin d → ℝ) → X}
    {ell ell' : (Fin d → ℝ) → E} {u₀ : Fin d → ℝ}
    (hell : IsNullNormalSurfaceAt S σ ell u₀)
    (hell' : IsNullNormalSurfaceAt S σ ell' u₀) {a : ℝ}
    (hvalue : ell' u₀ = a • ell u₀) (frame : Fin d → Fin d → ℝ) :
    nullExpansion S σ ell' u₀ frame = a * nullExpansion S σ ell u₀ frame := by
  have hchi (v w : Fin d → ℝ) :
      chiForm S σ ell' u₀ v w = a * chiForm S σ ell u₀ v w := by
    rw [chiForm_eq S hell', chiForm_eq S hell]
    simp only [nullSecondFF, hvalue, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have hmat : chiMat S σ ell' u₀ frame = a • chiMat S σ ell u₀ frame := by
    ext i j
    simp only [chiMat, Matrix.smul_apply, smul_eq_mul]
    exact hchi (frame i) (frame j)
  unfold nullExpansion
  rw [hmat, Matrix.trace_smul, smul_eq_mul]

end SG32Spec

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- Every future null normal of the same two-dimensional tangent plane is a positive multiple
of one of its two selected different future null normals.  The classification uses the actual
metric at the selected surface point and requires no geometric provider. -/
theorem C2SelectedFutureNullPair.covers_future_null_normals
    (P : C2SelectedFutureNullPair S) (hdim : Module.finrank ℝ E = 4) {n : E}
    (hnormal : ∀ w : Fin 2 → ℝ,
      gBase S P.σ P.u₀ n (surfTan P.σ P.u₀ w) = 0)
    (hnull : gBase S P.σ P.u₀ n n = 0)
    (hfuture : S.IsFutureVecC2 (P.σ P.u₀) n) :
    (∃ a : ℝ, 0 < a ∧ n = a • P.ellPlus P.u₀) ∨
      ∃ a : ℝ, 0 < a ∧ n = a • P.ellMinus P.u₀ := by
  let b := gBase S P.σ P.u₀
  let k := P.ellPlus P.u₀
  let l := P.ellMinus P.u₀
  let T := S.timeVecC2 (P.σ P.u₀)
  have hb : IsLorentzian b :=
    (S.met (P.σ P.u₀)).lorentz _ (S.met_mem_U (P.σ P.u₀))
  have hkk : b k k = 0 := gBase_ell_ell S P.plus_normal
  have hll : b l l = 0 := gBase_ell_ell S P.minus_normal
  have hk0 : k ≠ 0 := P.plus_normal.2.2.2.2.2
  have hkD : ∀ w : Fin 2 → ℝ, b k (surfTan P.σ P.u₀ w) = 0 :=
    gBase_ell_tan S P.plus_normal
  have hlD : ∀ w : Fin 2 → ℝ, b l (surfTan P.σ P.u₀ w) = 0 :=
    gBase_ell_tan S P.minus_normal
  have hTk : b T k < 0 := P.plus_future
  have hTl : b T l < 0 := P.minus_future
  have hTn : b T n < 0 := hfuture
  have scalar_pos : ∀ {v w : E} {a : ℝ}, b T v < 0 → b T w < 0 →
      w = a • v → 0 < a := by
    intro v w a hv hw heq
    rw [heq, map_smul, smul_eq_mul] at hw
    by_contra ha
    have hnonneg := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp ha) hv.le
    linarith
  have hkl : b k l ≠ 0 := by
    intro hzero
    obtain ⟨a, ha⟩ := hb.eq_smul_of_perp_null hkk hk0 hzero hll
    exact P.different_rays a (scalar_pos hTk hTl ha) ha
  let c : ℝ := -(b k l)⁻¹
  let l' : E := c • l
  have hll' : b l' l' = 0 := by
    simp [l', map_smul, _root_.smul_apply, hll]
  have hkl' : b k l' = -1 := by
    change b k (c • l) = -1
    rw [map_smul, smul_eq_mul]
    change -(b k l)⁻¹ * b k l = -1
    rw [neg_mul, inv_mul_cancel₀ hkl]
  have hlD' : ∀ w : Fin 2 → ℝ, b l' (surfTan P.σ P.u₀ w) = 0 := by
    intro w
    simp [l', map_smul, _root_.smul_apply, hlD w]
  rcases hb.null_normal_dichotomy hdim (by simp)
      (surfTan_injective S P.plus_normal) hkk hll' hkl' hkD hlD' hnormal hnull with
      ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl ⟨a, scalar_pos hTk hTn ha, ha⟩
  · have heq : n = (a * c) • l := by simpa only [l', smul_smul] using ha
    exact Or.inr ⟨a * c, scalar_pos hTl hTn heq, heq⟩

/-- The two selected contracting future rays imply negative expansion for every actual local
future null normal field of the same surface at the same point.  The coverage theorem and the
value-based expansion scaling supply the universal conclusion; it is not a provider field. -/
theorem C2SelectedFutureTrappedPoint.all_future_normal_expansion_neg
    (P : C2SelectedFutureTrappedPoint S) (hdim : Module.finrank ℝ E = 4)
    {ell : (Fin 2 → ℝ) → E}
    (hNormal : IsNullNormalSurfaceAt S P.σ ell P.u₀)
    (hFuture : S.IsFutureVecC2 (P.σ P.u₀) (ell P.u₀)) :
    nullExpansion S P.σ ell P.u₀ P.frame < 0 := by
  rcases P.toC2SelectedFutureNullPair.covers_future_null_normals hdim
      (gBase_ell_tan S hNormal) (gBase_ell_ell S hNormal) hFuture with
      ⟨a, ha, hvalue⟩ | ⟨a, ha, hvalue⟩
  · rw [nullExpansion_eq_mul_of_value_eq_smul S P.plus_normal hNormal hvalue P.frame]
    exact mul_neg_of_pos_of_neg ha P.plus_contracting
  · rw [nullExpansion_eq_mul_of_value_eq_smul S P.minus_normal hNormal hvalue P.frame]
    exact mul_neg_of_pos_of_neg ha P.minus_contracting

end LorentzSpacetimeC2
end SingularityLab.Geometry
