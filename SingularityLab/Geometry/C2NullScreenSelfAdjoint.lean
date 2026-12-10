import SingularityLab.Geometry.C2NullScreenOperator
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.NullScreenQuotient
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- True self-adjointness B(Aq,r)=B(q,Ar), not just symmetry of a chosen K. -/
theorem tidalOnScreen_selfAdjoint (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U) :
    (quotientForm (M.g x) k (M.isSymmForm_g hx)).IsSelfAdjoint
      (tidalOnScreen M x k hx) := by
  intro q r
  refine Submodule.Quotient.induction_on (Ray (M.g x) k) q ?_
  intro v
  refine Submodule.Quotient.induction_on (Ray (M.g x) k) r ?_
  intro w
  change M.g x (M.riem x (v : E) k k) (w : E) =
    M.g x (v : E) (M.riem x (w : E) k k)
  rw [M.symm hx (M.riem x (v : E) k k) (w : E)]
  exact M.tidal_form_symm hx (w : E) (v : E) k

section Coordinates
variable (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E) (e : Fin 2 → E) (l : E)
variable (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
variable (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
variable (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
variable (hdim : Module.finrank ℝ E = 4)

/-- The actual class of e_j has the standard coordinate vector, with no frame provider. -/
theorem screenEquiv_screenVector (j : Fin 2) :
    screenEquiv b k e l hs hk hl hkl hke hle hee hdim
      (Submodule.Quotient.mk (⟨e j, hke j⟩ : Perp b k)) = Pi.single j 1 := by
  ext i
  rw [screenEquiv_mk]
  simpa [Pi.single_apply, eq_comm] using hee i j

theorem screenEquiv_symm_basisFun (j : Fin 2) :
    (screenEquiv b k e l hs hk hl hkl hke hle hee hdim).symm
      (Pi.basisFun ℝ (Fin 2) j) =
      Submodule.Quotient.mk (⟨e j, hke j⟩ : Perp b k) := by
  apply (screenEquiv b k e l hs hk hl hkl hke hle hee hdim).injective
  rw [LinearEquiv.apply_symm_apply,
    screenEquiv_screenVector b k e l hs hk hl hkl hke hle hee hdim]
  exact Pi.basisFun_apply ℝ (Fin 2) j

end Coordinates

/-- In the genuine Fin2 coordinates the matrix is exactly actual g(e_i,R(e_j,k)k). -/
theorem tidalOnScreen_coordinate_matrix (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)
    (e : Fin 2 → E) (l : E)
    (hk : M.g x k k = 0) (hl : M.g x l l = 0) (hkl : M.g x k l = -1)
    (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) :
    let Ψ := screenEquiv (M.g x) k e l (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (Ψ.conj (tidalOnScreen M x k hx)) =
      (fun i j => M.g x (e i) (M.riem x (e j) k k)) := by
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearEquiv.conj_apply_apply,
    screenEquiv_symm_basisFun (M.g x) k e l (M.isSymmForm_g hx)
      hk hl hkl hke hle hee hdim]
  rw [tidalOnScreen_mk, screenEquiv_mk]
  rfl

end SingularityLab.Geometry.NullScreenQuotient
