import SingularityLab.Geometry.C2NullScreenSelfAdjoint

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.NullScreenQuotient
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A frame is only intermediate actual algebra, and the quotient operator remains actual R. -/
theorem trace_tidalOnScreen_of_frame (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)
    (e : Fin 2 → E) (l : E)
    (hk : M.g x k k = 0) (hl : M.g x l l = 0) (hkl : M.g x k l = -1)
    (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) :
    LinearMap.trace ℝ (Screen (M.g x) k) (tidalOnScreen M x k hx) = M.ricci x k k := by
  let Ψ := screenEquiv (M.g x) k e l (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim
  have hmat := tidalOnScreen_coordinate_matrix M x k hx e l hk hl hkl hke hle hee hdim
  change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
    (Ψ.conj (tidalOnScreen M x k hx)) = _ at hmat
  calc
    LinearMap.trace ℝ (Screen (M.g x) k) (tidalOnScreen M x k hx) =
        LinearMap.trace ℝ (Fin 2 → ℝ) (Ψ.conj (tidalOnScreen M x k hx)) :=
      (LinearMap.trace_conj' (tidalOnScreen M x k hx) Ψ).symm
    _ = Matrix.trace (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2))
        (Pi.basisFun ℝ (Fin 2)) (Ψ.conj (tidalOnScreen M x k hx))) :=
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)) _
    _ = Matrix.trace (fun i j : Fin 2 => M.g x (e i) (M.riem x (e j) k k)) :=
      congrArg Matrix.trace hmat
    _ = ∑ i : Fin 2, M.g x (e i) (M.riem x (e i) k k) := rfl
    _ = M.ricci x k k :=
      (M.ricci_null hx hk hl hkl hke hle hee (by simpa using hdim)).symm

/-- No external null frame in the public actual trace theorem. -/
theorem trace_tidalOnScreen (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)
    (hk : M.g x k k = 0) (hk0 : k ≠ 0) (hdim : Module.finrank ℝ E = 4) :
    LinearMap.trace ℝ (Screen (M.g x) k) (tidalOnScreen M x k hx) = M.ricci x k k := by
  obtain ⟨l, e, hl, hkl, hke, hle, hee⟩ :=
    FormAlg.exists_null_frame (d := 2) (M.lorentz x hx) hk hk0 (by simpa using hdim)
  exact trace_tidalOnScreen_of_frame M x k hx e l hk hl hkl hke hle hee hdim

/-- A real positive screen and its actual self-adjoint curvature endomorphism/trace. -/
theorem actual_screen_operator_spec (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)
    (hk : M.g x k k = 0) (hk0 : k ≠ 0) (hdim : Module.finrank ℝ E = 4) :
    (quotientForm (M.g x) k (M.isSymmForm_g hx)).toQuadraticMap.PosDef ∧
    (quotientForm (M.g x) k (M.isSymmForm_g hx)).IsSelfAdjoint (tidalOnScreen M x k hx) ∧
    LinearMap.trace ℝ (Screen (M.g x) k) (tidalOnScreen M x k hx) = M.ricci x k k :=
  ⟨quotientForm_posDef (M.g x) k (M.lorentz x hx) hk hk0,
    tidalOnScreen_selfAdjoint M x k hx, trace_tidalOnScreen M x k hx hk hk0 hdim⟩

end SingularityLab.Geometry.NullScreenQuotient
