import SingularityLab.Geometry.NullScreenQuotient

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.NullScreenQuotient
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section ActualC2
variable (M : LorentzMetricC2 E) (x k : E) (hx : x ∈ M.U)

/-- The actual constructed Riemann operator restricted to k-perp. -/
def tidalOnPerp : Perp (M.g x) k →ₗ[ℝ] Perp (M.g x) k where
  toFun v := ⟨M.riemOp x k k (v : E), M.g_riem_tangent hx (v : E) k⟩
  map_add' v w := by apply Subtype.ext; exact (M.riemOp x k k).map_add _ _
  map_smul' c v := by apply Subtype.ext; exact (M.riemOp x k k).map_smul _ _

theorem tidalOnPerp_zero_on_ray {v : Perp (M.g x) k}
    (hv : v ∈ Ray (M.g x) k) : tidalOnPerp M x k hx v = 0 := by
  obtain ⟨c, hc⟩ := (mem_ray_iff (M.g x) k v).mp hv
  apply Subtype.ext
  change M.riemOp x k k (v : E) = 0
  rw [← hc, map_smul]
  simp [LorentzMetricC2.riemOp_apply, M.riem_self]

/-- Actual quotient endomorphism, with descent proved from the constructed Riemann. -/
def tidalOnScreen : Screen (M.g x) k →ₗ[ℝ] Screen (M.g x) k :=
  (Ray (M.g x) k).mapQ (Ray (M.g x) k) (tidalOnPerp M x k hx) (by
    intro v hv
    change tidalOnPerp M x k hx v ∈ Ray (M.g x) k
    rw [tidalOnPerp_zero_on_ray M x k hx hv]
    exact Submodule.zero_mem _)

@[simp] theorem tidalOnScreen_mk (v : Perp (M.g x) k) :
    tidalOnScreen M x k hx (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (tidalOnPerp M x k hx v) := rfl

theorem quotient_tidal_pairing (v w : Perp (M.g x) k) :
    quotientForm (M.g x) k (M.isSymmForm_g hx) (Submodule.Quotient.mk w)
      (tidalOnScreen M x k hx (Submodule.Quotient.mk v)) =
      M.g x (w : E) (M.riem x (v : E) k k) := rfl

/-- In particular this gives the actual K_ij on the actual screen basis. -/
theorem coordinate_tidal_mk (e : Fin 2 → E)
    (hke : ∀ i, M.g x k (e i) = 0) (v : Perp (M.g x) k) (i : Fin 2) :
    coordinateLift (M.g x) k e (M.isSymmForm_g hx) hke
      (tidalOnScreen M x k hx (Submodule.Quotient.mk v)) i =
      M.g x (e i) (M.riem x (v : E) k k) := rfl

include hx in
/-- Actual Lorentz signature and nonzero nullness supply the frame, rather than a provider. -/
theorem actualScreen_nonempty_equiv (hk : M.g x k k = 0) (hk0 : k ≠ 0)
    (hdim : Module.finrank ℝ E = 4) :
    Nonempty (Screen (M.g x) k ≃ₗ[ℝ] (Fin 2 → ℝ)) := by
  obtain ⟨l, e, hl, hkl, hke, hle, hee⟩ :=
    FormAlg.exists_null_frame (M.lorentz x hx) hk hk0 hdim
  exact ⟨screenEquiv (M.g x) k e l (M.isSymmForm_g hx)
    hk hl hkl hke hle hee hdim⟩

end ActualC2
end SingularityLab.Geometry.NullScreenQuotient
