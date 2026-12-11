import SingularityLab.Geometry.C2AlongFrame
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.QuadraticForm.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.NullScreenQuotient
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual kernel of the real metric covector b(k,-). -/
def Perp (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E) : Submodule ℝ E :=
  LinearMap.ker (b k).toLinearMap

/-- The actual ambient span(k), restricted to k-perp, not a free subspace field. -/
def Ray (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E) : Submodule ℝ (Perp b k) :=
  (Submodule.span ℝ ({k} : Set E)).submoduleOf (Perp b k)

abbrev Screen (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E) := (Perp b k) ⧸ Ray b k

variable (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E)

theorem span_le_perp (hk : b k k = 0) :
    Submodule.span ℝ ({k} : Set E) ≤ Perp b k := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact hk

/-- Neither a null proof nor a frame is hidden in the quotient type. -/
theorem mem_ray_iff (v : Perp b k) :
    v ∈ Ray b k ↔ ∃ c : ℝ, c • k = (v : E) := by
  change (v : E) ∈ Submodule.span ℝ ({k} : Set E) ↔ _
  exact Submodule.mem_span_singleton

def coordinates (e : Fin 2 → E) : Perp b k →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun i => ((b (e i)).toLinearMap).comp (Perp b k).subtype

theorem ray_le_ker_coordinates (e : Fin 2 → E) (hs : IsSymmForm b)
    (hke : ∀ i, b k (e i) = 0) : Ray b k ≤ LinearMap.ker (coordinates b k e) := by
  intro v hv
  obtain ⟨c, hc⟩ := (mem_ray_iff b k v).mp hv
  change coordinates b k e v = 0
  ext i
  change b (e i) (v : E) = 0
  rw [← hc, map_smul, hs (e i) k, hke i]
  simp

def coordinateLift (e : Fin 2 → E) (hs : IsSymmForm b)
    (hke : ∀ i, b k (e i) = 0) : Screen b k →ₗ[ℝ] (Fin 2 → ℝ) :=
  (Ray b k).liftQ (coordinates b k e) (ray_le_ker_coordinates b k e hs hke)

@[simp] theorem coordinateLift_mk (e : Fin 2 → E) (hs : IsSymmForm b)
    (hke : ∀ i, b k (e i) = 0) (v : Perp b k) (i : Fin 2) :
    coordinateLift b k e hs hke (Submodule.Quotient.mk v) i = b (e i) (v : E) := rfl

/-- Full null-frame algebra identifies exactly the kernel; no quotient assertion input. -/
theorem coordinates_ker (e : Fin 2 → E) (l : E) (hs : IsSymmForm b)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) :
    LinearMap.ker (coordinates b k e) = Ray b k := by
  apply le_antisymm
  · intro v hv
    have hz : ∀ i, b (e i) (v : E) = 0 := fun i => congrFun hv i
    have he := FormAlg.null_expand hs hk hl hkl hke hle hee hdim v.property
    apply (mem_ray_iff b k v).mpr
    refine ⟨-b l (v : E), ?_⟩
    simpa only [hz, zero_smul, Finset.sum_const_zero, add_zero] using he.symm
  · exact ray_le_ker_coordinates b k e hs hke

theorem coordinates_surjective (e : Fin 2 → E)
    (hke : ∀ i, b k (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    Function.Surjective (coordinates b k e) := by
  intro c
  have hp : b k (∑ i, c i • e i) = 0 := by simp [map_sum, map_smul, hke]
  refine ⟨⟨∑ i, c i • e i, hp⟩, ?_⟩
  ext j
  change b (e j) (∑ i, c i • e i) = c j
  fin_cases j <;> simp [map_sum, map_smul, hee]

theorem coordinateLift_injective (e : Fin 2 → E) (l : E) (hs : IsSymmForm b)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) :
    Function.Injective (coordinateLift b k e hs hke) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot (Ray b k) (coordinates b k e)
    (ray_le_ker_coordinates b k e hs hke)
    (coordinates_ker b k e l hs hk hl hkl hke hle hee hdim).le

theorem coordinateLift_surjective (e : Fin 2 → E) (hs : IsSymmForm b)
    (hke : ∀ i, b k (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    Function.Surjective (coordinateLift b k e hs hke) := by
  intro c
  obtain ⟨v, hv⟩ := coordinates_surjective b k e hke hee c
  exact ⟨Submodule.Quotient.mk v, hv⟩

/-- Actual quotient coordinates, with injectivity and surjectivity proved for the lift. -/
def screenEquiv (e : Fin 2 → E) (l : E) (hs : IsSymmForm b)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) : Screen b k ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.ofBijective (coordinateLift b k e hs hke)
    ⟨coordinateLift_injective b k e l hs hk hl hkl hke hle hee hdim,
      coordinateLift_surjective b k e hs hke hee⟩

@[simp] theorem screenEquiv_mk (e : Fin 2 → E) (l : E) (hs : IsSymmForm b)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) (v : Perp b k) (i : Fin 2) :
    screenEquiv b k e l hs hk hl hkl hke hle hee hdim (Submodule.Quotient.mk v) i =
      b (e i) (v : E) := rfl

/-- Restrict the actual continuous bilinear form, retaining both metric slots. -/
def restrictedForm : LinearMap.BilinForm ℝ (Perp b k) :=
  LinearMap.mk₂ ℝ (fun v w : Perp b k => b (v : E) (w : E))
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

theorem ray_le_ker_form : Ray b k ≤ LinearMap.ker (restrictedForm b k) := by
  intro v hv
  obtain ⟨c, hc⟩ := (mem_ray_iff b k v).mp hv
  change restrictedForm b k v = 0
  ext w
  change b (v : E) (w : E) = 0
  have hw : b k (w : E) = 0 := w.property
  rw [← hc, map_smul]
  change c * b k (w : E) = 0
  rw [hw, mul_zero]

theorem ray_le_ker_form_flip (hs : IsSymmForm b) :
    Ray b k ≤ LinearMap.ker (restrictedForm b k).flip := by
  intro v hv
  obtain ⟨c, hc⟩ := (mem_ray_iff b k v).mp hv
  change (restrictedForm b k).flip v = 0
  ext w
  change b (w : E) (v : E) = 0
  have hw : b k (w : E) = 0 := w.property
  rw [← hc, map_smul, hs (w : E) k]
  change c * b k (w : E) = 0
  rw [hw, mul_zero]

/-- A genuine quotient form produced by liftQ2, not supplied as a field. -/
def quotientForm (hs : IsSymmForm b) : LinearMap.BilinForm ℝ (Screen b k) :=
  (restrictedForm b k).liftQ₂ (Ray b k) (Ray b k)
    (ray_le_ker_form b k) (ray_le_ker_form_flip b k hs)

@[simp] theorem quotientForm_mk (hs : IsSymmForm b) (v w : Perp b k) :
    quotientForm b k hs (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      b (v : E) (w : E) := rfl

theorem quotientForm_posDef (hb : IsLorentzian b) (hk : b k k = 0) (hk0 : k ≠ 0) :
    (quotientForm b k hb.1).toQuadraticMap.PosDef := by
  intro q
  refine Submodule.Quotient.induction_on (Ray b k) q ?_
  intro v hv
  change 0 < b (v : E) (v : E)
  apply hb.pos_of_perp_null_not_mem hk hk0 v.property
  intro c hc
  apply hv
  apply (Submodule.Quotient.mk_eq_zero (p := Ray b k)).mpr
  exact (mem_ray_iff b k v).mpr ⟨c, hc.symm⟩

/-- Frame coordinates realize the induced metric as the ordinary Euclidean dot product. -/
theorem pairing_eq_coordinates (e : Fin 2 → E) (l : E) (hs : IsSymmForm b)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) (v w : Perp b k) :
    quotientForm b k hs (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      coordinates b k e v ⬝ᵥ coordinates b k e w := by
  change b (v : E) (w : E) = ∑ i, b (e i) (v : E) * b (e i) (w : E)
  have hw : b k (w : E) = 0 := w.property
  conv_lhs => rw [FormAlg.null_expand hs hk hl hkl hke hle hee hdim v.property]
  simp [map_add, map_sum, map_smul, hw]

end SingularityLab.Geometry.NullScreenQuotient
