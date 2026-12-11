import SingularityLab.Geometry.SG31Spec
import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.Geometry.SG30Scale

/-!
# SG-31 §1: genericity algebra of the actual `C²` curvature

`tidalFormC2`/`genTensorC2` are the SG-31 C1 constructions over `LorentzMetricC2`; the algebra below
(linearity, symmetry, scaling, the transverse characterisation `isGenericVecC2_iff`, the frame
criteria and the tidal-matrix bridge `tidalA_eq_tidalFormC2`) is proved from the actual `C²`
curvature identities of `C2AlongLocal` (`riem_antisymm`, `riem_self`, `g_riem_antisymm`,
`riem_pair`, `g_riem_tangent`, `riem_sum`) and the frame algebra of `LorentzFrameAlg`.  The
quadratic scaling of `ricci`/`ricA` under `γ(c s)` is proved here as well.  Closes `GenericTidalIff`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

theorem tidalFormC2_add_left (T a a' b : E) :
    tidalFormC2 M x T (a + a') b = tidalFormC2 M x T a b + tidalFormC2 M x T a' b := by
  have h := (M.riemOp x T T).map_add a a'
  simp only [riemOp_apply] at h
  simp only [tidalFormC2, h, map_add, add_apply]

theorem tidalFormC2_smul_left (T a b : E) (c : ℝ) :
    tidalFormC2 M x T (c • a) b = c * tidalFormC2 M x T a b := by
  have h := (M.riemOp x T T).map_smul c a
  simp only [riemOp_apply] at h
  simp only [tidalFormC2, h, map_smul, smul_apply, smul_eq_mul]

theorem tidalFormC2_sub_left (T a a' b : E) :
    tidalFormC2 M x T (a - a') b = tidalFormC2 M x T a b - tidalFormC2 M x T a' b := by
  have := tidalFormC2_add_left M (x := x) T (a - a') a' b
  rw [sub_add_cancel] at this; linarith

theorem tidalFormC2_add_right (T a b b' : E) :
    tidalFormC2 M x T a (b + b') = tidalFormC2 M x T a b + tidalFormC2 M x T a b' := by
  simp only [tidalFormC2, map_add]

theorem tidalFormC2_smul_right (T a b : E) (c : ℝ) :
    tidalFormC2 M x T a (c • b) = c * tidalFormC2 M x T a b := by
  simp only [tidalFormC2, map_smul, smul_eq_mul]

theorem tidalFormC2_sub_right (T a b b' : E) :
    tidalFormC2 M x T a (b - b') = tidalFormC2 M x T a b - tidalFormC2 M x T a b' := by
  simp only [tidalFormC2, map_sub]

theorem tidalFormC2_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) (T b : E) :
    tidalFormC2 M x T (∑ i ∈ s, c i • v i) b = ∑ i ∈ s, c i * tidalFormC2 M x T (v i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := tidalFormC2_smul_left M (x := x) T 0 b 0
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, tidalFormC2_add_left, tidalFormC2_smul_left, ih]

theorem tidalFormC2_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) (T a : E) :
    tidalFormC2 M x T a (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * tidalFormC2 M x T a (v i) := by
  simp only [tidalFormC2, map_sum, map_smul, smul_eq_mul]

/-- `ρ_T(T, ·) = 0`. -/
theorem tidalFormC2_self_left (T b : E) : tidalFormC2 M x T T b = 0 := by
  simp [tidalFormC2, M.riem_self]

/-- `ρ_T(·, T) = 0`. -/
theorem tidalFormC2_self_right (hx : x ∈ M.U) (T a : E) : tidalFormC2 M x T a T = 0 := by
  rw [tidalFormC2, M.symm hx]; exact M.g_riem_tangent hx a T

/-- `ρ_T` is symmetric. -/
theorem tidalFormC2_symm (hx : x ∈ M.U) (T a b : E) :
    tidalFormC2 M x T a b = tidalFormC2 M x T b a := by
  simp only [tidalFormC2]
  rw [M.symm hx, M.tidal_form_symm hx b a T, M.symm hx]

/-- Scaling of the tidal form in the tangent slot. -/
theorem tidalFormC2_smul_tangent (T a b : E) (k : ℝ) :
    tidalFormC2 M x (k • T) a b = k ^ 2 * tidalFormC2 M x T a b := by
  simp only [tidalFormC2, LorentzSpacetimeC2.riem_smul_smul M x a T T k, map_smul, smul_apply,
    smul_eq_mul]
  ring

/-- Scaling the tangent: `genTensorC2_{kT} = k⁴ genTensorC2_T`. -/
theorem genTensorC2_smul (T a b c d : E) (k : ℝ) :
    genTensorC2 M x (k • T) a b c d = k ^ 4 * genTensorC2 M x T a b c d := by
  simp only [genTensorC2, tidalFormC2_smul_tangent, map_smul, smul_apply, smul_eq_mul]
  ring

theorem isGenericVecC2_smul {T : E} {k : ℝ} (hk : k ≠ 0) :
    IsGenericVecC2 M x (k • T) ↔ IsGenericVecC2 M x T := by
  simp only [IsGenericVecC2, genTensorC2_smul]
  constructor
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, fun h0 => h (by rw [h0, mul_zero])⟩
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, mul_ne_zero (pow_ne_zero 4 hk) h⟩

theorem exists_g_eq_one (hx : x ∈ M.U) {T : E} (hT : T ≠ 0) : ∃ a, M.g x T a = 1 := by
  by_contra h
  push Not at h
  apply hT
  refine (M.lorentz x hx).eq_zero_of_forall fun w => ?_
  by_contra hw
  apply h ((M.g x T w)⁻¹ • w)
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]

/-- **Genericity is the non-vanishing of the transverse tidal form** (actual `C²` curvature). -/
theorem isGenericVecC2_iff (hx : x ∈ M.U) {T : E} (hT : T ≠ 0) :
    IsGenericVecC2 M x T ↔
      ∃ v w, M.g x T v = 0 ∧ M.g x T w = 0 ∧ tidalFormC2 M x T v w ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := M.exists_g_eq_one hx hT
  constructor
  · rintro ⟨a, b, c, d, hne⟩
    by_contra hno
    push Not at hno
    apply hne
    have hdec : ∀ y z, tidalFormC2 M x T y z = M.g x T z * tidalFormC2 M x T y a₀ +
        M.g x T y * tidalFormC2 M x T a₀ z - M.g x T y * M.g x T z * tidalFormC2 M x T a₀ a₀ := by
      intro y z
      set y' := y - M.g x T y • a₀
      set z' := z - M.g x T z • a₀
      have hy' : M.g x T y' = 0 := by simp [y', ha₀]
      have hz' : M.g x T z' = 0 := by simp [z', ha₀]
      have h0 := hno y' z' hy' hz'
      have ey : y = y' + M.g x T y • a₀ := by simp [y']
      have ez : z = z' + M.g x T z • a₀ := by simp [z']
      have e1 : tidalFormC2 M x T y z = tidalFormC2 M x T y' z' +
          M.g x T z * tidalFormC2 M x T y' a₀ + M.g x T y * tidalFormC2 M x T a₀ z' +
          M.g x T y * M.g x T z * tidalFormC2 M x T a₀ a₀ := by
        conv_lhs => rw [ey, ez]
        rw [tidalFormC2_add_left, tidalFormC2_add_right, tidalFormC2_add_right,
          tidalFormC2_smul_left, tidalFormC2_smul_left, tidalFormC2_smul_right,
          tidalFormC2_smul_right]
        ring
      have e2 : tidalFormC2 M x T y' a₀ = tidalFormC2 M x T y a₀ -
          M.g x T y * tidalFormC2 M x T a₀ a₀ := by
        simp only [y', tidalFormC2_sub_left, tidalFormC2_smul_left]
      have e3 : tidalFormC2 M x T a₀ z' = tidalFormC2 M x T a₀ z -
          M.g x T z * tidalFormC2 M x T a₀ a₀ := by
        simp only [z', tidalFormC2_sub_right, tidalFormC2_smul_right]
      rw [e1, h0, e2, e3]
      ring
    simp only [genTensorC2]
    rw [hdec b c, hdec a c, hdec b d, hdec a d]
    ring
  · rintro ⟨v, w, hv, hw, hne⟩
    refine ⟨a₀, v, w, a₀, ?_⟩
    simp only [genTensorC2, ha₀, hv, hw]
    simpa using hne

/-- In a timelike orthonormal frame, genericity is equivalent to a non-zero tidal entry. -/
theorem isGenericVecC2_iff_timelike {d : ℕ} (hx : x ∈ M.U) {T : E} {e : Fin d → E}
    (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) :
    IsGenericVecC2 M x T ↔ ∃ i j, tidalFormC2 M x T (e i) (e j) ≠ 0 := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  rw [M.isGenericVecC2_iff hx hT0]
  constructor
  · rintro ⟨v, w, hv, hw, hne⟩
    by_contra hno
    push Not at hno
    apply hne
    rw [FormAlg.timelike_expand (M.isSymmForm_g hx) hT hTe hee hdim hv,
      FormAlg.timelike_expand (M.isSymmForm_g hx) hT hTe hee hdim hw, tidalFormC2_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tidalFormC2_sum_right, Finset.sum_eq_zero fun j _ => by rw [hno i j, mul_zero], mul_zero]
  · rintro ⟨i, j, hij⟩
    exact ⟨e i, e j, hTe i, hTe j, hij⟩

/-- In a null frame `(k, l, e)`, genericity is equivalent to a non-zero screen tidal entry. -/
theorem isGenericVecC2_iff_null {d : ℕ} (hx : x ∈ M.U) {k l : E} {e : Fin d → E}
    (hk : M.g x k k = 0) (hl : M.g x l l = 0) (hkl : M.g x k l = -1)
    (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) :
    IsGenericVecC2 M x k ↔ ∃ i j, tidalFormC2 M x k (e i) (e j) ≠ 0 := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkl
  rw [M.isGenericVecC2_iff hx hk0]
  constructor
  · rintro ⟨v, w, hv, hw, hne⟩
    by_contra hno
    push Not at hno
    apply hne
    rw [FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hv,
      FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hw,
      tidalFormC2_add_left, tidalFormC2_smul_left, tidalFormC2_self_left, mul_zero, zero_add,
      tidalFormC2_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tidalFormC2_add_right, tidalFormC2_smul_right, tidalFormC2_self_right M hx, mul_zero,
      zero_add, tidalFormC2_sum_right,
      Finset.sum_eq_zero fun j _ => by rw [hno i j, mul_zero], mul_zero]
  · rintro ⟨i, j, hij⟩
    exact ⟨e i, e j, hke i, hke j, hij⟩

/-- The actual `C²` Ricci form is quadratic. -/
theorem ricci_smul_smul (x v : E) (k : ℝ) :
    M.ricci x (k • v) (k • v) = k ^ 2 * M.ricci x v v := by
  have h : M.riemOp x (k • v) (k • v) = (k * k) • M.riemOp x v v := by
    ext u
    simp only [riemOp_apply, LinearMap.smul_apply]
    exact LorentzSpacetimeC2.riem_smul_smul M x u v v k
  simp only [LorentzMetricC2.ricci, h, map_smul, smul_eq_mul]
  ring

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

theorem isGenericAtC2_smul {x : X} {v : E} {k : ℝ} (hk : k ≠ 0) :
    IsGenericAtC2 S x (k • v) ↔ IsGenericAtC2 S x v :=
  (S.met x).isGenericVecC2_smul hk

/-- The tidal matrix entries are the tidal form on the frame (same `C²` curvature). -/
theorem tidalA_eq_tidalFormC2 {γ : ℝ → X} {e : Fin d → ℝ → E} (t : ℝ) (i j : Fin d) :
    S.tidalA γ e t i j =
      tidalFormC2 (S.met (γ t)) (chartAt E (γ t) (γ t)) (vel γ t) (e j t) (e i t) := by
  simp only [tidalA, gA, riemA, tidalFormC2]
  exact (S.met (γ t)).symm (S.met_mem_U (γ t)) _ _

/-- **Genericity ⟺ `K ≠ 0`** along a timelike frame. -/
theorem isGenericAtC2_iff_tidalA_timelike {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) {t : ℝ}
    (ht : t ∈ I) : IsGenericAtC2 S (γ t) (vel γ t) ↔ S.tidalA γ e t ≠ 0 := by
  rw [IsGenericAtC2, (S.met (γ t)).isGenericVecC2_iff_timelike (S.met_mem_U (γ t))
    (e := fun i => e i t) (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht) hdim]
  constructor
  · rintro ⟨i, j, hij⟩ h0
    apply hij
    have := congrFun (congrFun h0 j) i
    rwa [tidalA_eq_tidalFormC2] at this
  · intro hK
    by_contra hno
    push Not at hno
    apply hK
    ext j i
    rw [tidalA_eq_tidalFormC2, hno i j]
    rfl

/-- **Genericity ⟺ `K ≠ 0`** along a null (screen) frame. -/
theorem isGenericAtC2_iff_tidalA_null {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ}
    (ht : t ∈ I) : IsGenericAtC2 S (γ t) (vel γ t) ↔ S.tidalA γ e t ≠ 0 := by
  rw [IsGenericAtC2, (S.met (γ t)).isGenericVecC2_iff_null (S.met_mem_U (γ t))
    (e := fun i => e i t) (hF.null t ht) (hF.null_l t ht) (hF.cross t ht) (hF.perp_k t ht)
    (hF.perp_l t ht) (hF.orthonormal t ht) hdim]
  constructor
  · rintro ⟨i, j, hij⟩ h0
    apply hij
    have := congrFun (congrFun h0 j) i
    rwa [tidalA_eq_tidalFormC2] at this
  · intro hK
    by_contra hno
    push Not at hno
    apply hK
    ext j i
    rw [tidalA_eq_tidalFormC2, hno i j]
    rfl

/-- Bilinearity of `gA` over a finite combination on the right. -/
theorem gA_sum_right {ι : Type*} (γ : ℝ → X) (W : ℝ → E) (s : Finset ι) (c : ι → ℝ)
    (V : ι → ℝ → E) (t : ℝ) :
    S.gA γ W (fun τ => ∑ j ∈ s, c j • V j τ) t = ∑ j ∈ s, c j * S.gA γ W (V j) t := by
  simp only [gA, map_sum, map_smul, smul_eq_mul]

/-- Bilinearity of `gA` over a finite combination on the left. -/
theorem gA_sum_left {ι : Type*} (γ : ℝ → X) (W : ℝ → E) (s : Finset ι) (c : ι → ℝ)
    (V : ι → ℝ → E) (t : ℝ) :
    S.gA γ (fun τ => ∑ j ∈ s, c j • V j τ) W t = ∑ j ∈ s, c j * S.gA γ (V j) W t := by
  simp only [gA, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-- `Ric(γ',γ')` along `γ(c s)` is `c² Ric(γ',γ')(c s)`. -/
theorem ricA_comp_mul (γ : ℝ → X) (c t : ℝ) :
    S.ricA (fun s => γ (c * s)) t = c ^ 2 * S.ricA γ (c * t) := by
  have hvel : vel (E := E) (fun s => γ (c * s)) t = c • vel (E := E) γ (c * t) := by
    have h := vel_comp_affine_local (E := E) (X := X) γ c 0 t
    simpa using h
  show (S.met (γ (c * t))).ricci (chartAt E (γ (c * t)) (γ (c * t)))
      (vel (fun s => γ (c * s)) t) (vel (fun s => γ (c * s)) t) = c ^ 2 * S.ricA γ (c * t)
  rw [hvel, LorentzMetricC2.ricci_smul_smul]
  rfl

/-- `GenericTidalIff` (both branches). -/
theorem genericTidalIff : GenericTidalIff S :=
  ⟨fun _ hdim _ _ _ _ hF ht => S.isGenericAtC2_iff_tidalA_timelike hF hdim ht,
    fun _ hdim _ _ _ _ _ hF ht => S.isGenericAtC2_iff_tidalA_null hF hdim ht⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
