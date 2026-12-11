import SingularityLab.Geometry.Jacobi
import SingularityLab.MatrixODE.Riccati

/-!
# SG-02 B: parallel frames, the tidal matrix and the Jacobi matrix equation

Pointwise algebra (`dual_*`): if `b, b' : Fin (m+1) → E` satisfy `g(b' a, b c) = δ_ac` and
`dim E = m+1`, then `b` is a basis, `v = Σ g(b' a, v) b a` and
`tr f = Σ g(b' a, f (b a))`.  Timelike frames `(T, e)` use `b' = (−T, e)`; null frames
`(k, l, e)` with `g(k,l) = −1` use `b' = (−l, −k, e)`.

Along a geodesic with a parallel frame `e`:

* `tidal γ e t i j = g(e_i, R(e_j, γ') γ')` — the **actual** curvature matrix (full `K`, Weyl
  part included), symmetric by the pair symmetry of `R` (`tidal_symm`);
* `trace_tidal_timelike`: `tr K = Ric(T,T)` for a unit timelike `T` and orthonormal `e ⊥ T`
  (`d = dim − 1`); `trace_tidal_null`: `tr K = Ric(k,k)` for the screen of a null frame
  (`d = dim − 2`);
* `jacobiMat`, `jacobiMat'`: `A_{ij} = g(e_i, J_j)`, `P_{ij} = g(e_i, D_t J_j)`;
  `jacobi_matrix_timelike` / `jacobi_matrix_null`: for genuine Jacobi fields orthogonal to the
  tangent, `A' = P`, `P' = −K A` (entrywise genuine derivatives).
* `jacobi_perp`: `g(γ', J)` and `g(γ', D_t J)` vanish identically if they vanish at one time.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section DualFrame

variable {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}

theorem dual_linearIndependent (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h := congrArg (B (b' a)) hc
  simp only [map_sum, map_smul, smul_eq_mul, hdual, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  exact h

/-- The basis given by a frame with a dual frame. -/
noncomputable def dualBasis (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) : Module.Basis (Fin (m + 1)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank (dual_linearIndependent hdual) (by simp [hdim])

theorem dualBasis_apply (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (a : Fin (m + 1)) : dualBasis hdual hdim a = b a := by
  simp [dualBasis]

theorem dual_repr (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) (a : Fin (m + 1)) :
    (dualBasis hdual hdim).repr v a = B (b' a) v := by
  conv_rhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, dualBasis_apply, hdual, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Expansion in a frame with dual frame. -/
theorem dual_expand (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (v : E) : v = ∑ a, B (b' a) v • b a := by
  conv_lhs => rw [← (dualBasis hdual hdim).sum_repr v]
  simp only [dual_repr, dualBasis_apply]

/-- Trace in a frame with dual frame. -/
theorem dual_trace (hdual : ∀ a c, B (b' a) (b c) = if a = c then 1 else 0)
    (hdim : Module.finrank ℝ E = m + 1) (f : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E f = ∑ a, B (b' a) (f (b a)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (dualBasis hdual hdim), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [LinearMap.toMatrix_apply, dual_repr, dualBasis_apply]

end DualFrame

namespace LorentzMetric

variable (M : LorentzMetric E) {d : ℕ}

section Pointwise

variable {x T k l : E} {e : Fin d → E}

/-- Duality relations of a timelike orthonormal frame `(T, e)` (dual frame `(−T, e)`). -/
theorem timelike_dual (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0) (hx : x ∈ M.U) :
    ∀ a c : Fin (d + 1), M.g x ((Fin.cons (-T) e : Fin (d + 1) → E) a)
      ((Fin.cons T e : Fin (d + 1) → E) c) = if a = c then 1 else 0 := by
  have hz : ∀ j : Fin d, ((0 : Fin (d + 1)) = j.succ) = False := fun j =>
    eq_false (Fin.succ_ne_zero j).symm
  have hz' : ∀ j : Fin d, (j.succ = (0 : Fin (d + 1))) = False := fun j =>
    eq_false (Fin.succ_ne_zero j)
  intro a c
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
  · simp [hT]
  · simp [hTe, hz]
  · simp [M.symm hx (e i) T, hTe, hz']
  · simp [hee, Fin.succ_inj]

/-- Expansion of a vector orthogonal to a unit timelike `T`. -/
theorem timelike_expand (hx : x ∈ M.U) (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {v : E} (hv : M.g x T v = 0) :
    v = ∑ i, M.g x (e i) v • e i := by
  have h := dual_expand (M.timelike_dual hT hTe hee hx) hdim v
  rw [Fin.sum_univ_succ] at h
  simpa [hv] using h

/-- Expansion of a vector orthogonal to the null `k` of a null frame `(k, l, e)`. -/
theorem null_dual (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0) :
    ∀ a c : Fin (d + 1 + 1),
      M.g x ((Fin.cons (-l) (Fin.cons (-k) e) : Fin (d + 1 + 1) → E) a)
        ((Fin.cons k (Fin.cons l e) : Fin (d + 1 + 1) → E) c) = if a = c then 1 else 0 := by
  have hlk : M.g x l k = -1 := by rw [M.symm hx]; exact hkl
  have h7 : ∀ j : Fin d, ((0 : Fin (d + 1 + 1)) = j.succ.succ) = False := fun j =>
    eq_false (Fin.succ_ne_zero _).symm
  have h8 : ∀ j : Fin d, (j.succ.succ = (0 : Fin (d + 1 + 1))) = False := fun j =>
    eq_false (Fin.succ_ne_zero _)
  have h5 : ∀ j : Fin d, ((1 : Fin (d + 1 + 1)) = j.succ.succ) = False := fun j => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]; exact eq_false (Fin.succ_ne_zero j).symm
  have h6 : ∀ j : Fin d, (j.succ.succ = (1 : Fin (d + 1 + 1))) = False := fun j => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]; exact eq_false (Fin.succ_ne_zero j)
  intro a c
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun c => ?_) c
  · simp [hlk]
  · refine Fin.cases ?_ (fun j => ?_) c
    · simp [hl]
    · simp [hle, h7]
  · refine Fin.cases ?_ (fun i => ?_) a
    · simp [hk]
    · simp [M.symm hx (e i) k, hke, h8]
  · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
    · simp [hkl]
    · simp [hke, h5]
    · simp [M.symm hx (e i) l, hle, h6]
    · simp [hee, Fin.succ_inj]

theorem null_expand (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : M.g x k v = 0) :
    v = -M.g x l v • k + ∑ i, M.g x (e i) v • e i := by
  have h := dual_expand (M.null_dual hx hk hl hkl hke hle hee) hdim v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [hv, neg_smul] using h

/-- `g(T, R(v,T)T) = 0`. -/
theorem g_riem_tangent (hx : x ∈ M.U) (v T : E) : M.g x T (M.riem x v T T) = 0 := by
  have h := M.g_riem_antisymm hx v T T T
  rw [M.symm hx (M.riem x v T T)] at h
  linarith

/-- **`tr K = Ric(T,T)`** for a unit timelike `T` and an orthonormal frame `e` of `T⊥`. -/
theorem ricci_timelike (hx : x ∈ M.U) (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) :
    M.ricci x T T = ∑ i, M.g x (e i) (M.riem x (e i) T T) := by
  rw [ricci, dual_trace (M.timelike_dual hT hTe hee hx) hdim, Fin.sum_univ_succ]
  simp [M.riem_self]

/-- **`tr K = Ric(k,k)`** for the screen `e` of a null frame `(k, l, e)`. -/
theorem ricci_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) :
    M.ricci x k k = ∑ i, M.g x (e i) (M.riem x (e i) k k) := by
  rw [ricci, dual_trace (M.null_dual hx hk hl hkl hke hle hee) hdim, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  simp [M.riem_self, M.g_riem_tangent hx]

/-- The curvature operator `v ↦ R(v,k)k` is well defined on `k⊥ / span k` and lands in `k⊥`. -/
theorem riem_null_well_defined (hx : x ∈ M.U) (v w : E) (c c' : ℝ) :
    M.g x (w + c' • k) (M.riem x (v + c • k) k k) = M.g x w (M.riem x v k k) := by
  have h1 : M.riem x (v + c • k) k k = M.riem x v k k := by
    have := (M.riemOp x k k).map_add v (c • k)
    rw [(M.riemOp x k k).map_smul] at this
    simpa [M.riem_self] using this
  rw [h1]
  simp [map_add, M.g_riem_tangent hx]

end Pointwise

/-- The **tidal matrix** `K_{ij}(t) = g(e_i, R(e_j, γ') γ')` along `γ`. -/
noncomputable def tidal (γ : ℝ → E) (e : Fin d → ℝ → E) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => M.g (γ t) (e i t) (M.riem (γ t) (e j t) (deriv γ t) (deriv γ t))

/-- `K` is symmetric (pair symmetry of the curvature). -/
theorem tidal_symm {γ : ℝ → E} {e : Fin d → ℝ → E} {t : ℝ} (hx : γ t ∈ M.U) :
    (M.tidal γ e t)ᵀ = M.tidal γ e t := by
  ext i j
  simp only [Matrix.transpose_apply, tidal]
  set T := deriv γ t
  have h1 : M.g (γ t) (e j t) (M.riem (γ t) (e i t) T T) = M.Rm (γ t) (e i t) T T (e j t) := by
    simp only [Rm]; rw [M.symm hx]
  have h2 : M.g (γ t) (e i t) (M.riem (γ t) (e j t) T T) = M.Rm (γ t) (e j t) T T (e i t) := by
    simp only [Rm]; rw [M.symm hx]
  rw [h1, h2, M.Rm_pair hx, M.Rm_antisymm₁₂, M.Rm_antisymm₃₄ hx, neg_neg]

/-- Jacobi matrix `A_{ij} = g(e_i, J_j)`. -/
noncomputable def jacobiMat (γ : ℝ → E) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => M.g (γ t) (e i t) (J j t)

/-- `P_{ij} = g(e_i, D_t J_j)`. -/
noncomputable def jacobiMat' (γ : ℝ → E) (e J : Fin d → ℝ → E) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => M.g (γ t) (e i t) (M.covD γ (J j) t)

/-- Timelike parallel orthonormal frame along a geodesic on `S`. -/
structure IsTimelikeFrame (γ : ℝ → E) (e : Fin d → ℝ → E) (S : Set ℝ) : Prop where
  mem_U : ∀ t ∈ S, γ t ∈ M.U
  hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t
  geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t
  parallel : ∀ i, ∀ t ∈ S, HasDerivAt (e i) (-M.Γ (γ t) (deriv γ t) (e i t)) t
  unit : ∀ t ∈ S, M.g (γ t) (deriv γ t) (deriv γ t) = -1
  perp : ∀ t ∈ S, ∀ i, M.g (γ t) (deriv γ t) (e i t) = 0
  orthonormal : ∀ t ∈ S, ∀ i j, M.g (γ t) (e i t) (e j t) = if i = j then 1 else 0

/-- Null parallel frame `(k = γ', l, e)` along a geodesic on `S` (screen `e`). -/
structure IsNullFrame (γ l : ℝ → E) (e : Fin d → ℝ → E) (S : Set ℝ) : Prop where
  mem_U : ∀ t ∈ S, γ t ∈ M.U
  hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t
  geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t
  parallel_l : ∀ t ∈ S, HasDerivAt l (-M.Γ (γ t) (deriv γ t) (l t)) t
  parallel : ∀ i, ∀ t ∈ S, HasDerivAt (e i) (-M.Γ (γ t) (deriv γ t) (e i t)) t
  null : ∀ t ∈ S, M.g (γ t) (deriv γ t) (deriv γ t) = 0
  null_l : ∀ t ∈ S, M.g (γ t) (l t) (l t) = 0
  cross : ∀ t ∈ S, M.g (γ t) (deriv γ t) (l t) = -1
  perp_k : ∀ t ∈ S, ∀ i, M.g (γ t) (deriv γ t) (e i t) = 0
  perp_l : ∀ t ∈ S, ∀ i, M.g (γ t) (l t) (e i t) = 0
  orthonormal : ∀ t ∈ S, ∀ i j, M.g (γ t) (e i t) (e j t) = if i = j then 1 else 0

theorem tidal_trace_timelike {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1) {t : ℝ} (ht : t ∈ S) :
    (M.tidal γ e t).trace = M.ricci (γ t) (deriv γ t) (deriv γ t) := by
  rw [M.ricci_timelike (hF.mem_U t ht) (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht) hdim]
  rfl

theorem tidal_trace_null {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ} (ht : t ∈ S) :
    (M.tidal γ e t).trace = M.ricci (γ t) (deriv γ t) (deriv γ t) := by
  rw [M.ricci_null (hF.mem_U t ht) (hF.null t ht) (hF.null_l t ht) (hF.cross t ht)
    (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim]
  rfl

/-- Derivative of `g(V, W)` along `γ` when `V` is parallel. -/
theorem hasDerivAt_g_parallel {γ V W : ℝ → E} {t : ℝ} (hx : γ t ∈ M.U)
    (hγ : HasDerivAt γ (deriv γ t) t) (hV : HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t)
    (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => M.g (γ s) (V s) (W s)) (M.g (γ t) (V t) (M.covD γ W t)) t := by
  have h := M.hasDerivAt_g_along hx hγ.differentiableAt hV.differentiableAt hW
  rwa [M.covD_eq_zero_of_parallel hV, map_zero, _root_.zero_apply, zero_add] at h

/-- **Jacobi fields orthogonal to the tangent stay orthogonal.** -/
theorem jacobi_perp {γ J : ℝ → E} {S : Set ℝ} (hSo : IsOpen S) (hSc : IsPreconnected S)
    (hx : ∀ t ∈ S, γ t ∈ M.U) (hγ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t)
    (hgeo : ∀ t ∈ S, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t)
    (hJ : M.IsJacobiField γ J S) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (h0 : M.g (γ t₀) (deriv γ t₀) (J t₀) = 0)
    (h1 : M.g (γ t₀) (deriv γ t₀) (M.covD γ J t₀) = 0) :
    ∀ t ∈ S, M.g (γ t) (deriv γ t) (J t) = 0 ∧ M.g (γ t) (deriv γ t) (M.covD γ J t) = 0 := by
  have hd1 : ∀ t ∈ S, HasDerivAt (fun s => M.g (γ s) (deriv γ s) (M.covD γ J s)) 0 t := by
    intro t ht
    have h := M.hasDerivAt_g_parallel (hx t ht) (hγ t ht) (hgeo t ht) (hJ t ht).2.1
    have hJJ : M.covD γ (M.covD γ J) t = -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) :=
      eq_neg_of_add_eq_zero_left (hJ t ht).2.2
    rwa [hJJ, map_neg, M.g_riem_tangent (hx t ht), neg_zero] at h
  have hd0 : ∀ t ∈ S, HasDerivAt (fun s => M.g (γ s) (deriv γ s) (J s))
      (M.g (γ t) (deriv γ t) (M.covD γ J t)) t := fun t ht =>
    M.hasDerivAt_g_parallel (hx t ht) (hγ t ht) (hgeo t ht) (hJ t ht).1
  have hc1 : ∀ t ∈ S, M.g (γ t) (deriv γ t) (M.covD γ J t) = 0 := fun t ht => by
    rw [← h1]
    exact hSo.is_const_of_deriv_eq_zero hSc
      (fun s hs => (hd1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd1 s hs).deriv) ht ht₀
  have hc0 : ∀ t ∈ S, M.g (γ t) (deriv γ t) (J t) = 0 := fun t ht => by
    rw [← h0]
    exact hSo.is_const_of_deriv_eq_zero hSc
      (fun s hs => (hd0 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hd0 s hs).deriv, hc1 s hs]; rfl) ht ht₀
  exact fun t ht => ⟨hc0 t ht, hc1 t ht⟩

/-- `R(Σ c_j v_j, T) T = Σ c_j R(v_j, T) T`. -/
theorem riem_sum (x T : E) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) :
    M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T := by
  have h := map_sum (M.riemOp x T T) (fun j => c j • v j) s
  simp only [riemOp_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := (M.riemOp x T T).map_smul (c j) (v j)
  simp only [riemOp_apply] at h2
  exact h2

/-- Common core of the Jacobi matrix equation: given an expansion of each `J_j`. -/
theorem jacobi_matrix_core {γ : ℝ → E} {e J : Fin d → ℝ → E} {t : ℝ} (hx : γ t ∈ M.U)
    (hγ : HasDerivAt γ (deriv γ t) t)
    (he : ∀ i, HasDerivAt (e i) (-M.Γ (γ t) (deriv γ t) (e i t)) t)
    (hJ : ∀ j, DifferentiableAt ℝ (J j) t ∧ DifferentiableAt ℝ (M.covD γ (J j)) t ∧
      M.covD γ (M.covD γ (J j)) t + M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) = 0)
    (hR : ∀ i j, M.g (γ t) (e i t) (M.riem (γ t) (J j t) (deriv γ t) (deriv γ t)) =
      ∑ k, M.jacobiMat γ e J t k j * M.tidal γ e t i k) :
    MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
      MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t := by
  refine ⟨fun i j => M.hasDerivAt_g_parallel hx hγ (he i) (hJ j).1, fun i j => ?_⟩
  have h := M.hasDerivAt_g_parallel hx hγ (he i) (hJ j).2.1
  have hJJ : M.covD γ (M.covD γ (J j)) t = -M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) :=
    eq_neg_of_add_eq_zero_left (hJ j).2.2
  rw [hJJ, map_neg, hR i j] at h
  refine h.congr_deriv ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Jacobi matrix equation, timelike case**: `A' = P`, `P' = −K A`. -/
theorem jacobi_matrix_timelike {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsTimelikeFrame γ e S) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S)
    (hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0) {t : ℝ} (ht : t ∈ S) :
    MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
      MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t := by
  refine M.jacobi_matrix_core (hF.mem_U t ht) (hF.hasDerivAt_γ t ht)
    (fun i => hF.parallel i t ht) (fun j => hJ j t ht) fun i j => ?_
  have hexp := M.timelike_expand (hF.mem_U t ht) (hF.unit t ht) (hF.perp t ht)
    (hF.orthonormal t ht) hdim (hperp j t ht)
  conv_lhs => rw [hexp, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul, jacobiMat, tidal]

/-- **Jacobi matrix equation, null (screen) case**: `A' = P`, `P' = −K A`; the `k`-component of
`J` (the trivial tangential direction) does not enter. -/
theorem jacobi_matrix_null {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ}
    (hF : M.IsNullFrame γ l e S) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, M.IsJacobiField γ (J j) S)
    (hperp : ∀ j, ∀ t ∈ S, M.g (γ t) (deriv γ t) (J j t) = 0) {t : ℝ} (ht : t ∈ S) :
    MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
      MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t := by
  refine M.jacobi_matrix_core (hF.mem_U t ht) (hF.hasDerivAt_γ t ht)
    (fun i => hF.parallel i t ht) (fun j => hJ j t ht) fun i j => ?_
  have hexp := M.null_expand (hF.mem_U t ht) (hF.null t ht) (hF.null_l t ht) (hF.cross t ht)
    (hF.perp_k t ht) (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hperp j t ht)
  conv_lhs => rw [hexp]
  have hkk : M.riem (γ t) (deriv γ t) (deriv γ t) (deriv γ t) = 0 := M.riem_self _ _
  have hadd := (M.riemOp (γ t) (deriv γ t) (deriv γ t)).map_add
    (-M.g (γ t) (l t) (J j t) • deriv γ t) (∑ k, M.g (γ t) (e k t) (J j t) • e k t)
  simp only [riemOp_apply, map_smul, hkk, smul_zero, zero_add] at hadd
  rw [hadd, M.riem_sum]
  simp only [map_sum, map_smul, smul_eq_mul, jacobiMat, tidal]

end LorentzMetric

end SingularityLab.Geometry
