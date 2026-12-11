import SingularityLab.Geometry.C2AlongLocal
import SingularityLab.Geometry.Frame

/-!
# SG-20 (pointwise): frame algebra of a Lorentzian form and the `C²` tidal trace identity

Pure pointwise algebra for an arbitrary bilinear form `b` on a finite-dimensional `E` (no metric
field, no smoothness): orthonormal bases of positive definite subspaces, an orthonormal frame of
`T⊥` for a unit timelike `T`, an auxiliary null `l` and a screen for a **nonzero** null `k`, dual
frames and expansions (reusing the frozen metric-independent `dual_expand`/`dual_trace`).

Then, for an actual `C²` metric `M`, the traces `tr K = Ric(T,T)` (timelike) and `tr K = Ric(k,k)`
(null screen; the tangent direction and `l` drop out by `riem_self` and `g_riem_tangent`), and the
pair symmetry of the tidal form.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {d : ℕ}

/-- Orthonormal basis of a positive definite subspace of a symmetric form. -/
theorem exists_orthonormal_of_posDef (hs : IsSymmForm b) (W : Submodule ℝ E)
    (hpos : ∀ w ∈ W, w ≠ 0 → 0 < b w w) {n : ℕ} (hn : Module.finrank ℝ W = n) :
    ∃ e : Fin n → E, (∀ i, e i ∈ W) ∧ ∀ i j, b (e i) (e j) = if i = j then 1 else 0 := by
  classical
  let B : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ (fun u v : W => b u v)
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have hB : LinearMap.IsSymm B := ⟨fun u v => by simp [B, hs (u : E)]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set w : Fin n → E := fun i => (v (Fin.cast hn.symm i) : E)
  have hw : ∀ i, 0 < b (w i) (w i) := fun i =>
    hpos _ (v _).2 (fun h0 => v.ne_zero (Fin.cast hn.symm i) ((Submodule.coe_eq_zero).1 h0))
  have horth : ∀ i j, i ≠ j → b (w i) (w j) = 0 := by
    intro i j hij
    have := hv (show Fin.cast hn.symm i ≠ Fin.cast hn.symm j from fun h => hij (by
      simpa using congrArg (Fin.cast hn) h))
    simpa [B, w] using this
  refine ⟨fun i => (Real.sqrt (b (w i) (w i)))⁻¹ • w i, fun i => W.smul_mem _ (v _).2,
    fun i j => ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have h1 := Real.sq_sqrt (hw i).le
    have h2 := Real.sqrt_pos.2 (hw i)
    simp only [if_true]
    field_simp
    nlinarith
  · simp [hij, horth i j hij]

/-- For a unit timelike `T` of a Lorentzian form, an orthonormal frame of `T⊥` (`d = dim − 1`). -/
theorem exists_orthonormal_perp_timelike (hb : IsLorentzian b) {T : E} (hT : b T T = -1)
    (hdim : Module.finrank ℝ E = d + 1) :
    ∃ e : Fin d → E, (∀ i, b T (e i) = 0) ∧ ∀ i j, b (e i) (e j) = if i = j then 1 else 0 := by
  set φ : E →ₗ[ℝ] ℝ := (b T).toLinearMap
  have hsurj : Function.Surjective φ := fun r => ⟨(-r) • T, by simp [φ, hT]⟩
  have hrank : Module.finrank ℝ (LinearMap.ker φ) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hdim] at h
    omega
  obtain ⟨e, he, hee⟩ := exists_orthonormal_of_posDef hb.1 (LinearMap.ker φ)
    (fun w hw hw0 => hb.pos_of_perp_timelike (by rw [hT]; norm_num) hw hw0) hrank
  exact ⟨e, fun i => he i, hee⟩

/-- For a **nonzero** null `k` of a Lorentzian form: an auxiliary null `l` with `b(k,l) = −1` and
an orthonormal screen of `{k,l}⊥` (`d = dim − 2`). -/
theorem exists_null_frame (hb : IsLorentzian b) {k : E} (hk : b k k = 0) (hk0 : k ≠ 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) :
    ∃ (l : E) (e : Fin d → E), b l l = 0 ∧ b k l = -1 ∧ (∀ i, b k (e i) = 0) ∧
      (∀ i, b l (e i) = 0) ∧ ∀ i j, b (e i) (e j) = if i = j then 1 else 0 := by
  obtain ⟨u, hu, hpos⟩ := hb.2
  have hku : b k u ≠ 0 := by
    intro h
    have := hpos k (by rw [hb.symm]; exact h) hk0
    rw [hk] at this
    exact lt_irrefl _ this
  set β : ℝ := -1 / b k u
  set α : ℝ := β ^ 2 * b u u / 2
  set l : E := α • k + β • u
  have hkl : b k l = -1 := by
    simp only [l, map_add, map_smul, smul_eq_mul, hk, mul_zero, zero_add, β]
    field_simp
  have hll : b l l = 0 := by
    simp only [l, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hk]
    rw [hb.symm u k]
    simp only [α, β]
    field_simp
    ring
  have hlk : b l k = -1 := by rw [hb.symm]; exact hkl
  set φ : E →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (b k).toLinearMap (b l).toLinearMap
  have hφ : ∀ w, φ w = 0 → b k w = 0 ∧ b l w = 0 := fun w hw =>
    ⟨by simpa [φ] using congrArg Prod.fst hw, by simpa [φ] using congrArg Prod.snd hw⟩
  have hsurj : Function.Surjective φ := by
    intro p
    refine ⟨(-p.2) • k + (-p.1) • l, ?_⟩
    simp [φ, map_add, map_smul, hk, hll, hkl, hlk]
  have hrank : Module.finrank ℝ (LinearMap.ker φ) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      hdim] at h
    omega
  have hposW : ∀ w ∈ LinearMap.ker φ, w ≠ 0 → 0 < b w w := by
    intro w hw hw0
    have hw' := hφ w hw
    have hT : b (k + l) (k + l) < 0 := by
      simp only [map_add, add_apply, hk, hll, hkl, hlk]; norm_num
    have hperp : b (k + l) w = 0 := by
      simp only [map_add, add_apply]
      rw [hw'.1, hw'.2, add_zero]
    exact hb.pos_of_perp_timelike hT hperp hw0
  obtain ⟨e, he, hee⟩ := exists_orthonormal_of_posDef hb.1 (LinearMap.ker φ) hposW hrank
  exact ⟨l, e, hll, hkl, fun i => (hφ _ (he i)).1, fun i => (hφ _ (he i)).2, hee⟩

variable {T k l : E} {e : Fin d → E}

/-- Duality relations of a timelike orthonormal frame `(T, e)` (dual frame `(−T, e)`). -/
theorem timelike_dual (hs : IsSymmForm b) (hT : b T T = -1) (hTe : ∀ i, b T (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    ∀ a c : Fin (d + 1), b ((Fin.cons (-T) e : Fin (d + 1) → E) a)
      ((Fin.cons T e : Fin (d + 1) → E) c) = if a = c then 1 else 0 := by
  have hz : ∀ j : Fin d, ((0 : Fin (d + 1)) = j.succ) = False := fun j =>
    eq_false (Fin.succ_ne_zero j).symm
  have hz' : ∀ j : Fin d, (j.succ = (0 : Fin (d + 1))) = False := fun j =>
    eq_false (Fin.succ_ne_zero j)
  intro a c
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
  · simp [hT]
  · simp [hTe, hz]
  · simp [hs (e i) T, hTe, hz']
  · simp [hee, Fin.succ_inj]

/-- Expansion of a vector orthogonal to a unit timelike `T`. -/
theorem timelike_expand (hs : IsSymmForm b) (hT : b T T = -1) (hTe : ∀ i, b T (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) {v : E} (hv : b T v = 0) :
    v = ∑ i, b (e i) v • e i := by
  have h := dual_expand (timelike_dual hs hT hTe hee) hdim v
  rw [Fin.sum_univ_succ] at h
  simpa [hv] using h

/-- Duality relations of a null frame `(k, l, e)` (dual frame `(−l, −k, e)`). -/
theorem null_dual (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0)
    (hkl : b k l = -1) (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0) :
    ∀ a c : Fin (d + 1 + 1),
      b ((Fin.cons (-l) (Fin.cons (-k) e) : Fin (d + 1 + 1) → E) a)
        ((Fin.cons k (Fin.cons l e) : Fin (d + 1 + 1) → E) c) = if a = c then 1 else 0 := by
  have hlk : b l k = -1 := by rw [hs]; exact hkl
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
    · simp [hs (e i) k, hke, h8]
  · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
    · simp [hkl]
    · simp [hke, h5]
    · simp [hs (e i) l, hle, h6]
    · simp [hee, Fin.succ_inj]

/-- Expansion of a vector orthogonal to the null `k` of a null frame `(k, l, e)`. -/
theorem null_expand (hs : IsSymmForm b) (hk : b k k = 0) (hl : b l l = 0)
    (hkl : b k l = -1) (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) {v : E} (hv : b k v = 0) :
    v = -b l v • k + ∑ i, b (e i) v • e i := by
  have h := dual_expand (null_dual hs hk hl hkl hke hle hee) hdim v
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  simpa [hv, neg_smul] using h

end FormAlg

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {d : ℕ} {x T k l : E} {e : Fin d → E}

theorem isSymmForm_g (hx : x ∈ M.U) : IsSymmForm (M.g x) := (M.lorentz x hx).1

/-- **`tr K = Ric(T,T)`** for a unit timelike `T` and an orthonormal frame `e` of `T⊥`. -/
theorem ricci_timelike (hx : x ∈ M.U) (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) :
    M.ricci x T T = ∑ i, M.g x (e i) (M.riem x (e i) T T) := by
  rw [ricci, dual_trace (FormAlg.timelike_dual (M.isSymmForm_g hx) hT hTe hee) hdim,
    Fin.sum_univ_succ]
  simp [M.riem_self]

/-- **`tr K = Ric(k,k)`** for the screen `e` of a null frame `(k, l, e)`. -/
theorem ricci_null (hx : x ∈ M.U) (hk : M.g x k k = 0) (hl : M.g x l l = 0)
    (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0) (hle : ∀ i, M.g x l (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) :
    M.ricci x k k = ∑ i, M.g x (e i) (M.riem x (e i) k k) := by
  rw [ricci, dual_trace (FormAlg.null_dual (M.isSymmForm_g hx) hk hl hkl hke hle hee) hdim,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [M.riem_self, M.g_riem_tangent hx]

/-- Symmetry of the tidal form `g(u, R(v,T)T) = g(v, R(u,T)T)` (pair symmetry + antisymmetries). -/
theorem tidal_form_symm (hx : x ∈ M.U) (u v T : E) :
    M.g x u (M.riem x v T T) = M.g x v (M.riem x u T T) := by
  have h3 := M.g_riem_antisymm hx T u v T
  have h4 : M.riem x T u T = -M.riem x u T T := M.riem_antisymm T u T
  rw [h4, map_neg] at h3
  rw [M.symm hx u, M.riem_pair hx v T T u]
  linarith

end LorentzMetricC2

end SingularityLab.Geometry
