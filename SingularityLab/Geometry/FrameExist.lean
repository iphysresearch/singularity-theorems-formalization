import SingularityLab.Geometry.Frame

/-!
# SG-02 B: existence of parallel orthonormal frames

* `exists_orthonormal_of_posDef`: a positive definite subspace has an orthonormal basis
  (Mathlib's `LinearMap.BilinForm.exists_orthogonal_basis`, then normalisation).
* `exists_orthonormal_perp_timelike`: for unit timelike `T`, an orthonormal frame of `T⊥`
  (`d = dim − 1`).
* `exists_null_frame_at`: for null `k ≠ 0`, an auxiliary null `l` with `g(k,l) = −1` and an
  orthonormal screen of `{k,l}⊥` (`d = dim − 2`).
* `exists_timelike_frame`, `exists_null_frame`: parallel transport of such initial data along a
  geodesic gives a frame (`IsTimelikeFrame` / `IsNullFrame`) on every compact subinterval —
  parallel transport preserves all inner products (`g` is constant along parallel pairs).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function with zero derivative at every point of `[c,d]` is constant there. -/
theorem eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {c d : ℝ} (h : ∀ t ∈ Icc c d, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) : f s = f t := by
  have hc : ContinuousOn f (Icc c d) := fun u hu => (h u hu).continuousAt.continuousWithinAt
  have key := constant_of_has_deriv_right_zero hc fun u hu =>
    (h u (Ico_subset_Icc_self hu)).hasDerivWithinAt
  rw [key s hs, key t ht]

namespace LorentzMetric

variable (M : LorentzMetric E)

/-- **Orthonormal basis of a positive definite subspace.** -/
theorem exists_orthonormal_of_posDef {x : E} (hx : x ∈ M.U) (W : Submodule ℝ E)
    (hpos : ∀ w ∈ W, w ≠ 0 → 0 < M.g x w w) {n : ℕ} (hn : Module.finrank ℝ W = n) :
    ∃ e : Fin n → E, (∀ i, e i ∈ W) ∧ ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0 := by
  classical
  let B : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ (fun u v : W => M.g x u v)
    (fun _ _ _ => by simp [map_add]) (fun _ _ _ => by simp [map_smul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have hB : LinearMap.IsSymm B := ⟨fun u v => by simp [B, M.symm hx (u : E)]⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set w : Fin n → E := fun i => (v (Fin.cast hn.symm i) : E)
  have hw : ∀ i, 0 < M.g x (w i) (w i) := fun i =>
    hpos _ (v _).2 (fun h0 => v.ne_zero (Fin.cast hn.symm i) ((Submodule.coe_eq_zero).1 h0))
  have horth : ∀ i j, i ≠ j → M.g x (w i) (w j) = 0 := by
    intro i j hij
    have := hv (show Fin.cast hn.symm i ≠ Fin.cast hn.symm j from fun h => hij (by
      simpa using congrArg (Fin.cast hn) h))
    simpa [B, w] using this
  refine ⟨fun i => (Real.sqrt (M.g x (w i) (w i)))⁻¹ • w i, fun i => W.smul_mem _ (v _).2,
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

/-- For a unit timelike `T`, an orthonormal frame of `T⊥` exists (`d = dim − 1`). -/
theorem exists_orthonormal_perp_timelike {x T : E} (hx : x ∈ M.U) (hT : M.g x T T = -1) {d : ℕ}
    (hdim : Module.finrank ℝ E = d + 1) :
    ∃ e : Fin d → E, (∀ i, M.g x T (e i) = 0) ∧
      ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0 := by
  set φ : E →ₗ[ℝ] ℝ := (M.g x T).toLinearMap
  have hsurj : Function.Surjective φ := fun r => ⟨(-r) • T, by simp [φ, hT]⟩
  have hrank : Module.finrank ℝ (LinearMap.ker φ) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hdim] at h
    omega
  obtain ⟨e, he, hee⟩ := M.exists_orthonormal_of_posDef hx (LinearMap.ker φ)
    (fun w hw hw0 => (M.lorentz x hx).pos_of_perp_timelike (by rw [hT]; norm_num) hw hw0) hrank
  exact ⟨e, fun i => he i, hee⟩

/-- For a null `k ≠ 0`: an auxiliary null `l` with `g(k,l) = −1` and an orthonormal screen of
`{k,l}⊥` (`d = dim − 2`). -/
theorem exists_null_frame_at {x k : E} (hx : x ∈ M.U) (hk : M.g x k k = 0) (hk0 : k ≠ 0)
    {d : ℕ} (hdim : Module.finrank ℝ E = d + 1 + 1) :
    ∃ (l : E) (e : Fin d → E), M.g x l l = 0 ∧ M.g x k l = -1 ∧
      (∀ i, M.g x k (e i) = 0) ∧ (∀ i, M.g x l (e i) = 0) ∧
      ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0 := by
  have hL := M.lorentz x hx
  obtain ⟨u, hu, hpos⟩ := hL.2
  have hku : M.g x k u ≠ 0 := by
    intro h
    have := hpos k (by rw [M.symm hx]; exact h) hk0
    rw [hk] at this
    exact lt_irrefl _ this
  set β : ℝ := -1 / M.g x k u
  set α : ℝ := β ^ 2 * M.g x u u / 2
  set l : E := α • k + β • u
  have hkl : M.g x k l = -1 := by
    simp only [l, map_add, map_smul, smul_eq_mul, hk, mul_zero, zero_add, β]
    field_simp
  have hll : M.g x l l = 0 := by
    simp only [l, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hk]
    rw [M.symm hx u k]
    simp only [α, β]
    field_simp
    ring
  have hlk : M.g x l k = -1 := by rw [M.symm hx]; exact hkl
  set φ : E →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (M.g x k).toLinearMap (M.g x l).toLinearMap
  have hφ : ∀ w, φ w = 0 → M.g x k w = 0 ∧ M.g x l w = 0 := fun w hw =>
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
  have hposW : ∀ w ∈ LinearMap.ker φ, w ≠ 0 → 0 < M.g x w w := by
    intro w hw hw0
    have hw' := hφ w hw
    have hT : M.g x (k + l) (k + l) < 0 := by
      simp only [map_add, add_apply, hk, hll, hkl, hlk]; norm_num
    have hperp : M.g x (k + l) w = 0 := by
      simp only [map_add, add_apply]
      have h1 : M.g x k w = 0 := hw'.1
      have h2 : M.g x l w = 0 := hw'.2
      rw [h1, h2, add_zero]
    exact hL.pos_of_perp_timelike hT hperp hw0
  obtain ⟨e, he, hee⟩ := M.exists_orthonormal_of_posDef hx (LinearMap.ker φ) hposW hrank
  refine ⟨l, e, hll, hkl, fun i => ?_, fun i => ?_, hee⟩
  · exact (hφ _ (he i)).1
  · exact (hφ _ (he i)).2

/-- Inner products of parallel fields are constant on a compact interval. -/
theorem g_parallel_const {γ V W : ℝ → E} {c d : ℝ}
    (hx : ∀ t ∈ Icc c d, γ t ∈ M.U) (hγ : ∀ t ∈ Icc c d, HasDerivAt γ (deriv γ t) t)
    (hV : ∀ t ∈ Icc c d, HasDerivAt V (-M.Γ (γ t) (deriv γ t) (V t)) t)
    (hW : ∀ t ∈ Icc c d, HasDerivAt W (-M.Γ (γ t) (deriv γ t) (W t)) t)
    {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    M.g (γ s) (V s) (W s) = M.g (γ t) (V t) (W t) := by
  refine eq_of_hasDerivAt_zero_Icc (f := fun u => M.g (γ u) (V u) (W u)) (fun u hu => ?_) hs ht
  have h := M.hasDerivAt_g_parallel (hx u hu) (hγ u hu) (hV u hu) (hW u hu).differentiableAt
  rwa [M.covD_eq_zero_of_parallel (hW u hu), map_zero] at h

/-- **Existence of a parallel orthonormal timelike frame** on `[c,d] ⊆ I`, with prescribed
orthonormal initial frame at `t₀` (the tangent being unit timelike). -/
theorem exists_timelike_frame {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) {n : ℕ} (e₀ : Fin n → E)
    (hT : M.g (γ t₀) (deriv γ t₀) (deriv γ t₀) = -1)
    (hTe : ∀ i, M.g (γ t₀) (deriv γ t₀) (e₀ i) = 0)
    (hee : ∀ i j, M.g (γ t₀) (e₀ i) (e₀ j) = if i = j then 1 else 0) :
    ∃ e : Fin n → ℝ → E, (∀ i, e i t₀ = e₀ i) ∧ M.IsTimelikeFrame γ e (Icc c d) := by
  have hcd : Icc c d ⊆ I := (isPreconnected_iff_ordConnected.1 h.isPreconnected).out hc hd
  choose e he0 he using fun i => M.exists_parallel h hc hd ht₀ (e₀ i)
  have hx : ∀ t ∈ Icc c d, γ t ∈ M.U := fun t ht => h.mem_U t (hcd ht)
  have hγ : ∀ t ∈ Icc c d, HasDerivAt γ (deriv γ t) t := fun t ht => h.hasDerivAt t (hcd ht)
  have hTp : ∀ t ∈ Icc c d, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t :=
    fun t ht => h.hasDerivAt_deriv t (hcd ht)
  refine ⟨e, he0, hx, hγ, hTp, fun i t ht => he i t ht, fun t ht => ?_, fun t ht i => ?_,
    fun t ht i j => ?_⟩
  · rw [M.g_parallel_const hx hγ hTp hTp ht ht₀, hT]
  · rw [M.g_parallel_const hx hγ hTp (he i) ht ht₀, he0, hTe]
  · rw [M.g_parallel_const hx hγ (he i) (he j) ht ht₀, he0, he0, hee]

/-- **Existence of a parallel null frame** on `[c,d] ⊆ I` from initial data at `t₀`. -/
theorem exists_null_frame {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) {n : ℕ} (l₀ : E) (e₀ : Fin n → E)
    (hk : M.g (γ t₀) (deriv γ t₀) (deriv γ t₀) = 0) (hl : M.g (γ t₀) l₀ l₀ = 0)
    (hkl : M.g (γ t₀) (deriv γ t₀) l₀ = -1)
    (hke : ∀ i, M.g (γ t₀) (deriv γ t₀) (e₀ i) = 0) (hle : ∀ i, M.g (γ t₀) l₀ (e₀ i) = 0)
    (hee : ∀ i j, M.g (γ t₀) (e₀ i) (e₀ j) = if i = j then 1 else 0) :
    ∃ (l : ℝ → E) (e : Fin n → ℝ → E), l t₀ = l₀ ∧ (∀ i, e i t₀ = e₀ i) ∧
      M.IsNullFrame γ l e (Icc c d) := by
  have hcd : Icc c d ⊆ I := (isPreconnected_iff_ordConnected.1 h.isPreconnected).out hc hd
  choose e he0 he using fun i => M.exists_parallel h hc hd ht₀ (e₀ i)
  obtain ⟨l, hl0, hlp⟩ := M.exists_parallel h hc hd ht₀ l₀
  have hx : ∀ t ∈ Icc c d, γ t ∈ M.U := fun t ht => h.mem_U t (hcd ht)
  have hγ : ∀ t ∈ Icc c d, HasDerivAt γ (deriv γ t) t := fun t ht => h.hasDerivAt t (hcd ht)
  have hTp : ∀ t ∈ Icc c d, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t :=
    fun t ht => h.hasDerivAt_deriv t (hcd ht)
  refine ⟨l, e, hl0, he0, hx, hγ, hTp, hlp, fun i t ht => he i t ht, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩
  · rw [M.g_parallel_const hx hγ hTp hTp ht ht₀, hk]
  · rw [M.g_parallel_const hx hγ hlp hlp ht ht₀, hl0, hl]
  · rw [M.g_parallel_const hx hγ hTp hlp ht ht₀, hl0, hkl]
  · rw [M.g_parallel_const hx hγ hTp (he i) ht ht₀, he0, hke]
  · rw [M.g_parallel_const hx hγ hlp (he i) ht ht₀, he0, hl0, hle]
  · rw [M.g_parallel_const hx hγ (he i) (he j) ht ht₀, he0, he0, hee]

theorem IsTimelikeFrame.mono {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S S' : Set ℝ}
    (h : M.IsTimelikeFrame γ e S) (hS : S' ⊆ S) : M.IsTimelikeFrame γ e S' :=
  ⟨fun t ht => h.mem_U t (hS ht), fun t ht => h.hasDerivAt_γ t (hS ht),
    fun t ht => h.geodesic t (hS ht), fun i t ht => h.parallel i t (hS ht),
    fun t ht => h.unit t (hS ht), fun t ht => h.perp t (hS ht),
    fun t ht => h.orthonormal t (hS ht)⟩

theorem IsNullFrame.mono {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S S' : Set ℝ}
    (h : M.IsNullFrame γ l e S) (hS : S' ⊆ S) : M.IsNullFrame γ l e S' :=
  ⟨fun t ht => h.mem_U t (hS ht), fun t ht => h.hasDerivAt_γ t (hS ht),
    fun t ht => h.geodesic t (hS ht), fun t ht => h.parallel_l t (hS ht),
    fun i t ht => h.parallel i t (hS ht), fun t ht => h.null t (hS ht),
    fun t ht => h.null_l t (hS ht), fun t ht => h.cross t (hS ht),
    fun t ht => h.perp_k t (hS ht), fun t ht => h.perp_l t (hS ht),
    fun t ht => h.orthonormal t (hS ht)⟩

end LorentzMetric

end SingularityLab.Geometry
