import Mathlib

/-!
# SG-02 A (analysis input): global existence for linear ODEs on compact intervals

`exists_linearODE_Icc`: for `A : ℝ → F →L[ℝ] F` continuous on `[a,b]` and any `t₀ ∈ [a,b]`,
`x₀ : F`, there is `α` with `α t₀ = x₀` and `α' = A t (α t)` on `[a,b]` (one-sided at the ends).

Mathlib's Picard–Lindelöf theorem (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`)
only gives existence for time `≲ 1/‖A‖`; we glue such local solutions (forward by induction on the
number of steps, backward by time reflection).  This is used for parallel transport and for Jacobi
fields with prescribed initial data.
-/

namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gluing two solutions on adjacent closed intervals. -/
theorem hasDerivWithinAt_glue {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ} (hpc : p ≤ c)
    (hcq : c ≤ q)
    (hα : ∀ t ∈ Icc p c, HasDerivWithinAt α (f t (α t)) (Icc p c) t)
    (hβ : ∀ t ∈ Icc c q, HasDerivWithinAt β (f t (β t)) (Icc c q) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc p q, HasDerivWithinAt (fun s => if s ≤ c then α s else β s)
      (f t (if t ≤ c then α t else β t)) (Icc p q) t := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hpc hcq]
  apply HasDerivWithinAt.union
  · by_cases h : t ∈ Icc p c
    · have hγ : (if t ≤ c then α t else β t) = α t := by simp [h.2]
      rw [hγ]
      exact (hα t h).congr (fun s hs => by simp [hs.2]) (by simp [h.2])
    · have : t ∉ closure (Icc p c) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this
  · by_cases h : t ∈ Icc c q
    · have hγ : (if t ≤ c then α t else β t) = β t := by
        by_cases htc : t ≤ c
        · have : t = c := le_antisymm htc h.1
          simp [this, hαβ]
        · simp [htc]
      rw [hγ]
      refine (hβ t h).congr (fun s hs => ?_) (by simpa using hγ)
      by_cases hsc : s ≤ c
      · have : s = c := le_antisymm hsc hs.1
        simp [this, hαβ]
      · simp [hsc]
    · have : t ∉ closure (Icc c q) := by rwa [closure_Icc]
      exact HasFDerivWithinAt.of_notMem_closure this

variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}

/-- Local existence with a uniform step `1 / (2 L)`, `L ≥ max 1 ‖A‖`. -/
theorem exists_local (hA : ContinuousOn A (Icc a b)) {C : ℝ} (hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (hC1 : 1 ≤ C) {s : ℝ} (hs : s ∈ Icc a b) (x : F) :
    ∃ β : ℝ → F, β s = x ∧
      ∀ t ∈ Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C))),
        HasDerivWithinAt β (A t (β t))
          (Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C)))) t := by
  set δ : ℝ := 1 / (2 * C) with hδ
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hδ0 : 0 < δ := by positivity
  set tmin := max a (s - δ)
  set tmax := min b (s + δ)
  have hsub : Icc tmin tmax ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hs' : s ∈ Icc tmin tmax :=
    ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  set ρ : ℝ := ‖x‖ + 1
  have hρ : 0 ≤ ρ := by positivity
  set Lb : ℝ := C * (‖x‖ + ρ)
  have hLb : 0 ≤ Lb := by positivity
  have hpl : IsPicardLindelof (fun t y => A t y) (⟨s, hs'⟩ : Icc tmin tmax) x
      ⟨ρ, hρ⟩ 0 ⟨Lb, hLb⟩ ⟨C, hC0.le⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y hy => ?_, ?_⟩
    · refine LipschitzWith.lipschitzOnWith ?_
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((A t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC t (hsub ht)) (norm_nonneg _))
    · exact (hA.mono hsub).clm_apply continuousOn_const
    · have hy' : ‖y‖ ≤ ‖x‖ + ρ := by
        have := mem_closedBall.1 hy
        rw [dist_eq_norm] at this
        calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ρ := by have h' : ‖y - x‖ ≤ ρ := this; linarith
      calc ‖A t y‖ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
        _ ≤ C * (‖x‖ + ρ) :=
          mul_le_mul (hC t (hsub ht)) hy' (norm_nonneg _) hC0.le
    · simp only [NNReal.coe_zero, sub_zero]
      have h1 : max (tmax - s) (s - tmin) ≤ δ :=
        max_le (by linarith [min_le_right b (s + δ)]) (by linarith [le_max_right a (s - δ)])
      have h2 : Lb * δ ≤ ρ := by
        simp only [Lb, hδ, ρ]
        field_simp
        nlinarith [norm_nonneg x]
      calc Lb * max (tmax - s) (s - tmin) ≤ Lb * δ := mul_le_mul_of_nonneg_left h1 hLb
        _ ≤ ρ := h2
  obtain ⟨β, hβ0, hβ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨β, hβ0, hβ⟩

/-- Forward existence from `t₀` to `b`. -/
theorem exists_forward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ b, HasDerivWithinAt α (A t (α t)) (Icc t₀ b) t := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set C := max C₀ 1
  have hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C := fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  set δ : ℝ := 1 / (2 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  -- induction on the number of steps
  have key : ∀ n : ℕ, ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (min b (t₀ + ((n : ℝ) + 1) * δ)),
        HasDerivWithinAt α (A t (α t)) (Icc t₀ (min b (t₀ + ((n : ℝ) + 1) * δ))) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨β, hβ0, hβ⟩ := exists_local hA hC hC1 ht₀ x₀
      have hsub : Icc t₀ (min b (t₀ + (((0 : ℕ) : ℝ) + 1) * δ)) ⊆
          Icc (max a (t₀ - 1 / (2 * C))) (min b (t₀ + 1 / (2 * C))) :=
        Icc_subset_Icc (max_le ht₀.1 (by linarith)) (by simp [hδ])
      exact ⟨β, hβ0, fun t ht => (hβ t (hsub ht)).mono hsub⟩
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set c := min b (t₀ + ((n : ℝ) + 1) * δ) with hc
      set c' := min b (t₀ + (((n + 1 : ℕ) : ℝ) + 1) * δ) with hc'
      have hn : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ := by positivity
      have ht₀c : t₀ ≤ c := le_min ht₀.2 (by linarith)
      have hcb : c ≤ b := min_le_left _ _
      have hcI : c ∈ Icc a b := ⟨ht₀.1.trans ht₀c, hcb⟩
      have hcc' : c ≤ c' := by
        apply min_le_min le_rfl
        push_cast
        nlinarith
      have hc'd : c' ≤ min b (c + δ) := by
        rcases min_cases b (t₀ + ((n : ℝ) + 1) * δ) with h | h
        · rw [hc, h.1]
          exact (min_le_left _ _).trans (le_min le_rfl (by linarith))
        · refine le_min (min_le_left _ _) ?_
          rw [hc, h.1]
          refine (min_le_right _ _).trans (le_of_eq ?_)
          push_cast
          ring
      obtain ⟨β, hβ0, hβ⟩ := exists_local hA hC hC1 hcI (α c)
      have hβ' : ∀ t ∈ Icc c c', HasDerivWithinAt β (A t (β t)) (Icc c c') t := by
        have hsub : Icc c c' ⊆ Icc (max a (c - 1 / (2 * C))) (min b (c + 1 / (2 * C))) :=
          Icc_subset_Icc (max_le hcI.1 (by linarith)) hc'd
        exact fun t ht => (hβ t (hsub ht)).mono hsub
      refine ⟨fun s => if s ≤ c then α s else β s, by simp [ht₀c, hα0], ?_⟩
      exact hasDerivWithinAt_glue ht₀c hcc' hα hβ' hβ0.symm
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - t₀) / δ)
  have hb : min b (t₀ + ((N : ℝ) + 1) * δ) = b := by
    apply min_eq_left
    have := (div_le_iff₀ hδ0).1 hN
    nlinarith
  obtain ⟨α, hα0, hα⟩ := key N
  rw [hb] at hα
  exact ⟨α, hα0, hα⟩

/-- Backward existence from `t₀` to `a` (time reflection of `exists_forward`). -/
theorem exists_backward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc a t₀, HasDerivWithinAt α (A t (α t)) (Icc a t₀) t := by
  have hA' : ContinuousOn (fun s => -A (-s)) (Icc (-b) (-a)) := by
    refine (hA.comp continuousOn_neg fun s hs => ?_).neg
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨α, hα0, hα⟩ :=
    exists_forward hA' (t₀ := -t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ x₀
  refine ⟨fun t => α (-t), by simpa using hα0, fun t ht => ?_⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc a t₀) (Icc (-t₀) (-a)) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := (hα (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
  simpa [Function.comp_def] using h1

/-- **Linear ODE existence on `[a,b]`** with initial time anywhere in `[a,b]`. -/
theorem exists_linearODE_Icc (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  obtain ⟨α₁, h₁0, h₁⟩ := exists_backward hA ht₀ x₀
  obtain ⟨α₂, h₂0, h₂⟩ := exists_forward hA ht₀ x₀
  refine ⟨fun s => if s ≤ t₀ then α₁ s else α₂ s, by simp [h₁0], ?_⟩
  exact hasDerivWithinAt_glue ht₀.1 ht₀.2 h₁ h₂ (h₁0.trans h₂0.symm)

/-- **Linear ODE existence, two-sided derivatives.**  If `A` is continuous on an open,
order-connected `I ⊇ [c,d]`, then for `t₀ ∈ [c,d]` there is a solution with genuine
derivatives at every point of `[c,d]`. -/
theorem exists_linearODE {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hA : ContinuousOn A I) {c d t₀ : ℝ} (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc c d, HasDerivAt α (A t (α t)) t := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hI c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hI d hd
  have ha : c - ε₁ / 2 ∈ I := h₁ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hb : d + ε₂ / 2 ∈ I := h₂ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (c - ε₁ / 2) (d + ε₂ / 2) ⊆ I := hIc.out ha hb
  obtain ⟨α, hα0, hα⟩ := exists_linearODE_Icc (hA.mono hsub)
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ x₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  have htI : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hα t htI).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

end SingularityLab.Analysis
