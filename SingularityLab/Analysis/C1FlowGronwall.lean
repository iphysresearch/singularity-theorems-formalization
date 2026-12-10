import Mathlib

/-!
# SG-21 A (analysis): two-sided Grönwall bounds on a compact time interval

Elementary consequences of Mathlib's `norm_le_gronwallBound_of_norm_deriv_right_le`, used for the
`C¹` dependence of local ODE solutions on their initial data (`C1FlowDeriv`):

* `gronwallBound_le_simple`: `gronwallBound δ K η x ≤ (δ + η x) e^{K x}` for nonnegative data;
* `norm_le_fwd`: forward bound on `[a, a+T]` from one-sided derivatives within `[a, a+T]`;
* `norm_le_sym`: the same bound on `[t₀−T, t₀+T]` in both time directions (time reflection).

No metric, geometry or flow object is involved.
-/

namespace SingularityLab.Analysis

open Set Metric Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem gronwallBound_le_simple {δ K η x : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hx : 0 ≤ x) : gronwallBound δ K η x ≤ (δ + η * x) * Real.exp (K * x) := by
  rcases eq_or_lt_of_le hK with h | h
  · subst h
    rw [gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    have he1 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx)
    have hkey : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      have h2 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (K * x)
      nlinarith
    have h3 : η / K * (Real.exp (K * x) - 1) ≤ η * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith [mul_le_mul_of_nonneg_left hkey hη]
    nlinarith

/-- **Forward Grönwall bound** on `[a, a+T]`. -/
theorem norm_le_fwd {r r' : ℝ → G} {a T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hd : ∀ t ∈ Icc a (a + T), HasDerivWithinAt r (r' t) (Icc a (a + T)) t)
    (hb : ∀ t ∈ Icc a (a + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r a‖ ≤ δ) :
    ∀ t ∈ Icc a (a + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by
  intro t ht
  have hc : ContinuousOn r (Icc a (a + T)) := fun s hs => (hd s hs).continuousWithinAt
  have hr : ∀ x ∈ Ico a (a + T), HasDerivWithinAt r (r' x) (Ici x) x := fun x hx =>
    (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc hr h0
    (fun x hx => hb x (Ico_subset_Icc_self hx)) t ht
  have hta : 0 ≤ t - a := by linarith [ht.1]
  calc ‖r t‖ ≤ gronwallBound δ K η (t - a) := hg
    _ ≤ (δ + η * (t - a)) * Real.exp (K * (t - a)) := gronwallBound_le_simple hη hK hta
    _ ≤ (δ + η * T) * Real.exp (K * T) := by
      have h1 : t - a ≤ T := by linarith [ht.2]
      gcongr

/-- **Two-sided Grönwall bound** on `[t₀−T, t₀+T]` (time reflection for the backward half). -/
theorem norm_le_sym {r r' : ℝ → G} {t₀ T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt r (r' t) (Icc (t₀ - T) (t₀ + T)) t)
    (hb : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r t₀‖ ≤ δ) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by
  have hsub : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
  intro t ht
  rcases le_total t₀ t with h | h
  · exact norm_le_fwd hT hδ hK hη (fun s hs => (hd s (hsub hs)).mono hsub)
      (fun s hs => hb s (hsub hs)) h0 t ⟨h, ht.2⟩
  · -- backward half: `g u = r (t₀ - u)` on `[0, T]`
    set g : ℝ → G := fun u => r (t₀ - u)
    have hmaps : MapsTo (fun u : ℝ => t₀ - u) (Icc 0 (0 + T)) (Icc (t₀ - T) (t₀ + T)) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hgd : ∀ u ∈ Icc 0 (0 + T), HasDerivWithinAt g (-r' (t₀ - u)) (Icc 0 (0 + T)) u := by
      intro u hu
      have hl : HasDerivWithinAt (fun u : ℝ => t₀ - u) (-1) (Icc 0 (0 + T)) u :=
        ((hasDerivAt_id u).const_sub t₀).hasDerivWithinAt
      have := (hd (t₀ - u) (hmaps hu)).scomp u hl hmaps
      simpa [g, Function.comp_def] using this
    have hgb : ∀ u ∈ Icc 0 (0 + T), ‖-r' (t₀ - u)‖ ≤ K * ‖g u‖ + η := by
      intro u hu
      rw [norm_neg]; exact hb _ (hmaps hu)
    have := norm_le_fwd hT hδ hK hη hgd hgb (by simpa [g] using h0) (t₀ - t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa [g] using this

end SingularityLab.Analysis
