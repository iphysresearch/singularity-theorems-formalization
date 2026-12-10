import SingularityLab.Geometry.SG27Spec
import SingularityLab.Geometry.C2RadialTime

/-!
# SG-27 M1a: Lorentz cone algebra and actual chart cones (C² space-time)

* `SG27Cone`: pointwise Lorentzian cone algebra for a form `b` with `IsLorentzian b` and a
  timelike `T`: nonvanishing of `b(T,v)` on nonzero causal `v`, sign of products of future
  vectors, the parallel case of a vanishing product, reverse Cauchy–Schwarz.  The statements and
  proofs are the metric-free pointwise algebra of the SG-03 A5 module, re-proved here (that
  module imports the smooth normal-neighbourhood layer, which the SG-27 core does not import);
  `cone_same_C2` is the frozen C² copy of the same-cone lemma.
* chart cones of an actual `C²` space-time (`coneT`, `coneC0`, `coneC` of `C2CausalDefs`):
  inclusions, positive scaling, closedness/openness of the slices;
* `C¹` transfer between the preferred chart and any atlas chart (smooth transitions only).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT

theorem T_ne_of_causal {v : E} (hv : b v v ≤ 0) (hv0 : v ≠ 0) : b T v ≠ 0 := fun h => by
  have := hb.pos_of_perp_timelike hT h hv0; linarith

theorem inner_neg_of_timelike {u v : E} (hu : b u u < 0) (hTu : b T u < 0) (hv : b v v ≤ 0)
    (hv0 : v ≠ 0) (hTv : b T v < 0) : b u v < 0 :=
  cone_same_C2 hb hT hu hTu hv hv0 hTv

theorem inner_nonpos_of_causal {u v : E} (hu : b u u ≤ 0) (hTu : b T u ≤ 0) (hv : b v v ≤ 0)
    (hTv : b T v ≤ 0) : b u v ≤ 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hTv' : b T v < 0 := lt_of_le_of_ne hTv (T_ne_of_causal hb hT hv hv0)
  have hlim : ∀ ε : ℝ, 0 < ε → b (u + ε • T) v < 0 := by
    intro ε hε
    have hsym : b T u = b u T := hb.symm T u
    have h1 : b (u + ε • T) (u + ε • T) < 0 := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [← hsym]; nlinarith [mul_pos hε hε]
    have h2 : b T (u + ε • T) < 0 := by
      simp only [map_add, map_smul, smul_eq_mul]; nlinarith
    exact inner_neg_of_timelike hb hT h1 h2 hv hv0 hTv'
  by_contra hcon
  push Not at hcon
  have hc : Continuous fun ε : ℝ => b (u + ε • T) v := by fun_prop
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < b (u + ε • T) v := by
    exact (hc.continuousAt (x := 0)).eventually (lt_mem_nhds (by simpa using hcon))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have := hball (y := δ / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
  linarith [hlim (δ / 2) (by linarith)]

theorem parallel_of_inner_zero {u v : E} (hu : b u u ≤ 0) (hu0 : u ≠ 0) (hTu : b T u < 0)
    (hv : b v v ≤ 0) (hv0 : v ≠ 0) (hTv : b T v < 0) (h : b u v = 0) :
    b u u = 0 ∧ b v v = 0 ∧ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hu' : b u u = 0 := by
    by_contra hne
    have := inner_neg_of_timelike hb hT (lt_of_le_of_ne hu hne) hTu hv hv0 hTv; linarith
  have hv' : b v v = 0 := by
    by_contra hne
    have := inner_neg_of_timelike hb hT (lt_of_le_of_ne hv hne) hTv hu hu0 hTu
    rw [hb.symm] at this; linarith
  obtain ⟨c, hc⟩ := hb.eq_smul_of_perp_null hu' hu0 h hv'
  refine ⟨hu', hv', c, ?_, hc⟩
  rcases lt_trichotomy c 0 with h' | h' | h'
  · have : b T v = c * b T u := by rw [hc, map_smul, smul_eq_mul]
    nlinarith
  · rw [h', zero_smul] at hc; exact absurd hc hv0
  · exact h'

/-- **Reverse Cauchy–Schwarz** for a timelike vector. -/
theorem reverse_cs {P v : E} (hP : b P P < 0) : b P P * b v v ≤ b P v ^ 2 := by
  have hP0 : b P P ≠ 0 := hP.ne
  set a := b P v / b P P
  set n := v - a • P
  have hPn : b P n = 0 := by
    simp only [n, map_sub, map_smul, smul_eq_mul, a]; field_simp; ring
  have hnn : 0 ≤ b n n := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact (hb.pos_of_perp_timelike hP hPn hn0).le
  have hv : v = a • P + n := by simp [n]
  have hvv : b v v = a ^ 2 * b P P + b n n := by
    rw [hv]
    have hnP : b n P = 0 := by rw [hb.symm]; exact hPn
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPn, hnP]; ring
  have hPv : b P v = a * b P P := by simp only [a]; field_simp
  rw [hvv, hPv]
  nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hP.le, hnn⟩)]

end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}

theorem isLorentzian_target {y : E} (hy : y ∈ e.target) : IsLorentzian ((S.metric e he).g y) :=
  (S.metric e he).lorentz y (by rw [S.domain]; exact hy)

theorem timeField_neg_target {y : E} (hy : y ∈ e.target) :
    (S.metric e he).g y (S.timeField e he y) (S.timeField e he y) < 0 :=
  S.timeField_timelike e he y hy

theorem coneT.c0 {y u : E} (h : S.coneT e he y u) : S.coneC0 e he y u := ⟨h.1.le, h.2.le⟩

theorem coneC.c0 {y u : E} (h : S.coneC e he y u) : S.coneC0 e he y u := h.2

theorem coneT.coneC {y u : E} (h : S.coneT e he y u) : S.coneC e he y u :=
  ⟨by rintro rfl; simp [coneT] at h, h.1.le, h.2.le⟩

theorem coneC_time_neg {y u : E} (hy : y ∈ e.target) (h : S.coneC e he y u) :
    (S.metric e he).g y (S.timeField e he y) u < 0 :=
  lt_of_le_of_ne h.2.2 (SG27Cone.T_ne_of_causal (isLorentzian_target hy)
    (timeField_neg_target hy) h.2.1 h.1)

theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩

theorem coneT_of_c0 {y u : E} (hy : y ∈ e.target) (h : S.coneC0 e he y u)
    (hlt : (S.metric e he).g y u u < 0) : S.coneT e he y u := by
  have hu : u ≠ 0 := by rintro rfl; simp at hlt
  exact ⟨hlt, coneC_time_neg hy (coneC_of_c0 h hu)⟩

theorem coneT_smul {y u : E} {l : ℝ} (hl : 0 < l) (h : S.coneT e he y u) :
    S.coneT e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_pos hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hl h.2

theorem coneC0_smul {y u : E} {l : ℝ} (hl : 0 ≤ l) (h : S.coneC0 e he y u) :
    S.coneC0 e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_nonneg hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hl h.2

theorem coneC0_zero (y : E) : S.coneC0 e he y 0 := by simp [coneC0]

theorem isClosed_coneC0 (y : E) : IsClosed {u : E | S.coneC0 e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem isOpen_coneT (y : E) : IsOpen {u : E | S.coneT e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- Two future vectors at the same reading: `g(u,v) ≤ 0`. -/
theorem coneC0_inner_nonpos {y u v : E} (hy : y ∈ e.target) (hu : S.coneC0 e he y u)
    (hv : S.coneC0 e he y v) : (S.metric e he).g y u v ≤ 0 :=
  SG27Cone.inner_nonpos_of_causal (isLorentzian_target hy) (timeField_neg_target hy)
    hu.1 hu.2 hv.1 hv.2

/-- A future timelike and a nonzero future causal vector: `g(u,v) < 0`. -/
theorem coneT_inner_neg {y u v : E} (hy : y ∈ e.target) (hu : S.coneT e he y u)
    (hv : S.coneC e he y v) : (S.metric e he).g y u v < 0 :=
  SG27Cone.inner_neg_of_timelike (isLorentzian_target hy) (timeField_neg_target hy)
    hu.1 hu.2 hv.2.1 hv.1 (coneC_time_neg hy hv)

/-- Future-direction test with any future timelike reference vector `T₀` at `y`. -/
theorem coneT_of_ref {y T₀ u : E} (hy : y ∈ e.target) (hT₀ : S.coneT e he y T₀)
    (hu : (S.metric e he).g y u u < 0) (hTu : (S.metric e he).g y T₀ u < 0) :
    S.coneT e he y u := by
  have hb := isLorentzian_target (S := S) (he := he) hy

  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨hu, ?_⟩
  exact cone_same_C2 hb hT₀.1 (timeField_neg_target hy) (by rw [hb.symm]; exact hT₀.2)
    hu.le hu0 hTu

end LorentzSpacetimeC2

/-! ### `C¹` transfer between charts -/

theorem contDiffAt_chart_of_pref {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    (h : ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source) :
    ContDiffAt ℝ 1 (fun s => e (σ s)) t := by
  set c := chartAt E (σ t)
  have hτ : ContDiffAt ℝ 1 (transition c e) (c (σ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (σ t)) he
      (mem_transition_source (mem_chart_source E (σ t)) ht)).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hc (mem_chart_source E _))

theorem contDiffAt_pref_of_chart {σ : ℝ → X} {t : ℝ} (hc : ContinuousAt σ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : σ t ∈ e.source)
    (h : ContDiffAt ℝ 1 (fun s => e (σ s)) t) :
    ContDiffAt ℝ 1 (fun s => chartAt E (σ t) (σ s)) t := by
  have hτ : ContDiffAt ℝ 1 (transition e (chartAt E (σ t))) (e (σ t)) :=
    (transition_contDiffAt he (chart_mem_atlas E (σ t))
      (mem_transition_source ht (mem_chart_source E (σ t)))).of_le (by norm_num)
  exact (hτ.comp t h).congr_of_eventuallyEq (chart_curve_eventuallyEq hc ht)

end SingularityLab.Geometry
