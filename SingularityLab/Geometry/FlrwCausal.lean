import SingularityLab.Geometry.FlrwCurvature
import SingularityLab.Geometry.NullHalfAverage

/-!
# SG-13 C: chronology, complete causal genericity, conserved quantities, no complete causal
geodesic, the two averaged conditions and a local control geodesic on `S₂`

* `clock_lt_of_causalCurve`: along **every** piecewise `C¹` future causal curve (the library
  `IsCausalCurve`, any number of pieces) the clock `T = −e^{τ}` strictly increases: on each piece
  `τ′ = V⁰ < 0` (`isFutureVec_iff`).  Hence `isChronological` (no closed timelike curve).
* `tidalForm_self`: the actual tidal form
  `ρ_u(w,w) = e^{4τ}(−2|w⁰𝐮 − u⁰𝐰|² + 4e^{2τ}(|𝐮|²|𝐰|² − (𝐮·𝐰)²))`.
* `isGenericAt_of_ne`: **every** vector with `u⁰ ≠ 0` is generic (two transverse witnesses `w ⊥ u`,
  chosen according to whether `2e^{2τ}|𝐮|² = (u⁰)²`; the case `𝐮 = 0` is covered), via the library
  `isGenericVec_iff`; future causal vectors have `u⁰ < 0`, so `causalGeneric` holds for the
  original quantifier over all maximal causal geodesics and all maximal domains.
* Along any geodesic: `geod_momentum` (`Pᵢ = e^{4τ} xᵢ′` constant), `geod_energy`
  (`ε = e^{2τ}τ′² − e^{4τ}|𝐱′|²` constant), `clock_hasDerivAt`, `clock_deriv_sq`
  (`T′² = ε + |P|²/T⁴`).
* `no_complete_future_causal_geodesic`: there is **no** affinely parametrised future causal
  (timelike or null) geodesic defined on all of `ℝ`.  Proved from the geodesic equation and the
  conserved quantities only: `ε > 0` gives `T′ ≥ √ε`, `ε = 0` forces `|P| > 0` and
  `(T³)′ = 3|P|`; both contradict `T < 0` on `ℝ`.  No HP-type theorem is used.
* `timelikePlateauAverage` (therefore **vacuous**) and `nullHalfLinePlateauAverage` (from the
  pointwise NCC; its quantifier is also empty).
* `ctrl_geodesic`: `G(s) = (log(−s), 0, 0, 0)` is an actual unit future timelike affinely
  parametrised geodesic on `s < 0` — the local causal geodesics are not empty.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace Flrw

open ContinuousLinearMap Filter Topology Set
open Minkowski (E4 ev)
open PlaneWave (chartAt_apply vel_eq refl_mem_atlas)

/-! ### Chronology -/

theorem clock_lt_of_coord_lt {x y : E4} (h : y 0 < x 0) : clock x < clock y := by
  simp only [clock, neg_lt_neg_iff]; exact Real.exp_lt_exp.2 h

/-- On a future causal piece the time coordinate `τ` strictly decreases. -/
theorem coord_lt_of_piece {σ : ℝ → E4} {a b : ℝ}
    (h : LorentzSpacetime.IsPiece spacetime.CCone σ a b) : σ b 0 < σ a 0 := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt σ (deriv σ t) t := by
    intro t ht
    have h1 := (h.c1 t ht).2
    have e : (fun s => chartAt E4 (σ t) (σ s)) = σ := funext fun s => chartAt_apply _ _
    rw [e] at h1
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  have hneg : ∀ t ∈ Icc a b, deriv σ t 0 < 0 := by
    intro t ht
    have := (isFutureVec_iff (σ t) (vel σ t)).1 (h.cone t ht).2.2
    rwa [vel_eq] at this
  have hdc : ∀ t ∈ Icc a b, HasDerivAt (fun s => σ s 0) (deriv σ t 0) t :=
    fun t ht => hasDerivAt_pi.1 (hd t ht) 0
  have hanti : StrictAntiOn (fun s => σ s 0) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun t ht => (hdc t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hdc t ht').deriv]
    exact hneg t ht'
  exact hanti (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) h.lt

/-- **The clock strictly increases along every future causal curve** (piecewise `C¹`, any
number of pieces). -/
theorem clock_lt_of_causalCurve (c : ℝ → E4) (a b : ℝ) (h : spacetime.IsCausalCurve c a b) :
    clock (c a) < clock (c b) := by
  induction h with
  | piece σ hσ heq =>
    rw [heq (left_mem_Icc.2 hσ.lt.le), heq (right_mem_Icc.2 hσ.lt.le)]
    exact clock_lt_of_coord_lt (coord_lt_of_piece hσ)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Chronology** of `S₂`. -/
theorem isChronological : spacetime.IsChronological := by
  rintro x ⟨c, a, b, hc, hca, hcb⟩
  have := clock_lt_of_causalCurve c a b hc.causal
  rw [hca, hcb] at this
  exact lt_irrefl _ this

/-! ### Complete causal genericity -/

/-- **The actual tidal form** `ρ_u(w, w) = g(R(w,u)u, w)`. -/
theorem tidalForm_self (z u w : E4) : metric.tidalForm z u w w =
    Real.exp (4 * z 0) * (-2 * sdot (w 0 • u - u 0 • w) (w 0 • u - u 0 • w) +
      4 * Real.exp (2 * z 0) * (sdot u u * sdot w w - sdot u w ^ 2)) := by
  simp only [LorentzMetric.tidalForm, LorentzMetric.Rm, metric_g, g_apply, riem_eq]
  rw [exp4_eq]
  simp [Rf, sdot]
  ring

theorem exists_perp_spatial (v : E4) : ∃ w : E4, w 0 = 0 ∧ sdot v w = 0 ∧ 0 < sdot w w := by
  by_cases h : v 1 = 0 ∧ v 2 = 0
  · refine ⟨![0, 1, 0, 0], by simp, ?_, by simp [sdot]⟩
    simp [sdot, h.1]
  · refine ⟨![0, v 2, -v 1, 0], by simp, by simp [sdot]; ring, ?_⟩
    simp only [sdot]
    simp
    rcases not_and_or.1 h with h1 | h2
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v 2)]
    · have := pow_pos (abs_pos.2 h2) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (v 1)]

/-- **Every vector with non-zero time component is generic**, at every point. -/
theorem isGenericAt_of_ne (x v : E4) (hv : v 0 ≠ 0) : spacetime.IsGenericAt x v := by
  show (spacetime.met x).IsGenericVec (chartAt E4 x x) v
  rw [chartAt_apply, spacetime_met]
  have hv0 : v ≠ 0 := fun h => hv (by rw [h]; rfl)
  rw [metric.isGenericVec_iff (mem_univ x) hv0]
  have he2 := Real.exp_pos (2 * x 0)
  have he4 := Real.exp_pos (4 * x 0)
  have hv2 : 0 < v 0 ^ 2 := by positivity
  by_cases hA : 2 * Real.exp (2 * x 0) * sdot v v = v 0 ^ 2
  · -- the witness `w = (e^{2τ}|𝐯|², v⁰ 𝐯)` in the plane of `v`
    set S := sdot v v
    have hS : 0 < S := by
      rcases (sdot_self_nonneg v).lt_or_eq with h | h
      · exact h
      · have h0 : S = 0 := h.symm
        rw [h0] at hA; nlinarith
    set w : E4 := ![Real.exp (2 * x 0) * S, v 0 * v 1, v 0 * v 2, v 0 * v 3]
    refine ⟨w, w, ?_, ?_, ?_⟩
    · show g x v w = 0
      rw [g_apply, exp4_eq]; simp [w, S, sdot]; ring
    · show g x v w = 0
      rw [g_apply, exp4_eq]; simp [w, S, sdot]; ring
    · rw [tidalForm_self]
      have hval : Real.exp (4 * x 0) * (-2 * sdot (w 0 • v - v 0 • w) (w 0 • v - v 0 • w) +
          4 * Real.exp (2 * x 0) * (sdot v v * sdot w w - sdot v w ^ 2)) =
          Real.exp (4 * x 0) * (-2 * (Real.exp (2 * x 0) * S - v 0 ^ 2) ^ 2 * S) := by
        simp [w, S, sdot]; ring
      rw [hval]
      have hne : Real.exp (2 * x 0) * S - v 0 ^ 2 ≠ 0 := by nlinarith
      have := pow_pos (abs_pos.2 hne) 2
      rw [sq_abs] at this
      exact mul_ne_zero he4.ne' (by nlinarith)
  · -- a spatial witness orthogonal to `𝐯`
    obtain ⟨w, hw0, hvw, hww⟩ := exists_perp_spatial v
    refine ⟨w, w, ?_, ?_, ?_⟩
    · show g x v w = 0
      rw [g_apply, hw0, hvw]; ring
    · show g x v w = 0
      rw [g_apply, hw0, hvw]; ring
    · rw [tidalForm_self]
      have hval : Real.exp (4 * x 0) * (-2 * sdot (w 0 • v - v 0 • w) (w 0 • v - v 0 • w) +
          4 * Real.exp (2 * x 0) * (sdot v v * sdot w w - sdot v w ^ 2)) =
          Real.exp (4 * x 0) * (2 * sdot w w * (2 * Real.exp (2 * x 0) * sdot v v - v 0 ^ 2)) := by
        rw [hvw]; simp only [sdot] at hww ⊢; simp [hw0]; ring
      rw [hval]
      exact mul_ne_zero he4.ne' (mul_ne_zero (by positivity) (sub_ne_zero.2 hA))

theorem isGenericAt_of_cCone (x v : E4) (hv : spacetime.CCone x v) :
    spacetime.IsGenericAt x v :=
  isGenericAt_of_ne x v ((isFutureVec_iff x v).1 hv.2.2).ne

/-- **Causal genericity of `S₂`** (original quantifier: every maximal geodesic with future causal
velocity, on its actual maximal domain). -/
theorem causalGeneric : spacetime.CausalGeneric := by
  intro G D hmax hC
  obtain ⟨t, ht⟩ := hmax.1.2.2.1
  exact ⟨t, ht, isGenericAt_of_cCone _ _ (hC t ht)⟩

/-! ### Geodesic equations and conserved quantities -/

theorem isSpacetimeGeodesic_iff (G : ℝ → E4) (I : Set ℝ) :
    spacetime.IsSpacetimeGeodesic G I ↔ metric.IsGeodesic G I := by
  constructor
  · intro h
    exact LorentzSpacetime.IsSpacetimeGeodesic.chart spacetime h refl_mem_atlas h.1 h.2.1
      h.2.2.1 subset_rfl fun _ _ => mem_univ _
  · intro h
    exact ⟨h.isOpen, h.isPreconnected, h.nonempty, fun _ ht =>
      ⟨OpenPartialHomeomorph.refl E4, refl_mem_atlas, I, ht, subset_rfl, fun _ _ => mem_univ _,
        h⟩⟩

theorem hasDerivAt_coord {G : ℝ → E4} {I : Set ℝ} (h : metric.IsGeodesic G I) {t : ℝ}
    (ht : t ∈ I) (k : Fin 4) : HasDerivAt (fun s => G s k) (deriv G t k) t :=
  hasDerivAt_pi.1 (h.hasDerivAt t ht) k

theorem hasDerivAt_deriv_coord {G : ℝ → E4} {I : Set ℝ} (h : metric.IsGeodesic G I) {t : ℝ}
    (ht : t ∈ I) (k : Fin 4) :
    HasDerivAt (fun s => deriv G s k) (-(Gam (G t) (deriv G t) (deriv G t) k)) t := by
  have h1 := hasDerivAt_pi.1 (h.hasDerivAt_deriv t ht) k
  rwa [Pi.neg_apply, Γ_eq] at h1

theorem hasDerivAt_momentum {G : ℝ → E4} {I : Set ℝ} (h : metric.IsGeodesic G I) (i : Fin 3)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => Real.exp (4 * G s 0) * deriv G s i.succ) 0 t := by
  have h0 := hasDerivAt_coord h ht 0
  have hx := hasDerivAt_deriv_coord h ht i.succ
  have hE := (h0.const_mul 4).exp
  have hP := hE.mul hx
  refine hP.congr_deriv ?_
  simp only [Gam]
  fin_cases i <;> simp <;> ring

/-- **Conserved momenta** `Pᵢ = e^{4τ} xᵢ′`. -/
theorem geod_momentum (G : ℝ → E4) (I : Set ℝ) (hG : spacetime.IsSpacetimeGeodesic G I)
    (i : Fin 3) : ∀ s ∈ I, ∀ t ∈ I,
      Real.exp (4 * G s 0) * deriv G s i.succ = Real.exp (4 * G t 0) * deriv G t i.succ := by
  intro s hs t ht
  have h := (isSpacetimeGeodesic_iff G I).1 hG
  exact h.isOpen.is_const_of_deriv_eq_zero h.isPreconnected
    (fun u hu => (hasDerivAt_momentum h i hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hasDerivAt_momentum h i hu).deriv) hs ht

theorem gA_eq (G : ℝ → E4) (s : ℝ) :
    spacetime.gA G (vel G) (vel G) s =
      -Real.exp (2 * G s 0) * (deriv G s 0 * deriv G s 0) +
        Real.exp (4 * G s 0) * sdot (deriv G s) (deriv G s) := by
  simp only [LorentzSpacetime.gA]
  rw [met_g_apply, g_apply, vel_eq]

/-- **Conserved energy** `ε = e^{2τ}τ′² − e^{4τ}|𝐱′|² = −g(G′, G′)`. -/
theorem geod_energy (G : ℝ → E4) (I : Set ℝ) (hG : spacetime.IsSpacetimeGeodesic G I) :
    ∀ s ∈ I, ∀ t ∈ I,
      Real.exp (2 * G s 0) * deriv G s 0 ^ 2 - Real.exp (4 * G s 0) * sdot (deriv G s) (deriv G s) =
        Real.exp (2 * G t 0) * deriv G t 0 ^ 2 -
          Real.exp (4 * G t 0) * sdot (deriv G t) (deriv G t) := by
  intro s hs t ht
  have h := LorentzSpacetime.IsSpacetimeGeodesic.gA_vel_const spacetime hG hs ht
  rw [gA_eq, gA_eq] at h
  linear_combination (-1 : ℝ) * h

theorem clock_hasDerivAt (G : ℝ → E4) (I : Set ℝ) (hG : spacetime.IsSpacetimeGeodesic G I) :
    ∀ s ∈ I, HasDerivAt (fun u => clock (G u)) (-Real.exp (G s 0) * deriv G s 0) s := by
  intro s hs
  have h := (isSpacetimeGeodesic_iff G I).1 hG
  have := (hasDerivAt_coord h hs 0).exp.neg
  simp only [clock]
  exact this.congr_deriv (by ring)

/-- `T′² = ε + |P|²/T⁴` (pointwise algebraic form). -/
theorem clock_deriv_sq (G : ℝ → E4) (s : ℝ) :
    (-Real.exp (G s 0) * deriv G s 0) ^ 2 =
      (Real.exp (2 * G s 0) * deriv G s 0 ^ 2 -
          Real.exp (4 * G s 0) * sdot (deriv G s) (deriv G s)) +
        (∑ i : Fin 3, (Real.exp (4 * G s 0) * deriv G s i.succ) ^ 2) / clock (G s) ^ 4 := by
  have hc : clock (G s) ^ 4 = Real.exp (4 * G s 0) := by
    rw [clock, show (-Real.exp (G s 0)) ^ 4 = Real.exp (G s 0) ^ 4 by ring, exp_four]
  rw [hc, mul_pow, neg_sq, exp_sq, Fin.sum_univ_three]
  have he := (Real.exp_pos (4 * G s 0)).ne'
  simp only [sdot]
  field_simp
  have e3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3]
  ring

/-! ### No complete future causal geodesic -/

/-- A function on `ℝ` with derivative `≥ c > 0` cannot stay negative. -/
theorem false_of_deriv_ge {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, c ≤ f' s) (hneg : ∀ s, f s < 0) : False := by
  have hd : Differentiable ℝ f := fun s => (hf s).differentiableAt
  have key := mul_sub_le_image_sub_of_le_deriv hd (C := c)
    (fun s => by rw [(hf s).deriv]; exact hf' s) (show (0 : ℝ) ≤ -f 0 / c + 1 by
      have := hneg 0
      have : 0 ≤ -f 0 / c := div_nonneg (by linarith) hc.le
      linarith)
  have h1 := hneg (-f 0 / c + 1)
  have h2 : c * (-f 0 / c + 1 - 0) = -f 0 + c := by field_simp; ring
  linarith

/-- **No affinely parametrised future causal geodesic of `S₂` is defined on all of `ℝ`**, proved
from the geodesic equation and its conserved quantities (no HP-type theorem). -/
theorem no_complete_future_causal_geodesic (G : ℝ → E4)
    (hG : spacetime.IsSpacetimeGeodesic G univ) (hC : ∀ t, spacetime.CCone (G t) (vel G t)) :
    False := by
  -- notation
  set ε := Real.exp (2 * G 0 0) * deriv G 0 0 ^ 2 -
    Real.exp (4 * G 0 0) * sdot (deriv G 0) (deriv G 0) with hε
  set K := ∑ i : Fin 3, (Real.exp (4 * G 0 0) * deriv G 0 i.succ) ^ 2 with hK
  have hfut : ∀ s, deriv G s 0 < 0 := fun s => by
    have := (isFutureVec_iff (G s) (vel G s)).1 (hC s).2.2
    rwa [vel_eq] at this
  have hT : ∀ s, HasDerivAt (fun u => clock (G u)) (-Real.exp (G s 0) * deriv G s 0) s :=
    fun s => clock_hasDerivAt G univ hG s (mem_univ s)
  have hTpos : ∀ s, 0 < -Real.exp (G s 0) * deriv G s 0 := fun s => by
    have := Real.exp_pos (G s 0); have := hfut s; nlinarith
  have hsq : ∀ s, (-Real.exp (G s 0) * deriv G s 0) ^ 2 = ε + K / clock (G s) ^ 4 := by
    intro s
    rw [clock_deriv_sq G s, geod_energy G univ hG s (mem_univ s) 0 (mem_univ 0)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      rw [geod_momentum G univ hG i s (mem_univ s) 0 (mem_univ 0)]
  have hε0 : 0 ≤ ε := by
    have h1 := (hC 0).2.1
    have h2 := gA_eq G 0
    simp only [LorentzSpacetime.gA] at h2
    rw [h2] at h1
    rw [hε]; nlinarith
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc4 : ∀ s, 0 < clock (G s) ^ 4 := fun s =>
    Even.pow_pos (by decide) (clock_neg (G s)).ne
  rcases hε0.lt_or_eq with hεp | hεz
  · -- timelike: `T′ ≥ √ε`
    refine false_of_deriv_ge (Real.sqrt_pos.2 hεp) hT (fun s => ?_) (fun s => clock_neg (G s))
    have h1 : ε ≤ (-Real.exp (G s 0) * deriv G s 0) ^ 2 := by
      rw [hsq s]; have := div_nonneg hK0 (hc4 s).le; linarith
    calc Real.sqrt ε ≤ Real.sqrt ((-Real.exp (G s 0) * deriv G s 0) ^ 2) := Real.sqrt_le_sqrt h1
      _ = -Real.exp (G s 0) * deriv G s 0 := Real.sqrt_sq (hTpos s).le
  · -- null: `K > 0` and `(T³)′ = 3√K`
    have hKp : 0 < K := by
      rcases hK0.lt_or_eq with h | h
      · exact h
      · exfalso
        have := hsq 0
        rw [← hεz, ← h, zero_div, add_zero] at this
        have := hTpos 0
        nlinarith
    have hprod : ∀ s, clock (G s) ^ 2 * (-Real.exp (G s 0) * deriv G s 0) = Real.sqrt K := by
      intro s
      have hpos : 0 < clock (G s) ^ 2 * (-Real.exp (G s 0) * deriv G s 0) :=
        mul_pos (Even.pow_pos (by decide) (clock_neg (G s)).ne) (hTpos s)
      have hsq' : (clock (G s) ^ 2 * (-Real.exp (G s 0) * deriv G s 0)) ^ 2 = K := by
        have h4 : (clock (G s) ^ 2) ^ 2 = clock (G s) ^ 4 := by ring
        rw [mul_pow, hsq s, ← hεz, zero_add, h4]
        have := (hc4 s).ne'
        field_simp
        exact div_self (clock_neg (G s)).ne
      rw [← hsq', Real.sqrt_sq hpos.le]
    have hT3 : ∀ s, HasDerivAt (fun u => clock (G u) ^ 3) (3 * Real.sqrt K) s := by
      intro s
      have := (hT s).pow 3
      refine this.congr_deriv ?_
      rw [← hprod s]; push_cast; ring
    refine false_of_deriv_ge (by positivity : (0 : ℝ) < 3 * Real.sqrt K) hT3 (fun _ => le_rfl)
      (fun s => ?_)
    have := clock_neg (G s)
    exact Odd.pow_neg (by decide) this

theorem no_complete_future_timelike_geodesic :
    ¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧ ∀ t, spacetime.TCone (G t) (vel G t) :=
  fun ⟨G, hG, hT⟩ => no_complete_future_causal_geodesic G hG fun t => (hT t).cCone spacetime

theorem no_complete_future_null_geodesic :
    ¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧
      (∀ t, spacetime.CCone (G t) (vel G t)) ∧ ∀ t, spacetime.gA G (vel G) (vel G) t = 0 :=
  fun ⟨G, hG, hC, _⟩ => no_complete_future_causal_geodesic G hG hC

/-! ### The two averaged conditions -/

/-- **Timelike plateau average on `S₂`** — **vacuous**: there is no complete future timelike
geodesic (`no_complete_future_causal_geodesic`). -/
theorem timelikePlateauAverage : spacetime.TimelikePlateauAverage := fun G hG hT =>
  (no_complete_future_causal_geodesic G hG fun t => (hT t).cCone spacetime).elim

/-- **Null half-line plateau average on `S₂`**, from the pointwise NCC (its quantifier is also
empty: `no_complete_future_null_geodesic`). -/
theorem nullHalfLinePlateauAverage : spacetime.NullHalfLinePlateauAverage :=
  nullRicciConvergence.nullHalfLinePlateauAverage

/-! ### A local (non-empty) control geodesic -/

/-- Velocity of the control curve. -/
noncomputable def ctrlV (s : ℝ) : E4 := ![s⁻¹, 0, 0, 0]

theorem hasDerivAt_ctrlG {s : ℝ} (hs : s < 0) : HasDerivAt ctrlG (ctrlV s) s := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · show HasDerivAt (fun u => Real.log (-u)) s⁻¹ s
    have h := ((Real.hasDerivAt_log (by linarith : -s ≠ 0)).comp s (hasDerivAt_neg s))
    refine h.congr_deriv ?_
    field_simp
  all_goals exact hasDerivAt_const _ _

theorem deriv_ctrlG {s : ℝ} (hs : s < 0) : deriv ctrlG s = ctrlV s := (hasDerivAt_ctrlG hs).deriv

theorem exp_two_log {s : ℝ} (hs : s ≠ 0) : Real.exp (2 * Real.log s) = s ^ 2 := by
  rw [two_mul, Real.exp_add, ← Real.log_abs, Real.exp_log (abs_pos.2 hs), ← sq, sq_abs]

/-- **`G(s) = (log(−s), 0, 0, 0)` is an actual unit future timelike geodesic on `s < 0`.** -/
theorem ctrl_geodesic : spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧
    ∀ s ∈ Iio (0 : ℝ), spacetime.TCone (ctrlG s) (vel ctrlG s) ∧
      spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1 := by
  have hgeo : metric.IsGeodesic ctrlG (Iio 0) := by
    refine ⟨isOpen_Iio, isPreconnected_Iio, ⟨-1, by norm_num⟩, fun _ _ => mem_univ _,
      fun t ht => by rw [deriv_ctrlG ht]; exact hasDerivAt_ctrlG ht, fun t ht => ?_⟩
    have hev : deriv ctrlG =ᶠ[𝓝 t] ctrlV :=
      Filter.mem_of_superset (isOpen_Iio.mem_nhds ht) fun s hs => deriv_ctrlG hs
    have ht0 : t ≠ 0 := (show t < 0 from ht).ne
    have hV : HasDerivAt ctrlV ![-(t ^ 2)⁻¹, 0, 0, 0] t := by
      rw [hasDerivAt_pi]
      intro k
      fin_cases k
      · exact hasDerivAt_inv ht0
      all_goals exact hasDerivAt_const _ _
    have h := hV.congr_of_eventuallyEq hev
    rw [deriv_ctrlG ht, Γ_eq]
    convert h using 1
    ext k
    fin_cases k <;> (simp [Gam, ctrlV, sdot]; try field_simp)
  refine ⟨(isSpacetimeGeodesic_iff _ _).2 hgeo, fun s hs => ?_⟩
  have hs' : s < 0 := hs
  have hgA : spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1 := by
    rw [gA_eq, deriv_ctrlG hs']
    simp [ctrlV, ctrlG, sdot, exp_two_log hs'.ne]
    field_simp
    exact div_self hs'.ne
  refine ⟨⟨?_, ?_⟩, hgA⟩
  · rw [show (spacetime.met (ctrlG s)).g (chartAt E4 (ctrlG s) (ctrlG s)) (vel ctrlG s)
        (vel ctrlG s) = spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s from rfl, hgA]
    norm_num
  · rw [isFutureVec_iff, vel_eq, deriv_ctrlG hs']
    simp [ctrlV]; exact hs'

end Flrw

end SingularityLab.Geometry
