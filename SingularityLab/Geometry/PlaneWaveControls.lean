import SingularityLab.Geometry.PlaneWaveAverage

/-!
# SG-07 D: actual complete curves, negative Ricci, non-genericity and the strictness root

On the actual plane wave `S_q` (any smooth `q`) the three straight lines on the axis
`x = y = 0` (where `H = 0` and `Γ = 0`)

  `γT(s) = (s, s/2, 0, 0)`,  `γN(s) = (s, 0, 0, 0)`,  `γK(s) = (0, s, 0, 0)`

are geodesics on all of `ℝ` (hence maximal): `γT` future timelike with `g(γT′, γT′) = −1`, `γN`
and `γK` non-zero future null.  Future-directedness comes from the actual time field `τ`:
on the axis `g(τ, γT′) = −1`, `g(τ, γN′) = −1/2`, `g(τ, γK′) = −1`.

* `ricA_gamN`, `ricA_gamT`: the actual integrands `Ric(γN′, γN′) = Ric(γT′, γT′) = q(s)`.
* For `q = controlP` (`controlP 0 = −1`): at the origin `Ric(∂_u, ∂_u) = −1` with `∂_u` future
  null and `Ric(∂_u + ½∂_v, ∂_u + ½∂_v) = −1` with `∂_u + ½∂_v` future timelike, so the pointwise
  NCC, TCC and full Ricci convergence fail (`controlP_not_nullRicciConvergence`, …).
* **Non-genericity** (any `q`): `∂_v` is parallel along every curve (`covD_ev_one`), the actual
  curvature has `R(a, b) ∂_v = 0` (`riem_ev_one`), so the tidal form and the genericity tensor in
  direction `∂_v` vanish (`tidalForm_vK`, `genTensor_vK`); no point of the maximal null line `γK`
  is generic and `¬ S_q.CausalGeneric` (`not_causalGeneric`).
* Negative control `q ≡ −1`: `γN`, `γT` stay complete geodesics with `ricA ≡ −1`, so
  `NullHalfLinePlateauAverage` and `TimelikePlateauAverage` both fail (`negOne_not_*`).
* `planeWave_curvature_pair_strictness`: the conjunction for `S_controlP` (layer 2a only: the
  actual pure-curvature-condition pair; the package with genericity and the full singularity
  premise package remain open — this example is proved **not** generic).
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace PlaneWave

open Set MatrixODE
open Minkowski (E4 ev)

variable {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)

/-! ### The three axis lines -/

/-- `∂_u + ½ ∂_v`. -/
noncomputable def vT : E4 := ![1, 1 / 2, 0, 0]
/-- `∂_u`. -/
noncomputable def vN : E4 := ![1, 0, 0, 0]
/-- `∂_v`. -/
noncomputable def vK : E4 := ![0, 1, 0, 0]

/-- `γT(s) = (s, s/2, 0, 0)`. -/
noncomputable def gamT (s : ℝ) : E4 := s • vT
/-- `γN(s) = (s, 0, 0, 0)`. -/
noncomputable def gamN (s : ℝ) : E4 := s • vN
/-- `γK(s) = (0, s, 0, 0)`. -/
noncomputable def gamK (s : ℝ) : E4 := s • vK

theorem vK_eq_ev : vK = ev 1 := by
  ext i; fin_cases i <;> simp [vK, ev]

theorem vN_ne_zero : vN ≠ 0 := fun h => by
  have := congrFun h 0; simp [vN] at this

theorem vK_ne_zero : vK ≠ 0 := fun h => by
  have := congrFun h 1; simp [vK] at this

theorem H_axis {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : H q x = 0 := by
  simp [H, h2, h3]

theorem isGeodesic_line {v : E4} (h2 : v 2 = 0) (h3 : v 3 = 0) :
    (metric q hq).IsGeodesic (fun s : ℝ => s • v) univ := by
  have h := isGeodesic_axisLine hq (p := 0) (V := v) rfl rfl h2 h3
  simpa only [zero_add] using h

theorem deriv_line (v : E4) (t : ℝ) : deriv (fun s : ℝ => s • v) t = v := by
  have : HasDerivAt (fun s : ℝ => s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
  exact this.deriv

theorem vel_line (v : E4) (t : ℝ) : vel (E := E4) (fun s : ℝ => s • v) t = v := by
  rw [vel_eq, deriv_line]

theorem isMaximal_line {v : E4} (h2 : v 2 = 0) (h3 : v 3 = 0) :
    (spacetime q hq).IsMaximalSpacetimeGeodesic (fun s : ℝ => s • v) univ :=
  ⟨isSpacetimeGeodesic_of_isGeodesic hq (isGeodesic_line hq h2 h3), fun _ _ _ _ _ => subset_univ _⟩

theorem line_two (v : E4) (s : ℝ) (h2 : v 2 = 0) : (s • v) 2 = 0 := by simp [h2]
theorem line_three (v : E4) (s : ℝ) (h3 : v 3 = 0) : (s • v) 3 = 0 := by simp [h3]

theorem isMaximal_gamT : (spacetime q hq).IsMaximalSpacetimeGeodesic gamT univ :=
  isMaximal_line hq (v := vT) (by simp [vT]) (by simp [vT])
theorem isMaximal_gamN : (spacetime q hq).IsMaximalSpacetimeGeodesic gamN univ :=
  isMaximal_line hq (v := vN) (by simp [vN]) (by simp [vN])
theorem isMaximal_gamK : (spacetime q hq).IsMaximalSpacetimeGeodesic gamK univ :=
  isMaximal_line hq (v := vK) (by simp [vK]) (by simp [vK])

theorem vel_gamT (t : ℝ) : vel (E := E4) gamT t = vT := vel_line vT t
theorem vel_gamN (t : ℝ) : vel (E := E4) gamN t = vN := vel_line vN t
theorem vel_gamK (t : ℝ) : vel (E := E4) gamK t = vK := vel_line vK t

/-! ### Causal character and time orientation on the axis -/

theorem g_axis {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) (V W : E4) :
    g q x V W = -(V 0 * W 1) - V 1 * W 0 + V 2 * W 2 + V 3 * W 3 := by
  rw [g_apply, H_axis h2 h3]; ring

theorem tau_axis {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : tau q x = vT := by
  ext i; fin_cases i <;> simp [vT, H_axis h2 h3]

theorem tCone_vT {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : (spacetime q hq).TCone x vT := by
  refine ⟨?_, ?_⟩
  · rw [met_g_apply, g_axis h2 h3]; simp [vT]
  · show ((spacetime q hq).met x).g (chartAt E4 x x) ((spacetime q hq).timeAt x) vT < 0
    rw [met_g_apply, timeAt_eq, tau_axis h2 h3, g_axis h2 h3]; simp [vT]

theorem g_vT_self {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x vT vT = -1 := by
  rw [g_axis h2 h3]; simp [vT]; norm_num

theorem g_tau_vT {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x (tau q x) vT = -1 := by
  rw [tau_axis h2 h3, g_vT_self h2 h3]

theorem g_tau_vN {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x (tau q x) vN = -1 / 2 := by
  rw [tau_axis h2 h3, g_axis h2 h3]; simp [vT, vN]; norm_num

theorem g_tau_vK {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x (tau q x) vK = -1 := by
  rw [tau_axis h2 h3, g_axis h2 h3]; simp [vT, vK]

theorem g_vN_self {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x vN vN = 0 := by
  rw [g_axis h2 h3]; simp [vN]

theorem g_vK_self {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : g q x vK vK = 0 := by
  rw [g_axis h2 h3]; simp [vK]

theorem isFutureVec_iff (x v : E4) :
    (spacetime q hq).IsFutureVec x v ↔ g q x (tau q x) v < 0 := by
  show ((spacetime q hq).met x).g (chartAt E4 x x) ((spacetime q hq).timeAt x) v < 0 ↔ _
  rw [met_g_apply, timeAt_eq]

theorem cCone_vN {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : (spacetime q hq).CCone x vN :=
  ⟨vN_ne_zero, by rw [met_g_apply, g_vN_self h2 h3], (isFutureVec_iff hq x vN).2
    (by rw [g_tau_vN h2 h3]; norm_num)⟩

theorem cCone_vK {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : (spacetime q hq).CCone x vK :=
  ⟨vK_ne_zero, by rw [met_g_apply, g_vK_self h2 h3], (isFutureVec_iff hq x vK).2
    (by rw [g_tau_vK h2 h3]; norm_num)⟩

theorem gamT_two (t : ℝ) : gamT t 2 = 0 := line_two vT t (by simp [vT])
theorem gamT_three (t : ℝ) : gamT t 3 = 0 := line_three vT t (by simp [vT])
theorem gamN_two (t : ℝ) : gamN t 2 = 0 := line_two vN t (by simp [vN])
theorem gamN_three (t : ℝ) : gamN t 3 = 0 := line_three vN t (by simp [vN])
theorem gamK_two (t : ℝ) : gamK t 2 = 0 := line_two vK t (by simp [vK])
theorem gamK_three (t : ℝ) : gamK t 3 = 0 := line_three vK t (by simp [vK])

/-- `γT` is future timelike along all of `ℝ`, with `g(γT′, γT′) = −1` and `g(τ, γT′) = −1`. -/
theorem gamT_timelike (t : ℝ) : (spacetime q hq).TCone (gamT t) (vel gamT t) ∧
    (spacetime q hq).gA gamT (vel gamT) (vel gamT) t = -1 ∧
    g q (gamT t) (tau q (gamT t)) (vel gamT t) = -1 := by
  rw [gA_eq, vel_gamT]
  exact ⟨tCone_vT hq (gamT_two t) (gamT_three t), g_vT_self (gamT_two t) (gamT_three t),
    g_tau_vT (gamT_two t) (gamT_three t)⟩

/-- `γN` is non-zero future null along all of `ℝ`, with `g(τ, γN′) = −1/2`. -/
theorem gamN_null (t : ℝ) : (spacetime q hq).CCone (gamN t) (vel gamN t) ∧
    (spacetime q hq).gA gamN (vel gamN) (vel gamN) t = 0 ∧
    g q (gamN t) (tau q (gamN t)) (vel gamN t) = -1 / 2 := by
  rw [gA_eq, vel_gamN]
  exact ⟨cCone_vN hq (gamN_two t) (gamN_three t), g_vN_self (gamN_two t) (gamN_three t),
    g_tau_vN (gamN_two t) (gamN_three t)⟩

/-- `γK` is non-zero future null along all of `ℝ`, with `g(τ, γK′) = −1`. -/
theorem gamK_null (t : ℝ) : (spacetime q hq).CCone (gamK t) (vel gamK t) ∧
    (spacetime q hq).gA gamK (vel gamK) (vel gamK) t = 0 ∧
    g q (gamK t) (tau q (gamK t)) (vel gamK t) = -1 := by
  rw [gA_eq, vel_gamK]
  exact ⟨cCone_vK hq (gamK_two t) (gamK_three t), g_vK_self (gamK_two t) (gamK_three t),
    g_tau_vK (gamK_two t) (gamK_three t)⟩

/-! ### The actual curvature integrands along the lines -/

theorem ricA_gamN (t : ℝ) : (spacetime q hq).ricA gamN t = q t := by
  rw [ricA_eq hq, ← vel_eq, vel_gamN]; simp [gamN, vN]

theorem ricA_gamT (t : ℝ) : (spacetime q hq).ricA gamT t = q t := by
  rw [ricA_eq hq, ← vel_eq, vel_gamT]; simp [gamT, vT]

theorem ricA_gamK (t : ℝ) : (spacetime q hq).ricA gamK t = 0 := by
  rw [ricA_eq hq, ← vel_eq, vel_gamK]; simp [vK]

/-! ### Non-genericity -/

/-- `∂_v` is parallel along every curve: `D_t ∂_v = Γ(γ′, ∂_v) = 0`. -/
theorem covD_ev_one (γ : ℝ → E4) (t : ℝ) : (metric q hq).covD γ (fun _ => ev 1) t = 0 := by
  simp [LorentzMetric.covD, Γ_ev_one hq]

/-- The actual tidal form in the direction `∂_v` vanishes. -/
theorem tidalForm_vK (x a b : E4) : (metric q hq).tidalForm x vK a b = 0 := by
  simp [LorentzMetric.tidalForm, LorentzMetric.Rm, vK_eq_ev, riem_ev_one hq]

/-- The actual genericity tensor in the direction `∂_v` vanishes. -/
theorem genTensor_vK (x a b c d : E4) : (metric q hq).genTensor x vK a b c d = 0 := by
  simp [LorentzMetric.genTensor, tidalForm_vK hq]

theorem not_isGenericAt_vK (x : E4) : ¬ (spacetime q hq).IsGenericAt x vK := by
  rintro ⟨a, b, c, d, h⟩
  exact h (genTensor_vK hq _ a b c d)

/-- No point of the maximal null line `γK` is generic. -/
theorem gamK_not_generic (t : ℝ) : ¬ (spacetime q hq).IsGenericAt (gamK t) (vel gamK t) := by
  rw [vel_gamK]; exact not_isGenericAt_vK hq _

/-- **The plane wave is not causally generic** (any smooth profile `q`). -/
theorem not_causalGeneric : ¬ (spacetime q hq).CausalGeneric := fun h => by
  obtain ⟨t, -, ht⟩ := h gamK univ (isMaximal_gamK hq) fun t _ => (gamK_null hq t).1
  exact gamK_not_generic hq t ht

/-! ### Negative pointwise Ricci for `q = controlP` -/

theorem ricci_origin (v : E4) :
    ((spacetime q hq).met 0).ricci (chartAt E4 (0 : E4) 0) v v = q 0 * v 0 ^ 2 := by
  rw [met_ricci hq]; simp; ring

theorem controlP_ricci_vN :
    ((spacetime controlP contDiff_controlP).met 0).ricci (chartAt E4 (0 : E4) 0) vN vN = -1 := by
  rw [ricci_origin, controlP_zero]; simp [vN]

theorem controlP_ricci_vT :
    ((spacetime controlP contDiff_controlP).met 0).ricci (chartAt E4 (0 : E4) 0) vT vT = -1 := by
  rw [ricci_origin, controlP_zero]; simp [vT]

theorem controlP_not_nullRicciConvergence :
    ¬ (spacetime controlP contDiff_controlP).NullRicciConvergence := fun h => by
  have h1 := h 0 vN (cCone_vN contDiff_controlP (x := 0) rfl rfl)
    (by rw [met_g_apply, g_vN_self (x := 0) rfl rfl])
  rw [controlP_ricci_vN] at h1
  norm_num at h1

theorem controlP_not_timelikeRicciConvergence :
    ¬ (spacetime controlP contDiff_controlP).TimelikeRicciConvergence := fun h => by
  have h1 := h 0 vT (tCone_vT contDiff_controlP (x := 0) rfl rfl)
  rw [controlP_ricci_vT] at h1
  norm_num at h1

theorem controlP_not_ricciConvergence :
    ¬ (spacetime controlP contDiff_controlP).RicciConvergence := fun h => by
  have h1 := h 0 vN (cCone_vN contDiff_controlP (x := 0) rfl rfl)
  rw [controlP_ricci_vN] at h1
  norm_num at h1

/-! ### Negative control `q ≡ −1` -/

theorem le_integral_bumpAt_sq {a R : ℝ} (hR : 0 < R) :
    R ≤ ∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 := by
  have hf : Continuous fun t => bumpAt a R t ^ 2 := (continuous_bumpAt a R).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a (a + R))
    (hf.intervalIntegrable (a + R) _)]
  have hA : ∫ t in a..(a + R), bumpAt a R t ^ 2 = R := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
    · simp
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only
    rw [bumpAt_eq_one hR (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]), one_pow]
  have hB : 0 ≤ ∫ t in (a + R)..(a + 2 * R), bumpAt a R t ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  linarith

theorem halfQ_negOne_le {a R : ℝ} (hR : 0 < R) : halfQ (fun _ => -1) a R ≤ -R := by
  have e : halfQ (fun _ => -1) a R = -∫ t in a..(a + 2 * R), bumpAt a R t ^ 2 := by
    rw [halfQ, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by simp
  rw [e]; linarith [le_integral_bumpAt_sq (a := a) hR]

theorem not_forwardHalf_negOne : ¬ ForwardHalfPlateauAverage fun _ => (-1 : ℝ) := fun h => by
  obtain ⟨R₀, hR₀, hR⟩ := h 0 1 one_pos
  have h1 := hR (R₀ + 1) (by linarith)
  have h2 := halfQ_negOne_le (a := 0) (R := R₀ + 1) (by linarith)
  linarith

theorem not_plateauAverage_negOne : ¬ PlateauAverageNonneg fun _ => (-1 : ℝ) := fun h => by
  obtain ⟨R₀, hR₀, hR⟩ := h 0 1 one_pos
  have h1 := hR (R₀ + 1) (by linarith)
  rw [plateauQ_eq_halfQ_add (fun s t => intervalIntegrable_const)] at h1
  have h2 := halfQ_negOne_le (a := 0) (R := R₀ + 1) (by linarith)
  have h3 := halfQ_negOne_le (a := -0) (R := R₀ + 1) (by linarith)
  linarith

/-- The constant profile `q ≡ −1` (smooth). -/
theorem contDiff_negOne : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => (-1 : ℝ) := contDiff_const

/-- **Negative control**: for `q ≡ −1` the complete null line `γN` has `ricA ≡ −1`, so the null
half-line condition fails. -/
theorem negOne_not_nullHalfLinePlateauAverage :
    ¬ (spacetime (fun _ => -1) contDiff_negOne).NullHalfLinePlateauAverage := fun h => by
  have h1 := h gamN (isMaximal_gamN contDiff_negOne).1 (fun t => (gamN_null contDiff_negOne t).1)
    fun t => (gamN_null contDiff_negOne t).2.1
  have e : (spacetime (fun _ => -1) contDiff_negOne).ricA gamN = fun _ => -1 :=
    funext fun t => ricA_gamN contDiff_negOne t
  rw [e] at h1
  exact not_forwardHalf_negOne h1.1

/-- **Negative control**: for `q ≡ −1` the complete timelike line `γT` has `ricA ≡ −1`, so the
timelike plateau-average condition fails. -/
theorem negOne_not_timelikePlateauAverage :
    ¬ (spacetime (fun _ => -1) contDiff_negOne).TimelikePlateauAverage := fun h => by
  have h1 := h gamT (isMaximal_gamT contDiff_negOne).1 fun t => (gamT_timelike contDiff_negOne t).1
  have e : (spacetime (fun _ => -1) contDiff_negOne).ricA gamT = fun _ => -1 :=
    funext fun t => ricA_gamT contDiff_negOne t
  rw [e] at h1
  exact not_plateauAverage_negOne h1

/-! ### The strictness root (layer 2a) -/

/-- **Actual pure-curvature-condition strictness (layer 2a).**  On the actual `controlP` plane
wave: both averaged conditions hold, the pointwise NCC, TCC and full Ricci convergence fail; the
complete timelike line `γT` and null line `γN` realise the negative value `ricA = −1` at `s = 0`;
the maximal null line `γK` has no generic point, so the space-time is **not** causally generic. -/
theorem planeWave_curvature_pair_strictness :
    (spacetime controlP contDiff_controlP).TimelikePlateauAverage ∧
    (spacetime controlP contDiff_controlP).NullHalfLinePlateauAverage ∧
    ¬ (spacetime controlP contDiff_controlP).NullRicciConvergence ∧
    ¬ (spacetime controlP contDiff_controlP).TimelikeRicciConvergence ∧
    ¬ (spacetime controlP contDiff_controlP).RicciConvergence ∧
    ((spacetime controlP contDiff_controlP).IsMaximalSpacetimeGeodesic gamT univ ∧
      (∀ t, (spacetime controlP contDiff_controlP).TCone (gamT t) (vel gamT t)) ∧
      (spacetime controlP contDiff_controlP).ricA gamT 0 = -1) ∧
    ((spacetime controlP contDiff_controlP).IsMaximalSpacetimeGeodesic gamN univ ∧
      (∀ t, (spacetime controlP contDiff_controlP).CCone (gamN t) (vel gamN t) ∧
        (spacetime controlP contDiff_controlP).gA gamN (vel gamN) (vel gamN) t = 0) ∧
      (spacetime controlP contDiff_controlP).ricA gamN 0 = -1) ∧
    ((spacetime controlP contDiff_controlP).IsMaximalSpacetimeGeodesic gamK univ ∧
      ∀ t, (spacetime controlP contDiff_controlP).CCone (gamK t) (vel gamK t) ∧
        (spacetime controlP contDiff_controlP).gA gamK (vel gamK) (vel gamK) t = 0 ∧
        ¬ (spacetime controlP contDiff_controlP).IsGenericAt (gamK t) (vel gamK t)) ∧
    ¬ (spacetime controlP contDiff_controlP).CausalGeneric :=
  ⟨controlP_timelikePlateauAverage, controlP_nullHalfLinePlateauAverage,
    controlP_not_nullRicciConvergence, controlP_not_timelikeRicciConvergence,
    controlP_not_ricciConvergence,
    ⟨isMaximal_gamT _, fun t => (gamT_timelike _ t).1, by rw [ricA_gamT, controlP_zero]⟩,
    ⟨isMaximal_gamN _, fun t => ⟨(gamN_null _ t).1, (gamN_null _ t).2.1⟩,
      by rw [ricA_gamN, controlP_zero]⟩,
    ⟨isMaximal_gamK _, fun t => ⟨(gamK_null _ t).1, (gamK_null _ t).2.1, gamK_not_generic _ t⟩⟩,
    not_causalGeneric _⟩

/-- Existential form: an actual four-dimensional time-oriented smooth Lorentz space-time with both
averaged conditions, violating NCC and TCC, with complete future timelike and null geodesics, and
not causally generic. -/
theorem exists_spacetime_curvature_pair_strictness :
    ∃ S : LorentzSpacetime E4 E4, S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage ∧
      ¬ S.NullRicciConvergence ∧ ¬ S.TimelikeRicciConvergence ∧
      (∃ G : ℝ → E4, S.IsMaximalSpacetimeGeodesic G univ ∧ ∀ t, S.TCone (G t) (vel G t)) ∧
      (∃ G : ℝ → E4, S.IsMaximalSpacetimeGeodesic G univ ∧ ∀ t, S.CCone (G t) (vel G t) ∧
        S.gA G (vel G) (vel G) t = 0) ∧
      ¬ S.CausalGeneric :=
  ⟨_, controlP_timelikePlateauAverage, controlP_nullHalfLinePlateauAverage,
    controlP_not_nullRicciConvergence, controlP_not_timelikeRicciConvergence,
    ⟨gamT, isMaximal_gamT _, fun t => (gamT_timelike _ t).1⟩,
    ⟨gamN, isMaximal_gamN _, fun t => ⟨(gamN_null _ t).1, (gamN_null _ t).2.1⟩⟩,
    not_causalGeneric _⟩

end PlaneWave

end SingularityLab.Geometry
