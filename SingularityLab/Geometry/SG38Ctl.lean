import SingularityLab.Geometry.SG38Spec
import SingularityLab.Geometry.SG32Ctl
import SingularityLab.Geometry.C2TwoChartFlowCtl

/-!
# SG-38 direct controls (written before any SG-38 general proof; imports no SG-38 general module)

Same actual object: the strict `C²` two-chart space-time `TwoChart.S`
(`g = −dt² + a(t)²dx² + dy² + dz²`, `a = 1 + |t|³`, atlas `{eMinus (t<1), ePlus (t>−1)}`, preferred
chart switching at `t = 0`).

Part 1: the surface `σ(p,q) = (−5/4−q²/4, p, −5/4+q²/4, q)`, its null normal
`ℓ = (1+q²/4, 0, 1−q²/4, −q)` read in `eMinus = chartAt (σ 0)`, `χ(∂_q,∂_q) = −1`, and the maximal null
normal geodesic `γ(t) = (−5/4+t, 0, −5/4+t, 0)` with `normalDom = univ`: the base is a physical line
with nonzero `y` (not a coordinate-axis line), so its `ePlus` reading is **not** straight, and `γ(0)`,
`γ(5/2)` are separated by the chart switch.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG38Spec.Control

open ContinuousLinearMap Filter Topology Set SG32Spec SG35Spec SG36Spec TwoChart

theorem H_H_symm' (z : StrictC2.E4) : H (H.symm z) = z := H.apply_symm_apply z

theorem eMinus_apply' (p : Carrier) : eMinus p = H p := rfl

/-- The preferred chart of a point with negative physical time is `eMinus`. -/
theorem chartAt_eq_minus {p : Carrier} (h : (H p) 0 < 0) :
    chartAt StrictC2.E4 p = eMinus := by
  rw [chartAt_eq, if_pos h]

/-- The preferred chart of a point with nonnegative physical time is `ePlus`. -/
theorem chartAt_eq_plus {p : Carrier} (h : ¬ (H p) 0 < 0) :
    chartAt StrictC2.E4 p = ePlus := by
  rw [chartAt_eq, if_neg h]

/-! ### The surface -/

theorem sigPhys_contDiff : ContDiff ℝ 2 sigPhys := by
  have h0 : ContDiff ℝ 2 fun u : Fin 2 → ℝ => -5 / 4 - u 1 ^ 2 / 4 :=
    contDiff_const.sub (((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).div_const 4)
  have h1 : ContDiff ℝ 2 fun u : Fin 2 → ℝ => u 0 := contDiff_apply ℝ ℝ (0 : Fin 2)
  have h2 : ContDiff ℝ 2 fun u : Fin 2 → ℝ => -5 / 4 + u 1 ^ 2 / 4 :=
    contDiff_const.add (((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).div_const 4)
  have h3 : ContDiff ℝ 2 fun u : Fin 2 → ℝ => u 1 := contDiff_apply ℝ ℝ (1 : Fin 2)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [sigPhys] using h0
  · simpa [sigPhys] using h1
  · simpa [sigPhys] using h2
  · simpa [sigPhys] using h3

theorem sigPhys_zero : sigPhys (0 : Fin 2 → ℝ) = ![-5 / 4, 0, -5 / 4, 0] := by
  funext k; fin_cases k <;> simp [sigPhys]

theorem H_sigTC (u : Fin 2 → ℝ) : H (sigTC u) = sigPhys u := H.apply_symm_apply _

theorem eMinus_sigTC (u : Fin 2 → ℝ) : eMinus (sigTC u) = sigPhys u := by
  rw [eMinus_apply', H_sigTC]

theorem sigPhys_time (u : Fin 2 → ℝ) : (sigPhys u) 0 = -5 / 4 - u 1 ^ 2 / 4 := by
  simp [sigPhys]

theorem sigPhys_mem_eMinus (u : Fin 2 → ℝ) : sigTC u ∈ eMinus.source := by
  rw [eMinus_source]
  show (H (sigTC u)) 0 < 1
  rw [H_sigTC, sigPhys_time]
  nlinarith [sq_nonneg (u 1)]

theorem sigTC_chartAt : chartAt StrictC2.E4 (sigTC 0) = eMinus := by
  refine chartAt_eq_minus ?_
  rw [H_sigTC, sigPhys_time]; norm_num

theorem surfRead_sigTC (u : Fin 2 → ℝ) :
    surfRead (E := StrictC2.E4) sigTC 0 u = sigPhys u := by
  rw [surfRead, sigTC_chartAt, eMinus_sigTC]

theorem surfRead_fun_sigTC : surfRead (E := StrictC2.E4) sigTC 0 = sigPhys :=
  funext surfRead_sigTC

/-! ### The metric and connection of the preferred chart at `σ 0` -/

theorem met_sigTC : TwoChart.S.met (sigTC 0) = TwoChart.S.metric eMinus eMinus_mem := by
  simp only [LorentzSpacetimeC2.met, sigTC_chartAt]

theorem met_g_sigTC : (TwoChart.S.met (sigTC 0)).g = StrictC2.g := by
  rw [met_sigTC]; exact metric_eMinus_g

theorem met_Γ_sigTC : (TwoChart.S.met (sigTC 0)).Γ = StrictC2.metric.Γ := by
  rw [met_sigTC]; exact Γ_eMinus

/-! ### The null normal field -/

theorem ellTC_contDiff : ContDiff ℝ 1 ellTC := by
  have h0 : ContDiff ℝ 1 fun u : Fin 2 → ℝ => 1 + u 1 ^ 2 / 4 :=
    contDiff_const.add (((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).div_const 4)
  have h1 : ContDiff ℝ 1 fun _ : Fin 2 → ℝ => (0 : ℝ) := contDiff_const
  have h2 : ContDiff ℝ 1 fun u : Fin 2 → ℝ => 1 - u 1 ^ 2 / 4 :=
    contDiff_const.sub (((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).div_const 4)
  have h3 : ContDiff ℝ 1 fun u : Fin 2 → ℝ => -u 1 := (contDiff_apply ℝ ℝ (1 : Fin 2)).neg
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · simpa [ellTC] using h0
  · simpa [ellTC] using h1
  · simpa [ellTC] using h2
  · simpa [ellTC] using h3

theorem ellTC_zero : ellTC (0 : Fin 2 → ℝ) = (StrictC2.ev 0 + StrictC2.ev 2 : StrictC2.E4) := by
  funext k; fin_cases k <;> simp [ellTC, StrictC2.ev]

theorem ellTC_zero_ne : ellTC (0 : Fin 2 → ℝ) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [ellTC] at this

/-- Derivative at `0` of a quadratic polynomial `a + b s + c s²`. -/
theorem hasDerivAt_quad (a b c : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) b 0 := by
  have hb : HasDerivAt (fun s : ℝ => b * s) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have hc : HasDerivAt (fun s : ℝ => c * s ^ 2) 0 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
    simpa using h
  have h := (hb.const_add a).add hc
  have h' : HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 0) 0 := h
  simpa using h'

theorem sigPhys_fderiv (u w : Fin 2 → ℝ) :
    fderiv ℝ sigPhys u w = ![-u 1 * w 1 / 2, w 0, u 1 * w 1 / 2, w 1] := by
  refine fderiv_apply_of_line (sigPhys_contDiff.contDiffAt.differentiableAt (by norm_num)) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun s : ℝ => sigPhys (u + s • w) 0) (-u 1 * w 1 / 2) 0
    have hfun : (fun s : ℝ => sigPhys (u + s • w) 0) = fun s : ℝ =>
        (-5 / 4 - u 1 ^ 2 / 4) + (-u 1 * w 1 / 2) * s + (-(w 1 ^ 2) / 4) * s ^ 2 := by
      funext s; simp [sigPhys]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => sigPhys (u + s • w) 1) (w 0) 0
    have hfun : (fun s : ℝ => sigPhys (u + s • w) 1) =
        fun s : ℝ => u 0 + w 0 * s + (0 : ℝ) * s ^ 2 := by
      funext s; simp [sigPhys]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => sigPhys (u + s • w) 2) (u 1 * w 1 / 2) 0
    have hfun : (fun s : ℝ => sigPhys (u + s • w) 2) = fun s : ℝ =>
        (-5 / 4 + u 1 ^ 2 / 4) + (u 1 * w 1 / 2) * s + (w 1 ^ 2 / 4) * s ^ 2 := by
      funext s; simp [sigPhys]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => sigPhys (u + s • w) 3) (w 1) 0
    have hfun : (fun s : ℝ => sigPhys (u + s • w) 3) =
        fun s : ℝ => u 1 + w 1 * s + (0 : ℝ) * s ^ 2 := by
      funext s; simp [sigPhys]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _

theorem ellTC_fderiv (w : Fin 2 → ℝ) :
    fderiv ℝ ellTC (0 : Fin 2 → ℝ) w = ![0, 0, 0, -w 1] := by
  refine fderiv_apply_of_line (ellTC_contDiff.contDiffAt.differentiableAt (by norm_num)) ?_
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 0) 0 0
    have hfun : (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 0) =
        fun s : ℝ => (1 : ℝ) + (0 : ℝ) * s + (w 1 ^ 2 / 4) * s ^ 2 := by
      funext s; simp [ellTC]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 1) 0 0
    have hfun : (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 1) =
        fun s : ℝ => (0 : ℝ) + (0 : ℝ) * s + (0 : ℝ) * s ^ 2 := by
      funext s; simp [ellTC]
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 2) 0 0
    have hfun : (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 2) =
        fun s : ℝ => (1 : ℝ) + (0 : ℝ) * s + (-(w 1 ^ 2) / 4) * s ^ 2 := by
      funext s; simp [ellTC]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _
  · show HasDerivAt (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 3) (-w 1) 0
    have hfun : (fun s : ℝ => ellTC ((0 : Fin 2 → ℝ) + s • w) 3) =
        fun s : ℝ => (0 : ℝ) + (-w 1) * s + (0 : ℝ) * s ^ 2 := by
      funext s; simp [ellTC]; ring
    rw [hfun]; exact hasDerivAt_quad _ _ _

theorem surfTan_sigTC (w : Fin 2 → ℝ) :
    surfTan (E := StrictC2.E4) sigTC 0 w = ![0, w 0, 0, w 1] := by
  rw [surfTan, surfRead_fun_sigTC, sigPhys_fderiv]
  simp

theorem gBase_sigTC :
    gBase TwoChart.S sigTC 0 = StrictC2.g (sigPhys (0 : Fin 2 → ℝ)) := by
  show (TwoChart.S.met (sigTC 0)).g (chartAt StrictC2.E4 (sigTC 0) (sigTC 0)) = _
  rw [met_g_sigTC, sigTC_chartAt, eMinus_sigTC]

/-- Componentwise formula for the strict metric on two `![…]` vectors. -/
theorem strictC2_g_vec (p : StrictC2.E4) (a b c d a' b' c' d' : ℝ) :
    StrictC2.g p ![a, b, c, d] ![a', b', c', d'] =
      -(a * a') + StrictC2.a (p 0) ^ 2 * (b * b') + c * c' + d * d' := by
  simp [StrictC2.g_apply]

theorem nullNormal_sigTC : IsNullNormalSurfaceAt TwoChart.S sigTC ellTC 0 := by
  refine ⟨Eventually.of_forall fun u => by rw [sigTC_chartAt]; exact sigPhys_mem_eMinus u, ?_,
    ellTC_contDiff.contDiffAt, ?_, Eventually.of_forall fun u => ⟨?_, fun w => ?_⟩, ?_⟩
  · rw [surfRead_fun_sigTC]; exact sigPhys_contDiff.contDiffAt
  · intro w hw
    rw [gBase_sigTC, surfTan_sigTC, strictC2_g_vec]
    have h : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      have hw0 : w = 0 := by
        funext i
        fin_cases i
        · exact hc.1
        · exact hc.2
      exact hw hw0
    have ha : 0 < StrictC2.a (sigPhys (0 : Fin 2 → ℝ) 0) ^ 2 := pow_pos (StrictC2.a_pos _) 2
    rcases h with h | h
    · have hpos := mul_pos ha (mul_self_pos.2 h)
      nlinarith [sq_nonneg (w 1)]
    · have hsq : 0 < w 1 * w 1 := mul_self_pos.2 h
      have hb : 0 ≤ StrictC2.a (sigPhys (0 : Fin 2 → ℝ) 0) ^ 2 * (w 0 * w 0) :=
        mul_nonneg ha.le (mul_self_nonneg _)
      nlinarith
  · simp only [ellTC]
    rw [met_g_sigTC, surfRead_fun_sigTC, strictC2_g_vec]
    simp [sigPhys]
    ring
  · simp only [ellTC]
    rw [met_g_sigTC, surfRead_fun_sigTC, sigPhys_fderiv, strictC2_g_vec]
    simp [sigPhys]
    ring
  · rw [ellTC_zero]
    intro h
    have := congrFun h 0
    simp [StrictC2.ev] at this

theorem chi_sigTC : chiForm TwoChart.S sigTC ellTC 0 (uStd 1) (uStd 1) = -1 := by
  rw [chiForm, nullWeingarten, gBase_sigTC, met_Γ_sigTC, sigTC_chartAt, eMinus_sigTC,
    ellTC_fderiv, surfTan_sigTC, ellTC_zero, StrictC2.Γ_eq, sigPhys_zero]
  have hGam0 : StrictC2.Gam (![-5 / 4, 0, -5 / 4, 0] : StrictC2.E4) ![0, (uStd 1) 0, 0, (uStd 1) 1]
      (StrictC2.ev 0 + StrictC2.ev 2) = 0 := by
    funext k; fin_cases k <;> simp [StrictC2.Gam, StrictC2.ev, uStd]
  rw [hGam0, add_zero, strictC2_g_vec]
  simp [uStd]


/-! ### The base geodesic: a shifted physical line, crossing the chart switch -/

/-- Physical lines `t ↦ H⁻¹(t u + y)` with `u⁰ = 1`, `u¹ = 0` (any offset `y`) are actual
space-time geodesics on `ℝ` (both charts; the SG-21 lemma covers only `y⁰ = 0`). -/
theorem shiftLine_isSpacetimeGeodesic {u y : StrictC2.E4} (hu0 : u 0 = 1) (hu1 : u 1 = 0) :
    TwoChart.S.IsSpacetimeGeodesic (fun t => H.symm (t • u + y)) univ := by
  have hz : ∀ t : ℝ, (t • u + y) 0 = t + y 0 := fun t => by simp [hu0]
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => ?_⟩
  by_cases ht : t + y 0 < 1
  · refine ⟨eMinus, eMinus_mem, Iio (1 - y 0), (by show t < 1 - y 0; linarith), subset_univ _,
      fun s hs => ?_, ?_⟩
    · show (H (H.symm (s • u + y))) 0 < 1
      rw [H_H_symm', hz]; have := mem_Iio.1 hs; linarith
    · have hfun : (fun s : ℝ => eMinus (H.symm (s • u + y))) = fun s : ℝ => s • u + y :=
        funext fun s => by rw [eMinus_apply', H_H_symm']
      rw [hfun]
      have hn : (Iio (1 - y 0)).Nonempty := ⟨-y 0, by show -y 0 < 1 - y 0; linarith⟩
      refine ((physChart eMinus eMinus_mem).isGeodesic_iff isOpen_Iio isPreconnected_Iio hn
        (fun s hs => ?_) (contDiff_line u y).contDiffOn).2 ?_
      · show (s • u + y) 0 < 1
        rw [hz]; have := mem_Iio.1 hs; linarith
      · have h : (fun s : ℝ => (physChart eMinus eMinus_mem).φ (s • u + y)) =
            fun s : ℝ => s • u + y := by
          funext s; rw [physChart_φ, phys_eMinus]; rfl
        rw [h]
        exact line_isGeodesic hu1 isOpen_Iio isPreconnected_Iio hn
  · have ht' : -1 < t + y 0 := by linarith [not_lt.1 ht]
    refine ⟨ePlus, ePlus_mem, Ioi (-1 - y 0), (by show -1 - y 0 < t; linarith), subset_univ _,
      fun s hs => ?_, ?_⟩
    · show -1 < (H (H.symm (s • u + y))) 0
      rw [H_H_symm', hz]; have := mem_Ioi.1 hs; linarith
    · have hfun : (fun s : ℝ => ePlus (H.symm (s • u + y))) = fun s : ℝ => P (s • u + y) :=
        funext fun s => by rw [ePlus_apply, H_H_symm']
      rw [hfun]
      have hn : (Ioi (-1 - y 0)).Nonempty := ⟨-y 0, by show -1 - y 0 < -y 0; linarith⟩
      refine ((physChart ePlus ePlus_mem).isGeodesic_iff isOpen_Ioi isPreconnected_Ioi hn
        (fun s hs => ?_) (contDiff_P.comp (contDiff_line u y)).contDiffOn).2 ?_
      · show -1 < (P (s • u + y)) 0
        rw [P_zero, hz]; have := mem_Ioi.1 hs; linarith
      · refine (line_isGeodesic (u := u) (y := y) hu1 isOpen_Ioi isPreconnected_Ioi hn).congr
          fun s _ => ?_
        show s • u + y = (physChart ePlus ePlus_mem).φ (P (s • u + y))
        rw [physChart_φ, phys_ePlus, Pinv_P]

theorem hasDerivAt_gamPhys (r : ℝ) :
    HasDerivAt (fun t : ℝ => (![-5 / 4 + t, 0, -5 / 4 + t, 0] : StrictC2.E4))
      (![1, 0, 1, 0] : StrictC2.E4) r := by
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
  · simpa using hasDerivAt_const r (0 : ℝ)
  · simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
  · simpa using hasDerivAt_const r (0 : ℝ)

theorem gamTC_zero : gamTC 0 = sigTC 0 := by
  show H.symm _ = H.symm (sigPhys 0)
  rw [sigPhys_zero]
  congr 1
  funext k
  fin_cases k <;> simp

theorem vel_gamTC_zero : vel (E := StrictC2.E4) gamTC 0 = ellTC 0 := by
  have hvel := vel_H_symm (hasDerivAt_gamPhys 0)
  have hg : gamTC = fun s : ℝ => H.symm (![-5 / 4 + s, 0, -5 / 4 + s, 0] : StrictC2.E4) := rfl
  rw [hg, hvel]
  have hneg : (H (H.symm (![-5 / 4 + 0, 0, -5 / 4 + 0, 0] : StrictC2.E4))) 0 < 0 := by
    rw [H_H_symm']; norm_num
  rw [toPref_neg hneg, ellTC_zero]
  funext k; fin_cases k <;> simp [StrictC2.ev]

/-- **The base is the actual maximal null normal geodesic** (on all of `ℝ`). -/
theorem nullNormalData_sigTC :
    IsNullNormalSurfaceAt TwoChart.S sigTC ellTC 0 ∧
    chartAt StrictC2.E4 (sigTC 0) = eMinus ∧
    chiForm TwoChart.S sigTC ellTC 0 (uStd 1) (uStd 1) = -1 ∧
    normalDom TwoChart.S sigTC ellTC 0 = univ ∧
    (∀ t : ℝ, normalGeo TwoChart.S sigTC ellTC 0 t = gamTC t) := by
  have hfun : (fun t : ℝ => H.symm (t • (![1, 0, 1, 0] : StrictC2.E4) + ![-5 / 4, 0, -5 / 4, 0]))
      = gamTC := by
    funext t
    show H.symm _ = H.symm _
    congr 1
    funext k
    fin_cases k <;> simp <;> ring
  have hgeo : TwoChart.S.IsSpacetimeGeodesic gamTC univ := by
    rw [← hfun]
    exact shiftLine_isSpacetimeGeodesic (by simp) (by simp)
  obtain ⟨hsub, heq⟩ := (TwoChart.S.maxGeo_spec (sigTC 0) (ellTC 0) 0).2.2.2.2 gamTC univ
    hgeo (mem_univ 0) gamTC_zero vel_gamTC_zero
  exact ⟨nullNormal_sigTC, sigTC_chartAt, chi_sigTC,
    eq_univ_of_univ_subset hsub, fun t => (heq (mem_univ t)).symm⟩

/-! ### The family: physical reading and density -/

/-- Metric pairing of a physical curve `t ↦ H⁻¹(c t)` with derivative field `c'`: it is the strict
metric of the physical velocity. -/
theorem gA_physCurve {c : ℝ → StrictC2.E4} {c' : ℝ → StrictC2.E4}
    (hc : ∀ r : ℝ, HasDerivAt c (c' r) r) (r : ℝ) :
    TwoChart.S.gA (fun s => H.symm (c s)) (vel (fun s => H.symm (c s)))
        (vel (fun s => H.symm (c s))) r = StrictC2.g (c r) (c' r) (c' r) := by
  have hv : vel (fun s => H.symm (c s)) = physField (fun s => H.symm (c s)) c' :=
    funext fun r' => vel_H_symm (hc r')
  rw [hv, gA_physField, H_H_symm]

/-! ### The profile, the correction and their derivatives -/

theorem hasDerivAt_theta (t : ℝ) : HasDerivAt (fun r : ℝ => 1 - 2 * r / 5) (-(2 / 5)) t := by
  have h : HasDerivAt (fun r : ℝ => 1 + (-(2 / 5)) * r) (-(2 / 5)) t := by
    simpa [one_mul] using (((hasDerivAt_id t).const_mul (-(2 / 5))).const_add 1)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  ring

theorem hasDerivAt_phi5 (t : ℝ) :
    HasDerivAt (fun r : ℝ => (1 - 2 * r / 5) ^ 5) (-(2) * (1 - 2 * t / 5) ^ 4) t := by
  have h := (hasDerivAt_theta t).pow 5
  refine h.congr_deriv ?_
  ring

/-! ### The family velocity and the density closed forms -/

/-- Componentwise derivative of the family in `t` (given the derivatives of `phiTC` and `ν`). -/
theorem hasDerivAt_famPhys (ν : ℝ → ℝ) {p q : ℝ} {t : ℝ} (s : ℝ)
    (hp : HasDerivAt phiTC p t) (hnu : HasDerivAt ν q t) :
    HasDerivAt (famPhys ν s)
      ![1 - p * s ^ 2 / 4 + s ^ 2 * q / 2, 0, 1 + p * s ^ 2 / 4 - s ^ 2 * q / 2, p * s] t := by
  have ht : HasDerivAt (fun r : ℝ => r) 1 t := hasDerivAt_id t
  have hφ : HasDerivAt (fun r : ℝ => phiTC r * (s ^ 2 / 4)) (p * (s ^ 2 / 4)) t := by
    simpa using hp.mul_const (s ^ 2 / 4)
  have hν : HasDerivAt (fun r : ℝ => ν r * (s ^ 2 / 2)) (q * (s ^ 2 / 2)) t := by
    simpa using hnu.mul_const (s ^ 2 / 2)
  have cst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hp' : HasDerivAt (fun r : ℝ => phiTC r * s) (p * s) t := by
    simpa using hp.mul_const s
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · show HasDerivAt (fun r : ℝ => -5 / 4 + r - phiTC r * s ^ 2 / 4 + s ^ 2 * ν r / 2)
      (1 - p * s ^ 2 / 4 + s ^ 2 * q / 2) t
    have h : HasDerivAt (fun r : ℝ => (-5 / 4 : ℝ) + r - (phiTC r * (s ^ 2 / 4))
        + (ν r * (s ^ 2 / 2))) (1 - p * (s ^ 2 / 4) + q * (s ^ 2 / 2)) t :=
      ((ht.const_add (-5 / 4)).sub hφ).add hν
    have h2 := h.congr_deriv (show 1 - p * (s ^ 2 / 4) + q * (s ^ 2 / 2) =
      1 - p * s ^ 2 / 4 + s ^ 2 * q / 2 by ring)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by ring)
  · show HasDerivAt (fun r : ℝ => famPhys ν s r 1) 0 t
    refine cst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp [famPhys]
  · show HasDerivAt (fun r : ℝ => -5 / 4 + r + phiTC r * s ^ 2 / 4 - s ^ 2 * ν r / 2)
      (1 + p * s ^ 2 / 4 - s ^ 2 * q / 2) t
    have h : HasDerivAt (fun r : ℝ => (-5 / 4 : ℝ) + r + (phiTC r * (s ^ 2 / 4))
        - (ν r * (s ^ 2 / 2))) (1 + p * (s ^ 2 / 4) - q * (s ^ 2 / 2)) t :=
      ((ht.const_add (-5 / 4)).add hφ).sub hν
    have h2 := h.congr_deriv (show 1 + p * (s ^ 2 / 4) - q * (s ^ 2 / 2) =
      1 + p * s ^ 2 / 4 - s ^ 2 * q / 2 by ring)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by ring)
  · show HasDerivAt (fun r : ℝ => famPhys ν s r 3) (p * s) t
    refine hp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp [famPhys]


/-! ### The family velocity and the density closed forms -/

/-- (Construction) the `t`-velocity of the family in physical coordinates, given the profile and
correction derivatives `p`, `q` at that parameter. -/
noncomputable def famVelOf (p q s : ℝ) : StrictC2.E4 :=
  ![1 - p * s ^ 2 / 4 + s ^ 2 * q / 2, 0, 1 + p * s ^ 2 / 4 - s ^ 2 * q / 2, p * s]

/-- (Construction) derivative of the profile: `φ′ = −(6/5)(1 − 2t/5)²`. -/
noncomputable def phiD (t : ℝ) : ℝ := -(6 / 5) * (1 - 2 * t / 5) ^ 2

/-- (Construction) derivative of the correction: `ν′`. -/
noncomputable def nuD (t : ℝ) : ℝ :=
  (-(6 / 5) * (1 - 2 * t / 5) ^ 2 + 36 / 25 * (1 - 2 * t / 5) ^ 4 + 14 / 125) / 2

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phiTC (phiD t) t := by
  have h := (hasDerivAt_theta t).pow 3
  refine h.congr_deriv ?_
  simp only [phiD]
  ring

theorem hasDerivAt_nu (t : ℝ) : HasDerivAt nuTC (nuD t) t := by
  have h1 : HasDerivAt (fun r : ℝ => phiTC r - 1) (-(6 / 5) * (1 - 2 * t / 5) ^ 2) t :=
    (hasDerivAt_phi t).sub_const 1
  have h2' : HasDerivAt (fun r : ℝ => (1 - 2 * r / 5) ^ 5) (-(2) * (1 - 2 * t / 5) ^ 4) t := by
    have h := (hasDerivAt_theta t).pow 5
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun r : ℝ => (18 / 25) - (18 / 25) * (1 - 2 * r / 5) ^ 5)
      ((18 / 25) * (2 * (1 - 2 * t / 5) ^ 4)) t := by
    have h := h2'.const_mul (-(18 / 25))
    have h' : HasDerivAt (fun r : ℝ => (18 / 25) + -(18 / 25) * (1 - 2 * r / 5) ^ 5)
        ((18 / 25) * (2 * (1 - 2 * t / 5) ^ 4)) t := by
      refine h.const_add (18 / 25) |>.congr_deriv ?_
      ring
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    ring
  have h3 : HasDerivAt (fun r : ℝ => (14 / 125) * r) (14 / 125) t := by
    simpa using (hasDerivAt_id t).const_mul (14 / 125)
  have hs := (h1.add h2).add h3
  have hf : HasDerivAt
      (fun r : ℝ => phiTC r - 1 + ((18 / 25) - (18 / 25) * (1 - 2 * r / 5) ^ 5) + (14 / 125) * r)
      ((-(6 / 5) * (1 - 2 * t / 5) ^ 2 + 36 / 25 * (1 - 2 * t / 5) ^ 4 + 14 / 125)) t := by
    refine hs.congr_deriv ?_
    ring
  have hd := hf.div_const 2
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp only [nuTC, phiTC]
  ring

/-- (Construction) the `t`-velocity field of slice `s` of the family `famPhys ν`. -/
noncomputable def famVel (q : ℝ → ℝ) (s : ℝ) (t : ℝ) : StrictC2.E4 :=
  famVelOf (phiD t) (q t) s

theorem hasDerivAt_famVel (ν q : ℝ → ℝ) (hq : ∀ r, HasDerivAt ν (q r) r) (s t : ℝ) :
    HasDerivAt (famPhys ν s) (famVel q s t) t :=
  hasDerivAt_famPhys ν s (hasDerivAt_phi t) (hq t)

/-- **Density of the family** in terms of the profile/correction derivatives. -/
theorem famDensity_famTC (ν q : ℝ → ℝ) (hq : ∀ r, HasDerivAt ν (q r) r) (s t : ℝ) :
    famDensity TwoChart.S (famTC ν) s t = s ^ 2 * (phiD t + phiD t ^ 2 - 2 * q t) := by
  have hv : ∀ r : ℝ, HasDerivAt (famPhys ν s) (famVel q s r) r :=
    fun r => hasDerivAt_famVel ν q hq s r
  have hg := gA_physCurve (c := famPhys ν s) (c' := famVel q s) hv t
  show TwoChart.S.gA (fun r => H.symm (famPhys ν s r))
    (vel (fun r => H.symm (famPhys ν s r))) (vel (fun r => H.symm (famPhys ν s r))) t =
    s ^ 2 * (phiD t + phiD t ^ 2 - 2 * q t)
  rw [hg]
  show StrictC2.g (famPhys ν s t) (famVel q s t) (famVel q s t) =
    s ^ 2 * (phiD t + phiD t ^ 2 - 2 * q t)
  simp only [famVel, famVelOf]
  rw [strictC2_g_vec]
  simp
  ring

/-- Corrected density: `−(14/125) s²` everywhere. -/
theorem famDensity_nuTC (s t : ℝ) :
    famDensity TwoChart.S (famTC nuTC) s t = -(14 / 125) * s ^ 2 := by
  rw [famDensity_famTC nuTC nuD (fun r => hasDerivAt_nu r) s t]
  simp only [nuD, phiD]
  ring

/-- Uncorrected density: `s²(φ′ + φ′²)`. -/
theorem famDensity_zero (s t : ℝ) :
    famDensity TwoChart.S (famTC fun _ => 0) s t =
      s ^ 2 * (phiD t + phiD t ^ 2) := by
  rw [famDensity_famTC (fun _ => 0) (fun _ => 0) (fun r => hasDerivAt_const r (0 : ℝ)) s t]
  ring


/-! ### Energies -/

theorem continuous_phiD : Continuous phiD := by
  unfold phiD
  fun_prop

theorem continuous_nuD : Continuous nuD := by
  unfold nuD
  fun_prop

/-- The corrected slice's density is constant, so the energy is exact. -/
theorem energy_nuTC (s : ℝ) :
    TwoChart.S.curveEnergyC2 (famTC nuTC s) 0 (5 / 2) = -(7 / 50) * s ^ 2 := by
  rw [LorentzSpacetimeC2.curveEnergyC2]
  have hcon : EqOn (fun t => TwoChart.S.gA (famTC nuTC s) (vel (famTC nuTC s))
      (vel (famTC nuTC s)) t) (fun _ => -(14 / 125) * s ^ 2) (uIcc 0 (5 / 2)) := by
    intro t _
    show TwoChart.S.gA (famTC nuTC s) (vel (famTC nuTC s)) (vel (famTC nuTC s)) t =
      -(14 / 125) * s ^ 2
    exact famDensity_nuTC s t
  rw [intervalIntegral.integral_congr hcon]
  simp [intervalIntegral.integral_const]
  ring


/-- (Construction) antiderivative of `φ′ + φ′²`: `φ − (18/25) resp^5` with `resp = 1 − 2t/5`. -/
noncomputable def phiAnti (t : ℝ) : ℝ := phiTC t - (18 / 25) * (1 - 2 * t / 5) ^ 5

theorem phiAnti_zero : phiAnti 0 = 7 / 25 := by
  simp [phiAnti, phiTC]; norm_num

theorem phiAnti_end : phiAnti (5 / 2) = 0 := by
  simp [phiAnti, phiTC]; norm_num

theorem hasDerivAt_phiAnti (t : ℝ) : HasDerivAt phiAnti (phiD t + phiD t ^ 2) t := by
  have h1 : HasDerivAt phiTC (phiD t) t := hasDerivAt_phi t
  have h3 : HasDerivAt (fun r : ℝ => (18 / 25) * (1 - 2 * r / 5) ^ 5)
      (18 / 25 * (-(2) * (1 - 2 * t / 5) ^ 4)) t := by
    have h := hasDerivAt_phi5 t
    have hc := h.const_mul (18 / 25)
    refine hc.congr_deriv ?_
    ring
  have h := h1.sub h3
  refine h.congr_deriv ?_
  show phiD t - 18 / 25 * (-(2) * (1 - 2 * t / 5) ^ 4) = phiD t + phiD t ^ 2
  simp only [phiD]
  ring

/-- Uncorrected slice energy: the same `−(7/50) s²`. -/
theorem energy_zero (s : ℝ) :
    TwoChart.S.curveEnergyC2 (famTC (fun _ => 0) s) 0 (5 / 2) = -(7 / 50) * s ^ 2 := by
  rw [LorentzSpacetimeC2.curveEnergyC2]
  have hcon : EqOn (fun t => TwoChart.S.gA (famTC (fun _ => 0) s) (vel (famTC (fun _ => 0) s))
      (vel (famTC (fun _ => 0) s)) t) (fun t => s ^ 2 * (phiD t + phiD t ^ 2)) (uIcc 0 (5 / 2)) := by
    intro t _
    show TwoChart.S.gA (famTC (fun _ => 0) s) (vel (famTC (fun _ => 0) s))
      (vel (famTC (fun _ => 0) s)) t = s ^ 2 * (phiD t + phiD t ^ 2)
    exact famDensity_zero s t
  rw [intervalIntegral.integral_congr hcon]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (5 / 2),
      HasDerivAt (fun t => s ^ 2 * phiAnti t) (s ^ 2 * (phiD x + phiD x ^ 2)) x := by
    intro x _
    exact (hasDerivAt_phiAnti x).const_mul (s ^ 2)
  have hint : IntervalIntegrable (fun t => s ^ 2 * (phiD t + phiD t ^ 2))
      MeasureTheory.volume 0 (5 / 2) := by
    exact (continuous_const.mul (continuous_phiD.add (continuous_phiD.pow 2))).intervalIntegrable _ _
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hF]
  simp only [phiAnti_zero, phiAnti_end]
  ring


/-! ### Endpoint identities, timelikeness and the future direction -/

theorem H_famTC (ν : ℝ → ℝ) (s t : ℝ) : H (famTC ν s t) = famPhys ν s t :=
  H.apply_symm_apply _

theorem phiTC_zero : phiTC 0 = 1 := by simp [phiTC]

theorem nuTC_zero : nuTC 0 = 0 := by
  simp [nuTC]

theorem phiTC_end : phiTC (5 / 2) = 0 := by
  simp [phiTC]
  norm_num

theorem nuTC_end : nuTC (5 / 2) = 0 := by
  simp [nuTC]
  norm_num

theorem famPhys_zero (ν : ℝ → ℝ) (hν : ν 0 = 0) (s : ℝ) :
    famPhys ν s 0 = ![(-5 / 4) - s ^ 2 / 4, 0, (-5 / 4) + s ^ 2 / 4, s] := by
  simp [famPhys, phiTC_zero, hν]

theorem famPhys_end (ν : ℝ → ℝ) (hν : ν (5 / 2) = 0) (s : ℝ) :
    famPhys ν s (5 / 2) = ![(5 / 4), 0, (5 / 4), 0] := by
  simp [famPhys, phiTC_end, hν]
  ring

theorem famPhys_gam (t : ℝ) :
    famPhys (fun _ => 0) 0 t = ![(-5 / 4) + t, 0, (-5 / 4) + t, 0] := by
  simp [famPhys]

theorem sigPhys_line (s : ℝ) :
    sigPhys (0 + s • uStd 1) = ![(-5 / 4) - s ^ 2 / 4, 0, (-5 / 4) + s ^ 2 / 4, s] := by
  funext k
  fin_cases k <;> simp [sigPhys, uStd]

theorem gamtc_symm (t : ℝ) :
    gamTC t = H.symm ![(-5 / 4) + t, 0, (-5 / 4) + t, 0] := rfl

theorem famTC_start (ν : ℝ → ℝ) (hν : ν 0 = 0) (s : ℝ) :
    famTC ν s 0 = sigTC (0 + s • uStd 1) := by
  show H.symm (famPhys ν s 0) = H.symm (sigPhys (0 + s • uStd 1))
  rw [famPhys_zero ν hν s, sigPhys_line]

theorem famTC_end (ν : ℝ → ℝ) (hν : ν (5 / 2) = 0) (s : ℝ) :
    famTC ν s (5 / 2) = gamTC (5 / 2) := by
  show H.symm (famPhys ν s (5 / 2)) = H.symm ![(-5 / 4) + 5 / 2, 0, (-5 / 4) + 5 / 2, 0]
  rw [famPhys_end ν hν s]
  congr 1
  funext k
  fin_cases k <;> simp <;> norm_num

theorem famTC_base (ν : ℝ → ℝ) (t : ℝ) :
    famTC ν 0 t = gamTC t := by
  show H.symm (famPhys ν 0 t) = H.symm ![(-5 / 4) + t, 0, (-5 / 4) + t, 0]
  congr 1
  funext k
  fin_cases k <;> simp [famPhys]


/-! ### Physical curves: metric of the velocity, future direction, `C¹` -/

theorem contDiff_phiTC : ContDiff ℝ ⊤ phiTC := by
  unfold phiTC; fun_prop

theorem contDiff_nuTC : ContDiff ℝ ⊤ nuTC := by
  unfold nuTC; fun_prop

/-- Future direction of a physical curve: positive physical time component of its velocity. -/
theorem isFuture_physCurve {c : ℝ → StrictC2.E4} {c' : ℝ → StrictC2.E4}
    (hc : ∀ r : ℝ, HasDerivAt c (c' r) r) (r : ℝ) :
    TwoChart.S.IsFutureVecC2 (H.symm (c r)) (vel (fun s => H.symm (c s)) r) ↔ 0 < (c' r) 0 := by
  have hv : vel (fun s => H.symm (c s)) = physField (fun s => H.symm (c s)) c' :=
    funext fun r' => vel_H_symm (hc r')
  have key : TwoChart.S.IsFutureVecC2 (H.symm (c r)) (vel (fun s => H.symm (c s)) r) ↔
      TwoChart.S.gA (fun s => H.symm (c s))
        (physField (fun s => H.symm (c s)) (fun _ => StrictC2.ev 0))
        (physField (fun s => H.symm (c s)) c') r < 0 := by
    rw [hv]; exact Iff.rfl
  rw [key, gA_physField, H_H_symm, StrictC2.g_apply]
  simp [StrictC2.ev]

/-- A `C¹` physical curve is an actual `C¹` curve (in either preferred chart). -/
theorem c1_physCurve {c : ℝ → StrictC2.E4} (hc : ContDiff ℝ 1 c) (t : ℝ) :
    C1CurveAt (E := StrictC2.E4) (fun s => H.symm (c s)) t := by
  refine ⟨(H.symm.continuous.comp hc.continuous).continuousAt, ?_⟩
  show ContDiffAt ℝ 1 (fun r => chartAt StrictC2.E4 (H.symm (c t)) (H.symm (c r))) t
  by_cases h : (H (H.symm (c t))) 0 < 0
  · rw [chartAt_eq_minus h]
    have hfun : (fun r => eMinus (H.symm (c r))) = c :=
      funext fun r => by rw [eMinus_apply', H_H_symm']
    rw [hfun]; exact hc.contDiffAt
  · rw [chartAt_eq_plus h]
    have hfun : (fun r => ePlus (H.symm (c r))) = fun r => P (c r) :=
      funext fun r => by rw [ePlus_apply, H_H_symm']
    rw [hfun]; exact (contDiff_P.comp hc).contDiffAt

theorem contDiff_famPhys {ν : ℝ → ℝ} (hν : ContDiff ℝ 1 ν) (s : ℝ) :
    ContDiff ℝ 1 (famPhys ν s) := by
  have hφ : ContDiff ℝ 1 phiTC := contDiff_phiTC.of_le le_top
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · show ContDiff ℝ 1 fun t => -5 / 4 + t - phiTC t * s ^ 2 / 4 + s ^ 2 * ν t / 2
    fun_prop
  · show ContDiff ℝ 1 fun _ : ℝ => (0 : ℝ)
    fun_prop
  · show ContDiff ℝ 1 fun t => -5 / 4 + t + phiTC t * s ^ 2 / 4 - s ^ 2 * ν t / 2
    fun_prop
  · show ContDiff ℝ 1 fun t => phiTC t * s
    fun_prop

/-- The strict metric on the family velocity. -/
theorem g_famVel (ν q : ℝ → ℝ) (s t : ℝ) :
    StrictC2.g (famPhys ν s t) (famVel q s t) (famVel q s t) =
      s ^ 2 * (phiD t + phiD t ^ 2 - 2 * q t) := by
  simp only [famVel, famVelOf]
  rw [strictC2_g_vec]
  simp
  ring

/-- The corrected velocity is future-directed for every `s`: its physical time component is
`1 + s²(φ′² + 14/125)/4 > 0`. -/
theorem famVel_time_pos (s t : ℝ) : 0 < (famVel nuD s t) 0 := by
  have h : (famVel nuD s t) 0 = 1 + s ^ 2 * (phiD t ^ 2 + 14 / 125) / 4 := by
    simp only [famVel, famVelOf, nuD, phiD]
    simp
    ring
  rw [h]
  positivity

/-- **The base null normal data and the future base.** -/
theorem tcSurfaceData : TCSurfaceData := by
  obtain ⟨hnull, hch, hchi, hdom, hgeo⟩ := nullNormalData_sigTC
  refine ⟨hnull, hch, ?_, hchi, hdom, hgeo⟩
  have hc : ∀ r : ℝ, HasDerivAt (fun t : ℝ => (![-5 / 4 + t, 0, -5 / 4 + t, 0] : StrictC2.E4))
      (![1, 0, 1, 0] : StrictC2.E4) r := by
    intro r
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
    · simpa using hasDerivAt_const r (0 : ℝ)
    · simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
    · simpa using hasDerivAt_const r (0 : ℝ)
  have hfut := (isFuture_physCurve hc 0).2 (by simp)
  have hs : H.symm (![-5 / 4 + 0, 0, -5 / 4 + 0, 0] : StrictC2.E4) = sigTC 0 := by
    rw [sigTC, sigPhys_zero]; congr 1; funext k; fin_cases k <;> simp
  have hv : vel (fun s : ℝ => H.symm (![-5 / 4 + s, 0, -5 / 4 + s, 0] : StrictC2.E4)) 0 =
      ellTC 0 := by
    have hvel := vel_H_symm (hc 0)
    rw [hvel]
    have hneg : (H (H.symm (![-5 / 4 + 0, 0, -5 / 4 + 0, 0] : StrictC2.E4))) 0 < 0 := by
      rw [H_H_symm']; norm_num
    rw [toPref_neg hneg, ellTC_zero]
    funext k; fin_cases k <;> simp [StrictC2.ev]
  rw [hs, hv] at hfut
  exact hfut

/-! ### Ctl-B, Ctl-C: closed forms and the direct witness -/

theorem tcFamilyClosedForm : TCFamilyClosedForm := by
  refine ⟨famDensity_nuTC, fun s t => ?_, energy_nuTC, energy_zero⟩
  rw [famDensity_zero]
  simp only [phiD]
  ring

theorem hasDerivAt_famVel_nu (s r : ℝ) : HasDerivAt (famPhys nuTC s) (famVel nuD s r) r :=
  hasDerivAt_famVel nuTC nuD (fun r => hasDerivAt_nu r) s r

theorem gA_famTC_nu (s t : ℝ) :
    TwoChart.S.gA (famTC nuTC s) (vel (famTC nuTC s)) (vel (famTC nuTC s)) t =
      -(14 / 125) * s ^ 2 :=
  famDensity_nuTC s t

theorem future_famTC_nu (s t : ℝ) :
    TwoChart.S.IsFutureVecC2 (famTC nuTC s t) (vel (famTC nuTC s) t) :=
  (isFuture_physCurve (c := famPhys nuTC s) (fun r => hasDerivAt_famVel_nu s r) t).2
    (famVel_time_pos s t)

theorem c1_famTC_nu (s t : ℝ) : C1CurveAt (E := StrictC2.E4) (famTC nuTC s) t :=
  c1_physCurve (contDiff_famPhys (contDiff_nuTC.of_le le_top) s) t

/-- **Ctl-C: direct witness** (every `δ > 0`, across the chart switch). -/
theorem tcFamilyWitness : TCFamilyWitness := by
  intro δ hδ
  obtain ⟨-, -, -, -, hgeo⟩ := nullNormalData_sigTC
  refine ⟨⟨by norm_num, hδ, fun s _ hs0 => ⟨fun t _ => (c1_famTC_nu s t).1.continuousWithinAt,
    fun t _ => c1_famTC_nu s t, fun t _ => ?_, fun t _ => ⟨(c1_famTC_nu s t).1,
      (c1_famTC_nu s t).2, ?_, future_famTC_nu s t⟩, ?_⟩⟩, fun t _ => ?_, fun s _ => ⟨?_, ?_⟩⟩
  · rw [gA_famTC_nu]
    have := pow_pos (abs_pos.2 hs0) 2
    rw [sq_abs] at this
    linarith
  · rw [gA_famTC_nu]
    have := pow_pos (abs_pos.2 hs0) 2
    rw [sq_abs] at this
    linarith
  · rw [energy_nuTC]
    have := pow_pos (abs_pos.2 hs0) 2
    rw [sq_abs] at this
    linarith
  · rw [hgeo, famTC_base]
  · exact famTC_start nuTC nuTC_zero s
  · rw [hgeo]; exact famTC_end nuTC nuTC_end s

/-! ### Negative controls -/

/-- **N1.** -/
theorem tcZeroParamNull : TCZeroParamNull := by
  refine ⟨fun t => by rw [famDensity_nuTC]; ring, fun h => ?_⟩
  have h0 := h 0 ⟨le_rfl, by norm_num⟩
  have : TwoChart.S.gA (famTC nuTC 0) (vel (famTC nuTC 0)) (vel (famTC nuTC 0)) 0 = 0 := by
    rw [gA_famTC_nu]; ring
  rw [this] at h0
  exact lt_irrefl 0 h0

theorem phiD_zero : phiD 0 = -(6 / 5) := by simp [phiD]

/-- **N2.** -/
theorem tcUncorrectedSpacelike : TCUncorrectedSpacelike := by
  have hd0 : ∀ s : ℝ, famDensity TwoChart.S (famTC fun _ => 0) s 0 = 6 / 25 * s ^ 2 := by
    intro s; rw [famDensity_zero, phiD_zero]; ring
  refine ⟨fun s hs0 => ?_, ?_⟩
  · have hpos : 0 < s ^ 2 := by
      have := pow_pos (abs_pos.2 hs0) 2
      rwa [sq_abs] at this
    refine ⟨famTC_start (fun _ => 0) rfl s, famTC_end (fun _ => 0) rfl s, ?_, fun h => ?_, ?_⟩
    · rw [hd0]; positivity
    · have h0 := h 0 ⟨le_rfl, by norm_num⟩
      have : TwoChart.S.gA (famTC (fun _ => 0) s) (vel (famTC (fun _ => 0) s))
          (vel (famTC (fun _ => 0) s)) 0 = 6 / 25 * s ^ 2 := hd0 s
      rw [this] at h0
      linarith
    · rw [energy_zero]; linarith
  · have hfun : (fun s => famDensity TwoChart.S (famTC fun _ => 0) s 0) =
        fun s : ℝ => 6 / 25 * s ^ 2 := funext hd0
    have hd1 : deriv (fun s : ℝ => 6 / 25 * s ^ 2) = fun s => 6 / 25 * (2 * s) := by
      funext s
      have h := (hasDerivAt_pow 2 s).const_mul (6 / 25 : ℝ)
      rw [h.deriv]
      ring
    have hd2 : deriv (fun s : ℝ => 6 / 25 * (2 * s)) 0 = 12 / 25 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_mul (6 / 25 : ℝ)
      rw [show (fun s : ℝ => 6 / 25 * (2 * s)) = fun s => 6 / 25 * (2 * id s) from rfl, h.deriv]
      norm_num
    rw [hfun, hd1, hd2]
    norm_num

/-- **N3.** -/
theorem tcReversedPast : TCReversedPast := by
  intro s hs0
  have hpos : 0 < s ^ 2 := by
    have := pow_pos (abs_pos.2 hs0) 2
    rwa [sq_abs] at this
  set c : ℝ → StrictC2.E4 := fun r => famPhys nuTC s (5 / 2 - r) with hc_def
  have hder : ∀ r : ℝ, HasDerivAt c (-(famVel nuD s (5 / 2 - r))) r := by
    intro r
    have hin : HasDerivAt (fun r : ℝ => 5 / 2 - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (5 / 2 : ℝ)
    have h := (hasDerivAt_famVel_nu s (5 / 2 - r)).scomp r hin
    rw [neg_one_smul] at h
    exact h
  have hrev : revTC s = fun r => H.symm (c r) := rfl
  have hgA : ∀ t, TwoChart.S.gA (revTC s) (vel (revTC s)) (vel (revTC s)) t =
      -(14 / 125) * s ^ 2 := by
    intro t
    rw [hrev, gA_physCurve hder t]
    have hn : ∀ (B : StrictC2.E4 →L[ℝ] StrictC2.E4 →L[ℝ] ℝ) (v : StrictC2.E4), B (-v) (-v) = B v v :=
      fun B v => by simp
    rw [hn, hc_def, g_famVel]
    simp only [nuD, phiD]
    ring
  have hpast : ∀ t, ¬ TwoChart.S.IsFutureVecC2 (revTC s t) (vel (revTC s) t) := by
    intro t hf
    rw [hrev] at hf
    have h := (isFuture_physCurve hder t).1 hf
    have := famVel_time_pos s (5 / 2 - t)
    simp only [Pi.neg_apply] at h
    linarith
  refine ⟨fun t _ => ?_, fun t _ => hpast t, fun h => hpast 0 (h 0 ⟨le_rfl, by norm_num⟩).2.2.2⟩
  rw [hgA]; linarith

/-- **N4.** -/
theorem tcDirectionX : TCDirectionX := by
  intro s hs0
  have hpos : 0 < s ^ 2 := by
    have := pow_pos (abs_pos.2 hs0) 2
    rwa [sq_abs] at this
  set c : ℝ → StrictC2.E4 := fun t => ![-5 / 4 + t, s * (1 - 2 * t / 5), -5 / 4 + t, 0]
    with hc_def
  have hder : ∀ r : ℝ, HasDerivAt c (![1, -(2 / 5) * s, 1, 0] : StrictC2.E4) r := by
    intro r
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · show HasDerivAt (fun t : ℝ => -5 / 4 + t) 1 r
      simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
    · show HasDerivAt (fun t : ℝ => s * (1 - 2 * t / 5)) (-(2 / 5) * s) r
      have h := (hasDerivAt_theta r).const_mul s
      refine h.congr_deriv ?_
      ring
    · show HasDerivAt (fun t : ℝ => -5 / 4 + t) 1 r
      simpa using (hasDerivAt_id r).const_add (-5 / 4 : ℝ)
    · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r
      exact hasDerivAt_const r (0 : ℝ)
  have hdens : ∀ t : ℝ, famDensity TwoChart.S famXTC s t =
      4 / 25 * s ^ 2 * StrictC2.a (-5 / 4 + t) ^ 2 := by
    intro t
    show TwoChart.S.gA (fun r => H.symm (c r)) (vel (fun r => H.symm (c r)))
      (vel (fun r => H.symm (c r))) t = _
    rw [gA_physCurve hder t, hc_def, strictC2_g_vec]
    simp
    ring
  refine ⟨?_, ?_, hdens, fun t _ => ?_⟩
  · show H.symm (c 0) = H.symm (sigPhys (0 + s • uStd 0))
    congr 1
    funext k
    fin_cases k <;> simp [hc_def, sigPhys, uStd]
  · show H.symm (c (5 / 2)) = H.symm ![-5 / 4 + 5 / 2, 0, -5 / 4 + 5 / 2, 0]
    congr 1
    funext k
    fin_cases k
    · simp [hc_def]
    · simp [hc_def]
      norm_num
    · simp [hc_def]
    · simp [hc_def]
  · rw [hdens]
    have ha := pow_pos (StrictC2.a_pos (-5 / 4 + t)) 2
    positivity

/-- **N5 (scope evidence): cross-chart and non-straight.** -/
theorem tcCrossChart : TCCrossChart := by
  obtain ⟨-, hch, -, -, hgeo⟩ := nullNormalData_sigTC
  have hHg : ∀ t : ℝ, (H (gamTC t)) 0 = -5 / 4 + t := fun t => by
    rw [gamTC, H_H_symm']; simp
  have hnotM : gamTC (5 / 2) ∉ eMinus.source := by
    rw [eMinus_source]; show ¬ (H (gamTC (5 / 2))) 0 < 1
    rw [hHg]; norm_num
  have hnotP : gamTC 0 ∉ ePlus.source := by
    rw [ePlus_source]; show ¬ -1 < (H (gamTC 0)) 0
    rw [hHg]; norm_num
  refine ⟨fun e he => ?_, ?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · rcases mem_atlas_iff.1 he with rfl | rfl
    · exact ⟨5 / 2, ⟨by norm_num, le_rfl⟩, hnotM⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, hnotP⟩
  · rw [hgeo, hch]; exact hnotM
  · intro h
    have h1 := congrFun h 1
    simp only [ePlus_apply, P, gamTC, H_H_symm', Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      StrictC2.ev] at h1
    simp at h1
    norm_num at h1
  · refine chartAt_eq_minus ?_
    rw [H_famTC, famPhys_zero nuTC nuTC_zero s]
    simp
    nlinarith [sq_nonneg s]
  · refine chartAt_eq_plus ?_
    rw [H_famTC, famPhys_end nuTC nuTC_end s]
    simp
    norm_num

/-- **All SG-38 direct controls.** -/
theorem sg38Controls : SG38Controls :=
  ⟨tcSurfaceData, tcFamilyClosedForm, tcFamilyWitness, tcZeroParamNull, tcUncorrectedSpacelike,
    tcReversedPast, tcDirectionX, tcCrossChart⟩

end SG38Spec.Control

end SingularityLab.Geometry



