import SingularityLab.Geometry.C2NullRadialImage
import Mathlib.Order.Monotone.Union

/-!
# Original finite C² causal curves follow one null radial geodesic

All pieces use the same original starting point as logarithm base. The null
log derivative makes the normalized direction constant on each piece; the
positive log time at junctions then identifies these directions. The full
closed original curve is an increasing continuous reparametrization of one
actual future null geodesic. The original parameter need not be affine.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normalized_log_hasDerivAt_zero (L : E →L[ℝ] ℝ)
    {w : ℝ → E} {k t : ℝ} (hw : HasDerivAt w (k • w t) t) (hL : L (w t) ≠ 0) :
    HasDerivAt (fun s => (L (w s))⁻¹ • w s) 0 t := by
  have hd := ((L.hasFDerivAt.comp_hasDerivAt t hw).inv hL).smul hw
  refine hd.congr_deriv ?_
  rw [smul_smul, ← add_smul]
  have hz : (L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2 = 0 := by
    simp only [map_smul, smul_eq_mul]
    field_simp [hL]
    <;> ring
  change ((L (w t))⁻¹ * k + -L (k • w t) / L (w t) ^ 2) • w t = 0
  rw [hz, zero_smul]

/-- Finite concatenation preserves strict scalar growth and a direction constant
wherever the scalar is positive. Equality at the actual junction is used internally. -/
private theorem pw_strict_direction {Y : Type*} {Q : (ℝ → Y) → ℝ → ℝ → Prop}
    (hQlt : ∀ σ a b, Q σ a b → a < b) (F : Y → ℝ) (N : Y → E) (P : Y → Prop)
    (hpiece : ∀ σ a b, Q σ a b → (∀ t ∈ Icc a b, P (σ t)) →
      StrictMonoOn (fun t => F (σ t)) (Icc a b) ∧
        ∀ t ∈ Icc a b, 0 < F (σ t) → N (σ t) = N (σ b))
    {c : ℝ → Y} {a b : ℝ} (hc : PWC2 Q c a b)
    (hP : ∀ t ∈ Icc a b, P (c t)) :
    StrictMonoOn (fun t => F (c t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < F (c t) → N (c t) = N (c b) := by
  revert hP
  induction hc with
  | @piece a b σ hσ heq =>
    intro hP
    obtain ⟨hm, hn⟩ := hpiece σ a b hσ (fun t ht => by rw [← heq ht]; exact hP t ht)
    have hb : b ∈ Icc a b := ⟨(hQlt _ _ _ hσ).le, le_rfl⟩
    constructor
    · intro s hs t ht hst
      simpa only [heq hs, heq ht] using hm hs ht hst
    · intro t ht hp
      rw [heq ht, heq hb]
      exact hn t ht (by simpa only [heq ht] using hp)
  | @trans a b d h₁ h₂ ih₁ ih₂ =>
    intro hP
    have hab := h₁.lt hQlt
    have hbd := h₂.lt hQlt
    obtain ⟨hm₁, hn₁⟩ := ih₁ (fun t ht => hP t ⟨ht.1, ht.2.trans hbd.le⟩)
    obtain ⟨hm₂, hn₂⟩ := ih₂ (fun t ht => hP t ⟨hab.le.trans ht.1, ht.2⟩)
    constructor
    · simpa only [Icc_union_Icc_eq_Icc hab.le hbd.le] using
        hm₁.union hm₂ (isGreatest_Icc hab.le) (isLeast_Icc hbd.le)
    · intro t ht hp
      rcases le_or_gt t b with htb | hbt
      · have ht' : t ∈ Icc a b := ⟨ht.1, htb⟩
        have hbpos : 0 < F (c b) := hp.trans_le (hm₁.monotoneOn ht' ⟨hab.le, le_rfl⟩ htb)
        exact (hn₁ t ht' hp).trans (hn₂ b ⟨le_rfl, hbd.le⟩ hbpos)
      · exact hn₂ t ⟨hbt.le, ht.2⟩ hp

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The derivative calculation uses a common base, which need not be this
piece's initial point. Nonzero log is derived by the local extremum argument. -/
private theorem fixed_base_log_deriv
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) {x : X}
    (hx : x ∈ chartBallSet e (e p) ro)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (hcone : ∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t))
    (hzero : ∀ t ∈ Icc a b, S.logQ e he Φ x (c t) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    logVec e Φ x (c t) ≠ 0 ∧ ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun s => logVec e Φ x (c s)) (k • logVec e Φ x (c t)) t := by
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hyt := hcR t htI
  let η : ℝ → E := fun s => e (c s)
  let w : E := Φ (e x) (η t)
  let P : E := fderiv ℝ (S.expRead e (e x)) w w
  have hct := hc.2 t htI
  have hd : DifferentiableAt ℝ η t :=
    (contDiffAt_chart_of_pref hct.1 hct.2.1 he hyt.1).differentiableAt (by norm_num)
  have hdict := piece_chart_cone he hyt.1 hct.1 hct.2.1 hct.2.2.1
    hct.2.2.2.1 hct.2.2.2.2
  have hrel : S.coneC0 e he (e x) w := hcone t htI
  have hw0 : w ≠ 0 := by
    intro hw
    have hread := log_exp hL hx.2 hyt.2
    change S.expRead e (e x) w = η t at hread
    rw [hw, expRead_zero hZ (ball_r_sub hL hx.2)] at hread
    obtain ⟨v, hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
    have hDzero := fderiv_expRead_zero hZ (ball_r_sub hL hx.2)
    have hv : v = deriv η t := by
      change deriv η t = fderiv ℝ (S.expRead e (e x)) w v at hchain
      rw [hw, hDzero] at hchain
      exact hchain.symm
    let L : E →L[ℝ] ℝ := (S.metric e he).g (e x) (S.timeField e he (e x))
    have hlin : HasDerivAt (fun s => L (Φ (e x) (η s))) (L v) t :=
      L.hasFDerivAt.comp_hasDerivAt t hlogder
    have hmax : IsLocalMax (fun s => L (Φ (e x) (η s))) t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change L (Φ (e x) (η s)) ≤ L w
      rw [hw, map_zero]
      exact (hcone s (Ioo_subset_Icc_self hs)).2
    have hz := hmax.hasDerivAt_eq_zero hlin
    have hneg : L v < 0 := by
      change (S.metric e he).g (e x) (S.timeField e he (e x)) v < 0
      rw [hread, hv]
      exact hdict.2.1
    linarith
  obtain ⟨hP, hPnorm⟩ := log_radial hD hκ hL hR hG hx.2 hyt.2
    (coneC_of_c0 hrel hw0)
  have hqd := hasDerivAt_logQ hD hL hG hx.2 hyt.2 hd
  have heq : (fun s => (S.metric e he).g (e x)
      (Φ (e x) (η s)) (Φ (e x) (η s))) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hzero s (Ioo_subset_Icc_self hs)
  have hder0 := hqd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq)
  have horth : (S.metric e he).g (η t) P (deriv η t) = 0 := by
    rw [(isLorentzian_target (e.map_source hyt.1)).symm]
    change 2 * (S.metric e he).g (η t) (deriv η t) P = 0 at hder0
    linarith
  obtain ⟨hPnull, hvnull, k, hk, hparallel⟩ := SG27Cone.parallel_of_inner_zero
    (isLorentzian_target (e.map_source hyt.1))
    (timeField_neg_target (e.map_source hyt.1)) hP.2.1 hP.1
    (coneC_time_neg (e.map_source hyt.1) hP) hdict.1.2.1 hdict.1.1 hdict.2.1 horth
  obtain ⟨w', hlogder, hchain⟩ := hasDerivAt_log hL hx.2 hyt.2 hd
  have hw' : w' = k • w := by
    apply fderiv_expRead_injective hL (ball_r_sub hL hx.2) (log_mem hL hx.2 hyt.2)
    rw [← hchain, map_smul]
    exact hparallel
  refine ⟨hw0, k, hk, ?_⟩
  simpa only [logVec_apply, hw'] using hlogder

/-- On one original piece, log time increases strictly and normalized log
is constant on the positive-time part of the closed interval. -/
private theorem fixed_base_piece_control
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ) {x : X}
    (hx : x ∈ chartBallSet e (e p) ro)
    {c : ℝ → X} {a b : ℝ} (hc : S.CCPiece c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (hcone : ∀ t ∈ Icc a b, S.logRel0 e he Φ x (c t))
    (hzero : ∀ t ∈ Icc a b, S.logQ e he Φ x (c t) = 0) :
    let L : E →L[ℝ] ℝ := -((S.metric e he).g (e x) (S.timeField e he (e x)))
    let f : ℝ → ℝ := fun t => L (logVec e Φ x (c t))
    StrictMonoOn f (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < f t →
      (f t)⁻¹ • logVec e Φ x (c t) = (f b)⁻¹ • logVec e Φ x (c b) := by
  have hrig := fun t (ht : t ∈ Ioo a b) => fixed_base_log_deriv hcmp hx hc hcR hcone hzero ht
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  let w : ℝ → E := fun t => logVec e Φ x (c t)
  let L : E →L[ℝ] ℝ := -((S.metric e he).g (e x) (S.timeField e he (e x)))
  let f : ℝ → ℝ := fun t => L (w t)
  let n : ℝ → E := fun t => (f t)⁻¹ • w t
  change StrictMonoOn f (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < f t → n t = n b
  have hwcont : ContinuousOn w (Icc a b) := by
    intro t ht
    have hct := hc.2 t ht
    have hd : DifferentiableAt ℝ (fun s => e (c s)) t :=
      (contDiffAt_chart_of_pref hct.1 hct.2.1 he (hcR t ht).1).differentiableAt (by norm_num)
    obtain ⟨v, hdv, -⟩ := hasDerivAt_log hL hx.2 (hcR t ht).2 hd
    exact hdv.continuousAt.continuousWithinAt
  have hfcont : ContinuousOn f (Icc a b) := L.continuous.comp_continuousOn hwcont
  have hfpos : ∀ t ∈ Ioo a b, 0 < f t := by
    intro t ht
    exact neg_pos.mpr (coneC_time_neg (hD.1 (ball_r_sub hL hx.2))
      (coneC_of_c0 (hcone t (Ioo_subset_Icc_self ht)) (hrig t ht).1))
  have hfstrict : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfcont
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨k, hk, hwd⟩ := (hrig t ht).2
    have hd : HasDerivAt f (L (k • w t)) t := L.hasFDerivAt.comp_hasDerivAt t hwd
    rw [hd.deriv, map_smul]
    exact mul_pos hk (hfpos t ht)
  have hfb : 0 < f b := by
    have hfa : 0 ≤ f a := neg_nonneg.mpr (hcone a ⟨le_rfl, hc.1.le⟩).2
    exact hfa.trans_lt (hfstrict ⟨le_rfl, hc.1.le⟩ ⟨hc.1.le, le_rfl⟩ hc.1)
  let K : Set ℝ := Icc a b ∩ {t | 0 < f t}
  have hsub : Ioo a b ⊆ K := fun t ht => ⟨Ioo_subset_Icc_self ht, hfpos t ht⟩
  have hncont : ContinuousOn n K :=
    ((hfcont.mono inter_subset_left).inv₀ (fun t ht => ht.2.ne')).smul
      (hwcont.mono inter_subset_left)
  have hnder : ∀ t ∈ Ioo a b, HasDerivAt n 0 t := by
    intro t ht
    obtain ⟨k, hk, hwd⟩ := (hrig t ht).2
    exact normalized_log_hasDerivAt_zero L hwd (hfpos t ht).ne'
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith [hc.1]
  have hnconst : EqOn n (fun _ => n m) (Ioo a b) := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hnder s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hnder s hs).deriv) ht hm
  have hnconst' : EqOn n (fun _ => n m) K :=
    hnconst.of_subset_closure hncont continuousOn_const hsub
      (by rw [closure_Ioo hc.1.ne]; exact inter_subset_left)
  exact ⟨hfstrict, fun t ht hp => (hnconst' ⟨ht, hp⟩).trans
    (hnconst' ⟨⟨hc.1.le, le_rfl⟩, hfb⟩).symm⟩

/-- An original finite piecewise C¹ causal curve with nonchronological
endpoints follows one actual future null radial geodesic on its whole closed
interval. Junction compatibility is derived, without a geodesic premise on
any input piece or a differentiability premise at its junctions. -/
theorem c2_pw_null_radial_param
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ StrictMonoOn θ (Icc a b) ∧
      θ a = 0 ∧ θ b = 1 ∧
      (∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 ∧ c t = S.radialC e Φ (c a) (c b) (θ t)) ∧
      S.IsSpacetimeGeodesic (S.radialC e Φ (c a) (c b)) (Ioo (-κ) (1 + κ)) ∧
      S.CCPiece (S.radialC e Φ (c a) (c b)) 0 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, S.gA (S.radialC e Φ (c a) (c b))
        (vel (S.radialC e Φ (c a) (c b))) (vel (S.radialC e Φ (c a) (c b))) s = 0) := by
  have hzero := logQ_eq_zero_of_c2_nonchron hcmp hc hcR haU hbU hnot
  have hcmp0 := hcmp
  rcases hcmp with ⟨hdata, hv, hq, hspc, hspt, hpwc, hpwt, hconn, hrmax⟩
  rcases hdata with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hx := hUR haU
  let w : ℝ → E := fun t => logVec e Φ (c a) (c t)
  let L : E →L[ℝ] ℝ := -((S.metric e he).g (e (c a)) (S.timeField e he (e (c a))))
  let f : ℝ → ℝ := fun t => L (w t)
  let n : ℝ → E := fun t => (f t)⁻¹ • w t
  have hwcont : ContinuousOn w (Icc a b) := by
    intro t ht
    have hchart : ContinuousWithinAt (fun s => e (c s)) (Icc a b) t :=
      (e.continuousAt (hcR t ht).1).comp_continuousWithinAt (hc.continuousOn t ht)
    have hprod : ContinuousWithinAt (fun s : ℝ => (e (c a), e (c s))) (Icc a b) t :=
      continuousWithinAt_const.prodMk hchart
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun s : ℝ => (e (c a), e (c s))) (x := t)
      (contDiffAt_log hL hx.2 (hcR t ht).2).continuousAt hprod
  have hfcont : ContinuousOn f (Icc a b) := L.continuous.comp_continuousOn hwcont
  obtain ⟨hrelall, -, -, -⟩ := hpwc (c a) hx c a b hc hcR (logRel0_self hL hx)
  let F : X → ℝ := fun y => L (logVec e Φ (c a) y)
  let N : X → E := fun y => (F y)⁻¹ • logVec e Φ (c a) y
  let P : X → Prop := fun y => y ∈ chartBallSet e (e p) ro ∧
    S.logRel0 e he Φ (c a) y ∧ S.logQ e he Φ (c a) y = 0
  have hpiece : ∀ σ u v, S.CCPiece σ u v → (∀ t ∈ Icc u v, P (σ t)) →
      StrictMonoOn (fun t => F (σ t)) (Icc u v) ∧
        ∀ t ∈ Icc u v, 0 < F (σ t) → N (σ t) = N (σ v) := by
    intro σ u v hσ hP
    exact fixed_base_piece_control hcmp0 hx hσ
      (fun t ht => (hP t ht).1) (fun t ht => (hP t ht).2.1)
      (fun t ht => (hP t ht).2.2)
  obtain ⟨hfstrict, hnconst⟩ := pw_strict_direction (Q := S.CCPiece) (fun _ _ _ hσ => hσ.1) F N P
    hpiece hc (fun t ht => ⟨hcR t ht, hrelall t ht, hzero t ht⟩)
  change StrictMonoOn f (Icc a b) at hfstrict
  change ∀ t ∈ Icc a b, 0 < f t → n t = n b at hnconst
  have hwa : w a = 0 := log_self hL hx.2
  have hfa : f a = 0 := by change L (w a) = 0; rw [hwa, map_zero]
  have hfb : 0 < f b := by
    simpa only [hfa] using hfstrict ha hb hab
  have hfpos' : ∀ t ∈ Ioc a b, 0 < f t := by
    intro t ht
    simpa only [hfa] using hfstrict ha ⟨ht.1.le, ht.2⟩ ht.1
  have hwrel : ∀ t ∈ Icc a b, w t = (f t / f b) • w b := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t; rw [hfa, zero_div, zero_smul]; exact hwa
    · have hn := hnconst t ht (hfpos' t ⟨h, ht.2⟩)
      change (f t)⁻¹ • w t = (f b)⁻¹ • w b at hn
      have hv := congrArg (fun v : E => f t • v) hn
      simpa only [smul_smul, mul_inv_cancel₀ (hfpos' t ⟨h, ht.2⟩).ne', one_smul,
        div_eq_mul_inv] using hv
  let θ : ℝ → ℝ := fun t => f t / f b
  have hθcont : ContinuousOn θ (Icc a b) := hfcont.div_const _
  have hθstrict : StrictMonoOn θ (Icc a b) := by
    intro s hs t ht hst
    exact (div_lt_div_iff_of_pos_right hfb).2 (hfstrict hs ht hst)
  have hθa : θ a = 0 := by simp only [θ, hfa, zero_div]
  have hθb : θ b = 1 := by simp only [θ, div_self hfb.ne']
  have hθrange : ∀ t ∈ Icc a b, θ t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [← hθa, ← hθb]
    exact ⟨hθstrict.monotoneOn ha ht ht.1, hθstrict.monotoneOn ht hb ht.2⟩
  have hgraph : ∀ t ∈ Icc a b, c t = S.radialC e Φ (c a) (c b) (θ t) := by
    intro t ht
    have hrad := radial_basic hD hκ hL hR hx (hUR hbU) (hθrange t ht)
    apply e.injOn (hcR t ht).1 hrad.1
    rw [hrad.2.2.2.1]
    change e (c t) = S.expRead e (e (c a)) ((f t / f b) • w b)
    rw [← hwrel t ht]
    exact (log_exp hL hx.2 (hcR t ht).2).symm
  have hwb : w b ≠ 0 := by
    intro hw
    have hz : f b = 0 := by change L (w b) = 0; rw [hw, map_zero]
    linarith
  refine ⟨θ, hθcont, hθstrict, hθa, hθb, fun t ht => ⟨hθrange t ht, hgraph t ht⟩,
    ?_, radial_ccPiece hD hκ hL hR hG hx (hUR hbU) ⟨hwb, hrelall b hb⟩, ?_⟩
  · exact (hD.2.1 (e (c a)) (ball_r_sub hL hx.2) (w b) (log_mem hL hx.2 (hUR hbU).2)).2.1
  · intro s hs
    rw [radial_gA hD hκ hL hR hG hx (hUR hbU) hs]
    exact hzero b hb

/-- The increasing parameter covers the whole radial segment; the two closed-interval
images are exactly equal, including both endpoints. -/
theorem c2_pw_null_radial_image
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    (hcR : ∀ t ∈ Icc a b, c t ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    c '' Icc a b = S.radialC e Φ (c a) (c b) '' Icc (0 : ℝ) 1 := by
  obtain ⟨θ, hθcont, hθstrict, hθa, hθb, hgraph, hgeo, hcc, hnull⟩ :=
    c2_pw_null_radial_param hcmp hc hcR haU hbU hnot
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨θ t, (hgraph t ht).1, (hgraph t ht).2.symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : s ∈ Icc (θ a) (θ b) := by simpa only [hθa, hθb] using hs
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc (hc.lt (fun _ _ _ hσ => hσ.1)).le hθcont hs'
    exact ⟨t, ht, (hgraph t ht).2.trans (congrArg (S.radialC e Φ (c a) (c b)) hθt)⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
