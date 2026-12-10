import SingularityLab.Geometry.C2SpacetimeDefs
import SingularityLab.Geometry.C2ExampleDefs

/-!
# SG-19 (input construction): an explicit two-chart smooth atlas carrying the strict `C²` metric

This module only **constructs the input object** of the SG-19 control; the control theorems are in
`C2TwoChart` (proved after the C1 checkpoint).

* `Carrier` is a fresh wrapper type `⟨coord : E4⟩` (not `E4` itself, so the default self-atlas of
  `E4` is never involved); its topology is induced by `coord`, `H : Carrier ≃ₜ E4` is the actual
  homeomorphism, and `T2Space`/`SecondCountableTopology` are transported along `H`.
* `P(t,x,y,z) = (t, x + t², y, z)` with polynomial inverse `Pinv` (global `C^∞`, not the SG-18
  `C³`-non-`C⁴` shear).
* Two proper charts: `eMinus = H` on `{t < 1}`, `ePlus = P ∘ H` on `{t > -1}`; the atlas is exactly
  `{eMinus, ePlus}`, `chartAt p` is `eMinus` iff `t(p) < 0`; the four transitions are `id`, `P`,
  `Pinv`, `id` (`C^∞`), giving `HasGroupoid … (contDiffGroupoid ⊤ …)`.
* Chart metrics: for every atlas chart `e`, the **actual SG-18 pullback** of the SG-17 strict metric
  `StrictC2.metric` (`g = −dt² + (1+|t|³)² dx² + dy² + dz²`) along the physical-coordinate map
  `phys e = H ∘ e.symm` restricted to `e.target` (= the restriction itself on `eMinus`, the actual
  `Pinv` pullback on `ePlus`).  `C²`/Lorentz come from SG-18 (`pullback`); overlap compatibility is
  proved from the chain rule.
* Time orientation: the physical `e₀` transported to every chart, `(D phys e)⁻¹ e₀`.
* The curve `gamma s = H⁻¹(s e₀)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace TwoChart

open ContinuousLinearMap Filter Topology Set Manifold

abbrev E4 := StrictC2.E4

/-! ### The carrier and its global homeomorphism to `E4` -/

/-- A fresh carrier type with a single coordinate field. -/
structure Carrier where
  coord : E4

instance : TopologicalSpace Carrier := TopologicalSpace.induced Carrier.coord inferInstance

/-- The actual homeomorphism `Carrier ≃ₜ E4` (`coord` and its inverse `mk`). -/
def H : Carrier ≃ₜ E4 where
  toFun := Carrier.coord
  invFun := Carrier.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

theorem H_apply (p : Carrier) : H p = p.coord := rfl

theorem H_symm_apply (y : E4) : H.symm y = ⟨y⟩ := rfl

instance : T2Space Carrier := H.isEmbedding.t2Space

instance : SecondCountableTopology Carrier := H.secondCountableTopology

/-! ### The polynomial shear -/

/-- `P(t,x,y,z) = (t, x + t², y, z)`. -/
noncomputable def P (y : E4) : E4 := y + (y 0 ^ 2) • StrictC2.ev 1

/-- `Pinv(t,x,y,z) = (t, x - t², y, z)`. -/
noncomputable def Pinv (y : E4) : E4 := y - (y 0 ^ 2) • StrictC2.ev 1

theorem P_zero (y : E4) : (P y) 0 = y 0 := by simp [P, StrictC2.ev]

theorem Pinv_zero (y : E4) : (Pinv y) 0 = y 0 := by simp [Pinv, StrictC2.ev]

theorem P_Pinv (y : E4) : P (Pinv y) = y := by
  rw [P, Pinv_zero]; simp [Pinv]

theorem Pinv_P (y : E4) : Pinv (P y) = y := by
  rw [Pinv, P_zero]; simp [P]

theorem contDiff_P {n : WithTop ℕ∞} : ContDiff ℝ n P :=
  contDiff_id.add (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).smul contDiff_const)

theorem contDiff_Pinv {n : WithTop ℕ∞} : ContDiff ℝ n Pinv :=
  contDiff_id.sub (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).smul contDiff_const)

/-! ### The two charts -/

/-- `eMinus = H` restricted to `{t < 1}`. -/
noncomputable def eMinus : OpenPartialHomeomorph Carrier E4 where
  toFun := H
  invFun := H.symm
  source := {p | (H p) 0 < 1}
  target := {y | y 0 < 1}
  map_source' := fun _ hp => hp
  map_target' := fun _ hy => hy
  left_inv' := fun p _ => H.symm_apply_apply p
  right_inv' := fun y _ => H.apply_symm_apply y
  open_source := isOpen_lt ((continuous_apply 0).comp H.continuous) continuous_const
  open_target := isOpen_lt (continuous_apply 0) continuous_const
  continuousOn_toFun := H.continuous.continuousOn
  continuousOn_invFun := H.symm.continuous.continuousOn

/-- `ePlus = P ∘ H` restricted to `{t > -1}`. -/
noncomputable def ePlus : OpenPartialHomeomorph Carrier E4 where
  toFun := fun p => P (H p)
  invFun := fun y => H.symm (Pinv y)
  source := {p | -1 < (H p) 0}
  target := {y | -1 < y 0}
  map_source' := fun p hp => by
    show -1 < (P (H p)) 0
    rw [P_zero]; exact hp
  map_target' := fun y hy => by
    show -1 < (H (H.symm (Pinv y))) 0
    rw [H.apply_symm_apply, Pinv_zero]; exact hy
  left_inv' := fun p _ => by
    show H.symm (Pinv (P (H p))) = p
    rw [Pinv_P, H.symm_apply_apply]
  right_inv' := fun y _ => by
    show P (H (H.symm (Pinv y))) = y
    rw [H.apply_symm_apply, P_Pinv]
  open_source := isOpen_lt continuous_const ((continuous_apply 0).comp H.continuous)
  open_target := isOpen_lt continuous_const (continuous_apply 0)
  continuousOn_toFun := ((contDiff_P (n := 0)).continuous.comp H.continuous).continuousOn
  continuousOn_invFun := (H.symm.continuous.comp (contDiff_Pinv (n := 0)).continuous).continuousOn

theorem eMinus_apply (p : Carrier) : eMinus p = H p := rfl

theorem eMinus_symm_apply (y : E4) : eMinus.symm y = H.symm y := rfl

theorem ePlus_apply (p : Carrier) : ePlus p = P (H p) := rfl

theorem ePlus_symm_apply (y : E4) : ePlus.symm y = H.symm (Pinv y) := rfl

theorem eMinus_source : eMinus.source = {p | (H p) 0 < 1} := rfl

theorem eMinus_target : eMinus.target = {y | y 0 < 1} := rfl

theorem ePlus_source : ePlus.source = {p | -1 < (H p) 0} := rfl

theorem ePlus_target : ePlus.target = {y | -1 < y 0} := rfl

/-! ### The explicit atlas -/

/-- The charted-space structure: atlas `{eMinus, ePlus}`, `chartAt p = eMinus` iff `t(p) < 0`. -/
noncomputable instance : ChartedSpace E4 Carrier where
  atlas := {eMinus, ePlus}
  chartAt p := if (H p) 0 < 0 then eMinus else ePlus
  mem_chart_source p := by
    by_cases h : (H p) 0 < 0
    · rw [if_pos h]; show (H p) 0 < 1; linarith
    · rw [if_neg h]; show -1 < (H p) 0; linarith [not_lt.1 h]
  chart_mem_atlas p := by
    by_cases h : (H p) 0 < 0
    · rw [if_pos h]; exact mem_insert _ _
    · rw [if_neg h]; exact mem_insert_of_mem _ rfl

theorem atlas_eq : atlas E4 Carrier = {eMinus, ePlus} := rfl

theorem chartAt_eq (p : Carrier) : chartAt E4 p = if (H p) 0 < 0 then eMinus else ePlus := rfl

theorem eMinus_mem : eMinus ∈ atlas E4 Carrier := mem_insert _ _

theorem ePlus_mem : ePlus ∈ atlas E4 Carrier := mem_insert_of_mem _ rfl

theorem mem_atlas_iff {e : OpenPartialHomeomorph Carrier E4} :
    e ∈ atlas E4 Carrier ↔ e = eMinus ∨ e = ePlus := Iff.rfl

theorem coe_trans_mm : ⇑(eMinus.symm.trans eMinus) = id := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id]
  exact H.apply_symm_apply y

theorem coe_trans_mp : ⇑(eMinus.symm.trans ePlus) = P := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  show P (H (H.symm y)) = P y
  rw [H.apply_symm_apply]

theorem coe_trans_pm : ⇑(ePlus.symm.trans eMinus) = Pinv := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  exact H.apply_symm_apply (Pinv y)

theorem coe_trans_pp : ⇑(ePlus.symm.trans ePlus) = id := by
  funext y; simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, id]
  show P (H (H.symm (Pinv y))) = y
  rw [H.apply_symm_apply, P_Pinv]

/-- The four transitions are `id`, `P`, `Pinv`, `id`: the atlas is smooth. -/
instance : HasGroupoid Carrier (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) := by
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E4)) ?_
  intro e e' he he'
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id]
  rcases mem_atlas_iff.1 he with rfl | rfl <;> rcases mem_atlas_iff.1 he' with rfl | rfl
  · rw [coe_trans_mm]; exact contDiff_id.contDiffOn
  · rw [coe_trans_mp]; exact contDiff_P.contDiffOn
  · rw [coe_trans_pm]; exact contDiff_Pinv.contDiffOn
  · rw [coe_trans_pp]; exact contDiff_id.contDiffOn

/-! ### Physical coordinates of a chart and their derivatives -/

/-- Physical coordinates read from chart coordinates: `phys e = H ∘ e.symm`. -/
noncomputable def phys (e : OpenPartialHomeomorph Carrier E4) (y : E4) : E4 := H (e.symm y)

theorem phys_eMinus : phys eMinus = id := funext fun y => H.apply_symm_apply y

theorem phys_ePlus : phys ePlus = Pinv := funext fun y => H.apply_symm_apply (Pinv y)

theorem contDiff_phys {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier)
    {n : WithTop ℕ∞} : ContDiff ℝ n (phys e) := by
  rcases mem_atlas_iff.1 he with rfl | rfl
  · rw [phys_eMinus]; exact contDiff_id
  · rw [phys_ePlus]; exact contDiff_Pinv

/-- `u ↦ u⁰ e₁`. -/
noncomputable def Kmap : E4 →L[ℝ] E4 := (ContinuousLinearMap.proj (0 : Fin 4)).smulRight (StrictC2.ev 1)

theorem Kmap_apply (u : E4) : Kmap u = (u 0) • StrictC2.ev 1 := rfl

/-- `DP_y u = u + 2 y⁰ u⁰ e₁`. -/
noncomputable def DP (y : E4) : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 + (2 * y 0) • Kmap

/-- `DPinv_y u = u − 2 y⁰ u⁰ e₁`. -/
noncomputable def DPinv (y : E4) : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 - (2 * y 0) • Kmap

theorem DP_apply (y u : E4) : DP y u = u + (2 * y 0 * u 0) • StrictC2.ev 1 := by
  simp [DP, Kmap_apply, smul_smul]

theorem DPinv_apply (y u : E4) : DPinv y u = u - (2 * y 0 * u 0) • StrictC2.ev 1 := by
  simp [DPinv, Kmap_apply, smul_smul]

theorem hasFDerivAt_sq0 (y : E4) :
    HasFDerivAt (fun z : E4 => (z 0 ^ 2) • (StrictC2.ev 1 : E4)) ((2 * y 0) • Kmap) y := by
  have h0 : HasFDerivAt (fun z : E4 => z 0) (ContinuousLinearMap.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) y :=
    hasFDerivAt_apply 0 y
  refine ((h0.pow 2).smul_const (StrictC2.ev 1 : E4)).congr_fderiv ?_
  ext u i
  simp [Kmap_apply]; ring

theorem hasFDerivAt_P (y : E4) : HasFDerivAt P (DP y) y :=
  (hasFDerivAt_id y).add (hasFDerivAt_sq0 y)

theorem hasFDerivAt_Pinv (y : E4) : HasFDerivAt Pinv (DPinv y) y :=
  (hasFDerivAt_id y).sub (hasFDerivAt_sq0 y)

theorem fderiv_phys_eMinus (y : E4) : fderiv ℝ (phys eMinus) y = ContinuousLinearMap.id ℝ E4 := by
  rw [phys_eMinus]; exact fderiv_id

theorem fderiv_phys_ePlus (y : E4) : fderiv ℝ (phys ePlus) y = DPinv y := by
  rw [phys_ePlus]; exact (hasFDerivAt_Pinv y).fderiv

theorem DPinv_DP (y u : E4) : DPinv y (DP y u) = u := by
  rw [DPinv_apply, DP_apply]
  have : (u + (2 * y 0 * u 0) • (StrictC2.ev 1 : E4)) 0 = u 0 := by simp [StrictC2.ev]
  rw [this]; abel

theorem DP_DPinv (y u : E4) : DP y (DPinv y u) = u := by
  rw [DP_apply, DPinv_apply]
  have : (u - (2 * y 0 * u 0) • (StrictC2.ev 1 : E4)) 0 = u 0 := by simp [StrictC2.ev]
  rw [this]; abel

theorem isInvertible_DPinv (y : E4) : (DPinv y).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := DP y)
    (ContinuousLinearMap.ext fun u => DPinv_DP y u) (ContinuousLinearMap.ext fun u => DP_DPinv y u)

theorem isInvertible_fderiv_phys {e : OpenPartialHomeomorph Carrier E4}
    (he : e ∈ atlas E4 Carrier) (y : E4) : (fderiv ℝ (phys e) y).IsInvertible := by
  rcases mem_atlas_iff.1 he with rfl | rfl
  · rw [fderiv_phys_eMinus]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.id ℝ E4) rfl rfl
  · rw [fderiv_phys_ePlus]; exact isInvertible_DPinv y

/-- (Input construction.)  The physical-coordinate map of an atlas chart as an SG-18 `C³`
coordinate map into the strict `C²` metric (domain `e.target`). -/
noncomputable def physChart (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) :
    StrictC2.metric.ChartMapC3 where
  V := e.target
  isOpen_V := e.open_target
  φ := phys e
  c3 := (contDiff_phys he).contDiffOn
  maps := fun _ _ => mem_univ _
  invertible := fun y _ => isInvertible_fderiv_phys he y

theorem physChart_φ (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) :
    (physChart e he).φ = phys e := rfl

/-- Time orientation: the physical `e₀` read in chart `e`. -/
noncomputable def timeF (e : OpenPartialHomeomorph Carrier E4) (y : E4) : E4 :=
  (fderiv ℝ (phys e) y).inverse (StrictC2.ev 0)

theorem fderiv_phys_timeF {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier)
    (y : E4) : fderiv ℝ (phys e) y (timeF e y) = StrictC2.ev 0 :=
  (isInvertible_fderiv_phys he y).self_apply_inverse _

theorem timeF_eq {e : OpenPartialHomeomorph Carrier E4} (he : e ∈ atlas E4 Carrier) (y w : E4)
    (hw : fderiv ℝ (phys e) y w = StrictC2.ev 0) : timeF e y = w := by
  rw [timeF, ← hw]; exact (isInvertible_fderiv_phys he y).inverse_apply_self w

theorem timeF_eMinus (y : E4) : timeF eMinus y = StrictC2.ev 0 :=
  timeF_eq eMinus_mem y _ (by rw [fderiv_phys_eMinus]; rfl)

theorem timeF_ePlus (y : E4) :
    timeF ePlus y = StrictC2.ev 0 + (2 * y 0) • (StrictC2.ev 1 : E4) := by
  refine timeF_eq ePlus_mem y _ ?_
  rw [fderiv_phys_ePlus, DPinv_apply]
  have : (StrictC2.ev 0 + (2 * y 0) • (StrictC2.ev 1 : E4)) 0 = 1 := by simp [StrictC2.ev]
  rw [this, mul_one]; abel

theorem g_e0_e0 (x : E4) : StrictC2.g x (StrictC2.ev 0) (StrictC2.ev 0) = -1 := by
  rw [StrictC2.g_apply]; simp [StrictC2.ev]

/-- Physical coordinates are transition-invariant on overlaps. -/
theorem phys_transition {e e' : OpenPartialHomeomorph Carrier E4} {y : E4}
    (hy : y ∈ (transition e e').source) : phys e' (transition e e' y) = phys e y := by
  have hy' : e.symm y ∈ e'.source := by
    simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hy
    exact hy.2
  simp only [phys, transition_apply, e'.left_inv hy']

/-- Chain rule for the physical coordinates on overlaps. -/
theorem fderiv_phys_transition {e e' : OpenPartialHomeomorph Carrier E4}
    (he : e ∈ atlas E4 Carrier) (he' : e' ∈ atlas E4 Carrier) {y : E4}
    (hy : y ∈ (transition e e').source) :
    fderiv ℝ (phys e) y = (fderiv ℝ (phys e') (transition e e' y)).comp
      (fderiv ℝ (transition e e') y) := by
  have hev : phys e =ᶠ[𝓝 y] fun z => phys e' (transition e e' z) :=
    Filter.mem_of_superset ((transition e e').open_source.mem_nhds hy) fun z hz =>
      (phys_transition hz).symm
  have hτ : DifferentiableAt ℝ (transition e e') y :=
    (transition_contDiffAt he he' hy).differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ (phys e') (transition e e' y) :=
    ((contDiff_phys he' (n := 1)).differentiable (by norm_num)) _
  rw [hev.fderiv_eq]
  exact fderiv_comp y hφ hτ

/-! ### The space-time -/

/-- **The two-chart strict `C²` space-time**: in every atlas chart the actual SG-18 pullback of
`StrictC2.metric` along `phys e`, and the transported physical `e₀` as time orientation. -/
noncomputable def S : LorentzSpacetimeC2 E4 Carrier where
  metric e he := (physChart e he).pullback
  domain _ _ := rfl
  compat e he e' he' y hy := by
    ext u v
    simp only [LorentzMetricC2.ChartMapC3.pullForm_apply, LorentzMetricC2.ChartMapC3.pullback_g,
      physChart_φ]
    rw [phys_transition hy, fderiv_phys_transition he he' hy]
    rfl
  timeField e _ := timeF e
  timeField_timelike e he y _ := by
    simp only [LorentzMetricC2.ChartMapC3.pullback_g]
    show StrictC2.g (phys e y) (fderiv ℝ (phys e) y (timeF e y))
      (fderiv ℝ (phys e) y (timeF e y)) < 0
    rw [fderiv_phys_timeF he, g_e0_e0]; norm_num
  timeField_cont e he := by
    rcases mem_atlas_iff.1 he with rfl | rfl
    · exact continuousOn_const.congr fun y _ => timeF_eMinus y
    · refine (continuous_const.add (((continuous_apply 0).const_mul 2).smul
        continuous_const)).continuousOn.congr fun y _ => timeF_ePlus y
  timeField_compat e he e' he' y hy := by
    simp only [LorentzMetricC2.ChartMapC3.pullback_g]
    show StrictC2.g (phys e' (transition e e' y))
      (fderiv ℝ (phys e') (transition e e' y) (timeF e' (transition e e' y)))
      (fderiv ℝ (phys e') (transition e e' y) (fderiv ℝ (transition e e') y (timeF e y))) < 0
    have h2 : fderiv ℝ (phys e') (transition e e' y) (fderiv ℝ (transition e e') y (timeF e y)) =
        StrictC2.ev 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_phys_transition he he' hy,
        fderiv_phys_timeF he]
    rw [fderiv_phys_timeF he', h2, g_e0_e0]; norm_num

/-- The control curve `γ(s) = H⁻¹(s e₀)`. -/
noncomputable def gamma (s : ℝ) : Carrier := H.symm (s • StrictC2.ev 0)

end TwoChart

end SingularityLab.Geometry
