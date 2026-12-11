import SingularityLab.Geometry.C2HPConvention
import SingularityLab.Geometry.C2CausalCone

/-!
The original unit-timelike Ricci condition and actual all-causal convergence.

Primary p539 (3.4) is the unoriented unit-timelike HP inequality:
g_HP(v,v)=1 -> Ric_HP(v,v)<=0. The frozen C2RicciConvergence also tests
null directions.  This file proves their actual equivalence, not an alias:
unit normalization uses the actual quadratic Ricci tensor, causal vectors
are approached by actual timelike v+epsilon*timeVecC2, and the limit uses
the proved continuity of the actual C2 Ricci tensor.  Past unit vectors
are handled by the actual time-pairing dichotomy and quadratic negation.
No Ricci symmetry, extra regularity, NCC or supplied bridge is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-- Actual C2 Ricci is continuous in its diagonal vector arguments at any
legal fixed metric point. This is extracted from the proved joint theorem. -/
theorem continuous_ricci_diag_at_fixed_point (hx : x ∈ M.U) :
    Continuous (fun v : E => M.ricci x v v) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hs : (M.U ×ˢ (univ : Set (E × E))) ∈ 𝓝 (x, v, v) :=
    (M.isOpen_U.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩
  have hR : ContinuousAt (fun q : E × E × E => M.ricci q.1 q.2.1 q.2.2)
      (x, v, v) := M.continuousOn_ricci.continuousAt hs
  have hc : Continuous (fun w : E => (x, w, w)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_id)
  exact hR.comp_of_eq (f := fun w : E => (x, w, w)) hc.continuousAt rfl

theorem ricci_neg_neg_actual (x v : E) : M.ricci x (-v) (-v) = M.ricci x v v := by
  have h := M.ricci_smul_smul x v (-1)
  norm_num at h
  exact h

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The original HP p539 unit-timelike premise, with NO orientation restriction.
The HP metric and HP Ricci are the actual constructions from C2HPConvention. -/
def C2HPUnitTimelikeRicci : Prop :=
  ∀ (p : X) (v : E), (S.met p).hpG (chartAt E p p) v v = 1 →
    (S.met p).hpRicci (chartAt E p p) v v ≤ 0

/-- Restricting the unit test to the actual future cone is already sufficient;
the all-unit original condition is recovered later by actual quadratic parity. -/
def C2HPFutureUnitTimelikeRicci : Prop :=
  ∀ (p : X) (v : E), S.IsFutureVecC2 p v →
    (S.met p).hpG (chartAt E p p) v v = 1 →
    (S.met p).hpRicci (chartAt E p p) v v ≤ 0

/-- The time vector is timelike in the actual preferred chart, not a provider. -/
theorem c2_timeVec_timelike (p : X) : S.C2TimelikeAt p (S.timeVecC2 p) := by
  have h := S.timeField_timelike (chartAt E p) (chart_mem_atlas E p)
    (chartAt E p p) ((chartAt E p).map_source (mem_chart_source E p))
  exact ⟨h, h⟩

theorem c2_timelike_smul_pos {p : X} {v : E} (hv : S.C2TimelikeAt p v)
    {c : ℝ} (hc : 0 < c) : S.C2TimelikeAt p (c • v) := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < c ^ 2 := sq_pos_of_pos hc
    have hneg := mul_neg_of_pos_of_neg hpos hv.1
    simpa only [map_smul, _root_.smul_apply, smul_eq_mul, pow_two, mul_assoc] using hneg
  · change (S.met p).g (chartAt E p p) (S.timeVecC2 p) (c • v) < 0
    simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

/-- Actual positive rescaling to unit norm; this is the C2 version of the
existing smooth exists_unit_smul algebra and does not change the spacetime. -/
theorem c2_exists_unit_smul {p : X} {v : E} (hv : S.C2TimelikeAt p v) :
    ∃ c : ℝ, 0 < c ∧ S.C2TimelikeAt p (c • v) ∧
      (S.met p).g (chartAt E p p) (c • v) (c • v) = -1 := by
  set g := (S.met p).g (chartAt E p p)
  have hneg : 0 < -(g v v) := by linarith [hv.1]
  have hs : 0 < Real.sqrt (-(g v v)) := Real.sqrt_pos.2 hneg
  refine ⟨(Real.sqrt (-(g v v)))⁻¹, inv_pos.2 hs,
    S.c2_timelike_smul_pos hv (inv_pos.2 hs), ?_⟩
  have hnorm : ((Real.sqrt (-(g v v)))⁻¹) ^ 2 * (-(g v v)) = 1 := by
    rw [inv_pow, Real.sq_sqrt hneg.le, inv_mul_cancel₀ hneg.ne']
  change g ((Real.sqrt (-(g v v)))⁻¹ • v) ((Real.sqrt (-(g v v)))⁻¹ • v) = -1
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  linear_combination (-1 : ℝ) * hnorm

theorem c2_hpFutureUnitTimelikeRicci_iff_timelike :
    S.C2HPFutureUnitTimelikeRicci ↔ S.C2TimelikeRicciConvergence := by
  constructor
  · intro h p v hv
    obtain ⟨c, hc, hcv, hunit⟩ := S.c2_exists_unit_smul hv
    have hHPunit : (S.met p).hpG (chartAt E p p) (c • v) (c • v) = 1 :=
      ((S.met p).hpG_unit_iff (c • v)).mpr hunit
    have hR := ((S.met p).hpRicci_diag_convergence_iff (chartAt E p p) (c • v)).mp
      (h p (c • v) hcv.2 hHPunit)
    rw [(S.met p).ricci_smul_smul] at hR
    by_contra hno
    have hnegative := mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (lt_of_not_ge hno)
    exact not_lt_of_ge hR hnegative
  · intro h p v hfut hunit
    have hnorm := ((S.met p).hpG_unit_iff v).mp hunit
    have hv : S.C2TimelikeAt p v := ⟨by rw [hnorm]; norm_num, hfut⟩
    exact ((S.met p).hpRicci_diag_convergence_iff (chartAt E p p) v).mpr (h p v hv)

/-- Every nonzero future causal vector is approached from the actual timelike
cone using the ACTUAL preferred time vector; null boundary points are included. -/
theorem c2_causal_add_timeVec_timelike {p : X} {v : E} (hv : S.C2ConeAt p v)
    {ε : ℝ} (hε : 0 < ε) : S.C2TimelikeAt p (v + ε • S.timeVecC2 p) := by
  set M := S.met p
  set y := chartAt E p p
  set T := S.timeVecC2 p
  have hT := S.c2_timeVec_timelike p
  have hTv : M.g y T v < 0 := hv.2.2
  have hTT : M.g y T T < 0 := hT.1
  have hsym : M.g y v T = M.g y T v := M.symm (S.met_mem_U p) v T
  have hform : M.g y (v + ε • T) (v + ε • T) =
      M.g y v v + 2 * ε * M.g y T v + ε ^ 2 * M.g y T T := by
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hsym]
    ring
  refine ⟨?_, ?_⟩
  · change M.g y (v + ε • T) (v + ε • T) < 0
    rw [hform]
    have hcross := mul_neg_of_pos_of_neg hε hTv
    have hquad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hTT.le
    linarith [hv.2.1]
  · change M.g y T (v + ε • T) < 0
    simp only [map_add, map_smul, smul_eq_mul]
    have hsmall := mul_neg_of_pos_of_neg hε hTT
    linarith

/-- Timelike convergence includes all null directions by a real limit of
actual timelike vectors and the already-proved actual C2 Ricci continuity. -/
theorem c2_ricciConvergence_iff_timelike :
    S.C2RicciConvergence ↔ S.C2TimelikeRicciConvergence := by
  constructor
  · intro h p v hv
    have hv0 : v ≠ 0 := by
      intro hz
      have hneg := hv.1
      rw [hz, map_zero] at hneg
      exact lt_irrefl _ hneg
    exact h p v ⟨hv0, hv.1.le, hv.2⟩
  · intro h p v hv
    set M := S.met p
    set y := chartAt E p p
    set T := S.timeVecC2 p
    have hvec : Continuous (fun ε : ℝ => v + ε • T) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont : ContinuousAt (fun ε : ℝ => M.ricci y (v + ε • T) (v + ε • T)) 0 :=
      ((M.continuous_ricci_diag_at_fixed_point (S.met_mem_U p)).comp hvec).continuousAt
    have hlim : Tendsto (fun ε : ℝ => M.ricci y (v + ε • T) (v + ε • T))
        (𝓝[>] (0 : ℝ)) (𝓝 (M.ricci y v v)) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h p (v + ε • T) (S.c2_causal_add_timeVec_timelike hv hε)

theorem c2_hpFutureUnitTimelikeRicci_iff :
    S.C2HPFutureUnitTimelikeRicci ↔ S.C2RicciConvergence :=
  (S.c2_hpFutureUnitTimelikeRicci_iff_timelike).trans
    (S.c2_ricciConvergence_iff_timelike).symm

/-- Recover the original UNORIENTED unit condition. A timelike unit vector
has nonzero time pairing by actual Lorentz signature, so it or its negative
is future. Actual Ricci quadratic parity then gives the same inequality. -/
theorem c2_hpUnitTimelikeRicci_of_ricciConvergence (h : S.C2RicciConvergence) :
    S.C2HPUnitTimelikeRicci := by
  intro p v hunit
  set M := S.met p
  set y := chartAt E p p
  set T := S.timeVecC2 p
  have hnorm : M.g y v v = -1 := (M.hpG_unit_iff v).mp hunit
  have hvnorm : M.g y v v ≤ 0 := by rw [hnorm]; norm_num
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hnorm
    norm_num at hnorm
  have hT := S.c2_timeVec_timelike p
  have hTne : M.g y T v ≠ 0 :=
    SG27Cone.T_ne_of_causal (M.lorentz y (S.met_mem_U p)) hT.1 hvnorm hv0
  apply (M.hpRicci_diag_convergence_iff y v).mpr
  by_cases hfut : S.IsFutureVecC2 p v
  · exact h p v ⟨hv0, hvnorm, hfut⟩
  · have hnonneg : 0 ≤ M.g y T v := le_of_not_gt hfut
    have hpos : 0 < M.g y T v := lt_of_le_of_ne hnonneg hTne.symm
    have hnfut : S.IsFutureVecC2 p (-v) := by
      change M.g y T (-v) < 0
      simp only [map_neg]
      exact neg_neg_of_pos hpos
    have hnform : M.g y (-v) (-v) ≤ 0 := by
      simpa only [map_neg, _root_.neg_apply, neg_neg] using hvnorm
    have hR := h p (-v) ⟨neg_ne_zero.mpr hv0, hnform, hnfut⟩
    rwa [M.ricci_neg_neg_actual] at hR

/-- The exact original HP p539 (3.4) unit-timelike premise is equivalent to
the stronger-looking frozen all-causal Ricci predicate on the actual C2 S. -/
theorem c2_hpUnitTimelikeRicci_iff :
    S.C2HPUnitTimelikeRicci ↔ S.C2RicciConvergence := by
  constructor
  · intro h
    apply (S.c2_hpFutureUnitTimelikeRicci_iff).mp
    intro p v _ hunit
    exact h p v hunit
  · exact S.c2_hpUnitTimelikeRicci_of_ricciConvergence

theorem c2_hpUnitTimelikeRicci_implies_frozen
    (h : S.C2HPUnitTimelikeRicci) : S.C2RicciConvergence :=
  (S.c2_hpUnitTimelikeRicci_iff).mp h

end LorentzSpacetimeC2
end SingularityLab.Geometry
