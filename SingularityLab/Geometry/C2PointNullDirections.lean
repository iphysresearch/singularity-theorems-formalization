import SingularityLab.Geometry.C2ChartNullDirections
import SingularityLab.Geometry.C2NormalRayCoverage

/-!
Actual compact unit future null directions at one fixed physical vertex.
Compactness is derived from the existing actual chartwise null-direction theorem.
Every actual horismos generator is normalized by a proved positive affine change,
retaining actual maximal-domain membership and its physical endpoint.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

def c2PointUnitNull (p : X) : Set E :=
  {v | ‖v‖ = 1 ∧ (S.met p).g (chartAt E p p) v v = 0 ∧
    (S.met p).g (chartAt E p p) (S.timeVecC2 p) v ≤ 0}

theorem isCompact_c2PointUnitNull (p : X) : IsCompact (S.c2PointUnitNull p) := by
  let e := chartAt E p
  let he : e ∈ atlas E X := chart_mem_atlas E p
  let φ : (Fin 0 → ℝ) → E := fun _ => e p
  let K : Set (Fin 0 → ℝ) := {0}
  have htarget : MapsTo φ K e.target := fun _ _ => e.map_source (mem_chart_source E p)
  have hc := S.isCompact_c2ChartUnitNullBundle e he (K := K)
    isCompact_singleton continuousOn_const htarget
  have heq : S.c2PointUnitNull p = Prod.snd '' S.c2ChartUnitNullBundle e he φ K := by
    ext v
    constructor
    · intro hv
      exact ⟨(0, v), ⟨rfl, hv⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn.2
  rw [heq]
  exact hc.image continuous_snd

variable {S}

theorem c2PointUnitNull_cone {p : X} {v : E} (hv : v ∈ S.c2PointUnitNull p) :
    S.C2ConeAt p v := by
  have hn : (0, v) ∈ S.c2ChartUnitNullBundle (chartAt E p)
      (chart_mem_atlas E p) (fun _ : Fin 0 → ℝ => chartAt E p p) {0} := ⟨rfl, hv⟩
  have hf := S.c2ChartUnitNullBundle_future (chartAt E p) (chart_mem_atlas E p)
    (fun _ _ => (chartAt E p).map_source (mem_chart_source E p)) hn
  exact ⟨ne_zero_of_norm_ne_zero (by rw [hv.1]; exact one_ne_zero), hv.2.1.le, hf⟩

theorem c2PointUnitNull_normalize {p : X} {v : E} (hv : S.C2ConeAt p v)
    (hnull : (S.met p).g (chartAt E p p) v v = 0) :
    ‖v‖⁻¹ • v ∈ S.c2PointUnitNull p := by
  have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv.1)
  refine ⟨?_, ?_, ?_⟩
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.1)]
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul, hnull, mul_zero]
  · change (S.met p).g (chartAt E p p) (S.timeVecC2 p) (‖v‖⁻¹ • v) ≤ 0
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le hv.2.2.le

/-- All actual horismos points outside the vertex, not merely a chosen ray,
are covered by a normalized direction in the same physical preferred chart. -/
theorem exists_c2_pointUnitNull_maxGeo_to_efut {p y : X}
    (hy : y ∈ S.C2EFut {p}) (hyp : y ≠ p) :
    ∃ k ∈ S.c2PointUnitNull p, ∃ t : ℝ, 0 < t ∧
      t ∈ S.maxDom p k 0 ∧ S.maxGeo p k 0 t = y := by
  obtain ⟨q, hq, v, T, hvne, hvf, hvnull, hT, hTD, hygeo⟩ :=
    exists_c2_future_null_maxGeo_to_efut hy (by simpa only [mem_singleton_iff] using hyp)
  have hqp : q = p := hq
  subst q
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hn := c2PointUnitNull_normalize (S := S) ⟨hvne, hvnull.le, hvf⟩ hvnull
  have hscale := c2_maxGeo_comp_mul (S := S) (p := p) (v := v)
    (a := ‖v‖⁻¹) (t := ‖v‖ * T) (inv_ne_zero hnorm.ne')
    (by rwa [← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul])
  have heval := hscale.2
  rw [← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul] at heval
  exact ⟨‖v‖⁻¹ • v, hn, ‖v‖ * T, mul_pos hnorm hT, hscale.1,
    heval.trans hygeo.symm⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
