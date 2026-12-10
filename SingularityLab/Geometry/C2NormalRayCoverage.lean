import SingularityLab.Geometry.C2FiniteHorismosGenerator
import SingularityLab.Geometry.C2InitialNormality
import SingularityLab.Geometry.C2FixedScaleFocalInput

/-!
Actual positive-affine maxGeo rescaling and normal-ray coverage
of every EFut point outside the SAME embedded carrier. All normals and affine scale factors
are constructed from the actual initial vector and the proved global mass. No normality,
coverage, affine bridge, completeness or global-flow provider is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec SG32Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Nonzero affine rescaling of the ACTUAL maximal geodesics, including actual maximal-domain
membership. This is derived from actual reparametrization and maxGeo uniqueness. -/
theorem c2_maxGeo_comp_mul {p : X} {v : E} {a t : ℝ} (ha : a ≠ 0)
    (ht : a * t ∈ S.maxDom p v 0) :
    t ∈ S.maxDom p (a • v) 0 ∧
      S.maxGeo p (a • v) 0 t = S.maxGeo p v 0 (a * t) := by
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p v 0
  obtain ⟨_, _, _, _, huniq⟩ := S.maxGeo_spec p (a • v) 0
  have hσ := hm.1.comp_mul ha
  have hσ0 : (0 : ℝ) ∈ (fun s => a * s) ⁻¹' S.maxDom p v 0 := by
    simpa only [mem_preimage, mul_zero] using h0
  have hpσ : (fun s => S.maxGeo p v 0 (a * s)) 0 = p := by
    change S.maxGeo p v 0 (a * 0) = p
    rw [mul_zero]
    exact hp
  have hvσ : vel (E := E) (fun s => S.maxGeo p v 0 (a * s)) 0 = a • v := by
    rw [vel_mul_reparam, mul_zero, hv]
  obtain ⟨hsub, heq⟩ := huniq _ _ hσ hσ0 hpσ hvσ
  exact ⟨hsub ht, (heq ht).symm⟩

/-- Every actual horismos point outside the carrier belongs to an actual fixed-scale normal
ray from the SAME carrier. The tested generator's normality is proved by chronological exit;
the normal direction q and positive affine scale are then constructed from that vector.
No dimension-four hypothesis is needed for this all-normal bundle membership statement. -/
theorem C2EmbeddedFutureTrappedSurface.exists_fixedScaleNormalGeo_to_efut
    (D : C2EmbeddedFutureTrappedSurface S) {y : X}
    (hy : y ∈ S.C2EFut D.carrier) (hyA : y ∉ D.carrier) :
    ∃ (q : S.c2NormalDirectionSet D.carrier) (b : ℝ),
      0 < b ∧ b ∈ D.fixedScaleNormalDom q ∧ D.fixedScaleNormalGeo q b = y := by
  classical
  obtain ⟨p, hpA, v, T, hvne, hvfuture, hvnull, hT, hTD, hygeo⟩ :=
    exists_c2_future_null_maxGeo_to_efut hy hyA
  obtain ⟨P, hP, ⟨C⟩⟩ := D.local_trapped p hpA
  have hfuture : S.IsFutureVecC2 (P.σ P.u₀) v := by rw [hP]; exact hvfuture
  have hnull : gBase S P.σ P.u₀ v v = 0 := by
    change (S.met (P.σ P.u₀)).g (chartAt E (P.σ P.u₀) (P.σ P.u₀)) v v = 0
    rw [hP]
    exact hvnull
  have hTD' : T ∈ S.maxDom (P.σ P.u₀) v 0 := by rw [hP]; exact hTD
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec (P.σ P.u₀) v 0
  have hseg : Icc 0 T ⊆ S.maxDom (P.σ P.u₀) v 0 := hm.1.2.1.Icc_subset h0 hTD'
  have hE : S.maxGeo (P.σ P.u₀) v 0 T ∈ S.C2EFut D.carrier := by
    rw [hP, ← hygeo]
    exact hy
  have hnormal := c2_initial_normal_of_endpoint_mem_efut C P.plus_normal
    hnull hfuture hT hseg hE
  let n : E := ‖v‖⁻¹ • v
  have hnormpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hvne)
  have hunit : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_of_pos hnormpos,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
  have hnnull : gBase S P.σ P.u₀ n n = 0 := by
    simp only [n, map_smul, _root_.smul_apply, smul_eq_mul, hnull, mul_zero]
  have hnnormal : ∀ w : Fin 2 → ℝ,
      gBase S P.σ P.u₀ n (surfTan P.σ P.u₀ w) = 0 := by
    intro w
    simp only [n, map_smul, _root_.smul_apply, smul_eq_mul, hnormal w, mul_zero]
  have hnfuture : S.IsFutureVecC2 (P.σ P.u₀) n := by
    change (S.met (P.σ P.u₀)).g (chartAt E (P.σ P.u₀) (P.σ P.u₀))
      (S.timeVecC2 (P.σ P.u₀)) (‖v‖⁻¹ • v) < 0
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hnormpos hfuture
  have hqmem := (P.toC2SelectedFutureNullPair.normalDirection_mk_mem_iff C hunit).mpr
    (show n ∈ P.toC2SelectedFutureNullPair.unitFutureNormalFiber from
      ⟨hunit, hnnull, hnnormal, hnfuture⟩)
  let q : S.c2NormalDirectionSet D.carrier :=
    ⟨⟨P.σ P.u₀, (⟨n, hunit⟩ : C2DirectionSphere E)⟩, hqmem⟩
  have hbase : P.σ P.u₀ ∈ D.carrier := by rw [hP]; exact hpA
  let x : D.carrier := ⟨P.σ P.u₀, hbase⟩
  let m : ℝ := D.globalDirectionScale.mass (chartAt E (P.σ P.u₀)) x v
  have hmpos : 0 < m := D.globalDirectionScale.mass_pos
    (chart_mem_atlas E _) (mem_chart_source E _) hvne
  have hvalue : ((D.fixedScaleNormalMap q).2 : E) = m⁻¹ • v := by
    change D.globalDirectionScale.normalize (chartAt E (P.σ P.u₀)) x n = m⁻¹ • v
    rw [D.globalDirectionScale.normalize_pos_smul _ _ _ hnormpos]
    rfl
  let b : ℝ := m * T
  have hb : 0 < b := mul_pos hmpos hT
  have hmb : m⁻¹ * b = T := by
    dsimp only [b]
    rw [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul]
  have hscale := c2_maxGeo_comp_mul (S := S) (p := P.σ P.u₀) (v := v)
    (a := m⁻¹) (t := b) (inv_ne_zero hmpos.ne')
    (by rw [hmb]; exact hTD')
  refine ⟨q, b, hb, ?_, ?_⟩
  · change b ∈ S.maxDom (P.σ P.u₀) ((D.fixedScaleNormalMap q).2 : E) 0
    rw [hvalue]
    exact hscale.1
  · change S.maxGeo (P.σ P.u₀) ((D.fixedScaleNormalMap q).2 : E) 0 b = y
    rw [hvalue]
    calc
      S.maxGeo (P.σ P.u₀) (m⁻¹ • v) 0 b = S.maxGeo (P.σ P.u₀) v 0 T := by
        simpa only [hmb] using hscale.2
      _ = y := by rw [hP]; exact hygeo.symm

end LorentzSpacetimeC2
end SingularityLab.Geometry
