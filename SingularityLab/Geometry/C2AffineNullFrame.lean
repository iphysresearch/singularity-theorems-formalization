import SingularityLab.Geometry.C2AffineCovariant
import SingularityLab.Geometry.SG31Generic
import SingularityLab.Geometry.C2TimeReverse

/-! Pull back actual parallel fields and null frames, and compute actual Riemann/Ricci
scaling. Negative scales carry no assertion of the original future orientation. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetimeC2
open Set ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- Only forward pullback is asserted here, on the literal original preimage D. -/
theorem IsParallelAlong.comp_affine' {γ : ℝ → X} {D : Set ℝ} {V : ℝ → E}
    (hV : S.IsParallelAlong γ V D) (hG : S.IsSpacetimeGeodesic γ D) (α β : ℝ) :
    S.IsParallelAlong (fun s => γ (α*s+β)) (fun s => V (α*s+β))
      ((fun s => α*s+β) ⁻¹' D) := by
  intro s hs
  have hP := hV (α*s+β) hs
  refine ⟨hP.1.comp_affine, ?_⟩
  rw [S.covDA_comp_affine γ V α β s (hG.curveDiffAt S hs) hP.1,
    hP.2, smul_zero]

/-- α<0 is permitted algebraically; this does not preserve original future cones. -/
theorem IsNullFrameAlong.comp_affine' {γ : ℝ → X} {D : Set ℝ} {d : ℕ}
    {l : ℝ → E} {e : Fin d → ℝ → E} (hF : S.IsNullFrameAlong γ l e D)
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    S.IsNullFrameAlong (fun s => γ (α*s+β)) (fun s => α⁻¹ • l (α*s+β))
      (fun i s => e i (α*s+β)) ((fun s => α*s+β) ⁻¹' D) := by
  have hPl := hF.parallel_l.comp_affine' hF.geod α β
  refine ⟨hF.geod.comp_affine' hα β, ?_,
    fun i => (hF.parallel i).comp_affine' hF.geod α β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hP := hPl s hs
    refine ⟨AlongDiffAt.smul α⁻¹ hP.1, ?_⟩
    change S.covDA (fun r => γ (α*r+β))
      (α⁻¹ • (fun r => l (α*r+β))) s = 0
    rw [S.covDA_smul α⁻¹ hP.1, hP.2, smul_zero]
  · intro s hs
    have h := hF.null (α*s+β) hs
    simp only [gA] at h ⊢
    simp only [vel_comp_affine_local, map_smul, smul_apply, smul_eq_mul, h, mul_zero]
  · intro s hs
    have h := hF.null_l (α*s+β) hs
    simp only [gA] at h ⊢
    simp only [map_smul, smul_apply, smul_eq_mul, h, mul_zero]
  · intro s hs
    have h := hF.cross (α*s+β) hs
    simp only [gA] at h ⊢
    simp only [vel_comp_affine_local, map_smul, smul_apply, smul_eq_mul]
    rw [h]
    field_simp [hα]
  · intro s hs i
    have h := hF.perp_k (α*s+β) hs i
    simp only [gA] at h ⊢
    simp only [vel_comp_affine_local, map_smul, smul_apply, smul_eq_mul, h, mul_zero]
  · intro s hs i
    have h := hF.perp_l (α*s+β) hs i
    simp only [gA] at h ⊢
    simp only [map_smul, smul_apply, smul_eq_mul, h, mul_zero]
  · intro s hs i j
    exact hF.orthonormal (α*s+β) hs i j

/-- Actual Riemann, not a supplied K field; no regularity needed for this identity. -/
theorem tidalA_comp_affine {d : ℕ} (γ : ℝ → X) (e : Fin d → ℝ → E) (α β s : ℝ) :
    S.tidalA (fun r => γ (α*r+β)) (fun i r => e i (α*r+β)) s =
      α^2 • S.tidalA γ e (α*s+β) := by
  ext i j
  simp only [tidalA, gA, riemA, vel_comp_affine_local,
    riem_smul_smul, Matrix.smul_apply, map_smul, smul_eq_mul, pow_two]

/-- The same actual C² metric's quadratic Ricci form gives the short affine bridge. -/
theorem ricA_comp_affine (γ : ℝ → X) (α β s : ℝ) :
    S.ricA (fun r => γ (α*r+β)) s = α^2 * S.ricA γ (α*s+β) := by
  simp only [ricA, vel_comp_affine_local, LorentzMetricC2.ricci_smul_smul]

/-- The same actual metric and connection give a full frame after reversing time orientation.
The structure is rebuilt field by field, rather than cast across spacetime parameters. -/
theorem IsNullFrameAlong.revC2 {γ : ℝ → X} {D : Set ℝ} {d : ℕ}
    {l : ℝ → E} {e : Fin d → ℝ → E} (hF : S.IsNullFrameAlong γ l e D) :
    (SG40Spec.revC2 S).IsNullFrameAlong γ l e D :=
  ⟨hF.geod, hF.parallel_l, hF.parallel, hF.null, hF.null_l, hF.cross,
    hF.perp_k, hF.perp_l, hF.orthonormal⟩

end SingularityLab.Geometry.LorentzSpacetimeC2
