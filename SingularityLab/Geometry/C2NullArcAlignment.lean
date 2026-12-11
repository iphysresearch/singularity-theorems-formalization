import SingularityLab.Geometry.C2BoundaryLocalNull
import SingularityLab.Geometry.SG29Reparam

/-!
# Positive affine alignment of actual C² common-trace geodesic arcs

The common original trace and increasing continuous parameters determine the
positive tangent ratio internally. No derivative of either trace parameter
is used. Actual C² ODE uniqueness then identifies the two affinely aligned
geodesics on their whole common affine domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- Pull back one actual geodesic arc to the closed trace interval using IVT,
then use the shared original base for actual radial tangent rigidity. -/
private theorem common_trace_radial_deriv
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c γ : ℝ → X} {θ : ℝ → ℝ} {a b t : ℝ}
    (hγ : S.CCPiece γ 0 1) (hcont : ContinuousOn θ (Icc a b))
    (hmono : StrictMonoOn θ (Icc a b))
    (hgraph : ∀ s ∈ Icc a b, θ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ (θ s))
    (hcR : ∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) (ht : t ∈ Ioo a b) :
    ∃ k : ℝ, 0 < k ∧ deriv (fun s => e (γ s)) (θ t) = k •
      fderiv ℝ (S.expRead e (e (c a))) (logVec e Φ (c a) (c t))
        (logVec e Φ (c a) (c t)) := by
  have hab := ht.1.trans ht.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have htI := Ioo_subset_Icc_self ht
  have hθab : θ a < θ b := hmono ha hb hab
  have hθt : θ t ∈ Ioo (θ a) (θ b) := ⟨hmono ha htI ht.1, hmono htI hb ht.2⟩
  have hpiece : S.CCPiece γ (θ a) (θ b) :=
    ⟨hθab, fun s hs => hγ.2 s ⟨(hgraph a ha).1.1.trans hs.1,
      hs.2.trans (hgraph b hb).1.2⟩⟩
  have hR : ∀ s ∈ Icc (θ a) (θ b), γ s ∈ chartBallSet e (e p) ro := by
    intro s hs
    obtain ⟨r, hr, hθr⟩ := intermediate_value_Icc hab.le hcont hs
    rw [← hθr, ← (hgraph r hr).2]
    exact hcR r hr
  have hstart := (hgraph a ha).2
  have hend := (hgraph b hb).2
  have hpoint := (hgraph t htI).2
  have ha' : γ (θ a) ∈ chartBallSet e (e p) ri := hstart ▸ haU
  have hb' : γ (θ b) ∈ chartBallSet e (e p) ri := hend ▸ hbU
  have hnot' : ¬ S.C2Chron (γ (θ a)) (γ (θ b)) := by rwa [← hstart, ← hend]
  obtain ⟨hnull, k, hk, hlogder, hparallel⟩ :=
    c2_piece_null_radial_rigidity hcmp hpiece hR ha' hb' hnot' hθt
  exact ⟨k, hk, by simpa only [← hstart, ← hpoint] using hparallel⟩

/-- Two actual nonzero future geodesic arcs following one original trace have
an internally derived positive affine alignment. Equality holds on their
whole common affine domain, even outside the initial small comparison ball. -/
theorem c2_common_trace_affine_alignment
    (hcmp : LocalComparisonAt S e he p ρ κ ro ri Φ)
    {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ} {a b t κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hgeo₁ : S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)))
    (hgeo₂ : S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)))
    (hcc₁ : S.CCPiece γ₁ 0 1) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hmono₁ : StrictMonoOn θ₁ (Icc a b))
    (hcont₂ : ContinuousOn θ₂ (Icc a b)) (hmono₂ : StrictMonoOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hcR : ∀ s ∈ Icc a b, c s ∈ chartBallSet e (e p) ro)
    (haU : c a ∈ chartBallSet e (e p) ri) (hbU : c b ∈ chartBallSet e (e p) ri)
    (hnot : ¬ S.C2Chron (c a) (c b)) (ht : t ∈ Ioo a b)
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s)) :
    ∃ l m : ℝ, 0 < l ∧ θ₂ t = l * θ₁ t + m ∧
      vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  obtain ⟨k₁, hk₁, hd₁⟩ := common_trace_radial_deriv hcmp hcc₁ hcont₁ hmono₁
    hgraph₁ hcR haU hbU hnot ht
  obtain ⟨k₂, hk₂, hd₂⟩ := common_trace_radial_deriv hcmp hcc₂ hcont₂ hmono₂
    hgraph₂ hcR haU hbU hnot ht
  let l : ℝ := k₁ / k₂
  let m : ℝ := θ₂ t - l * θ₁ t
  have hl : 0 < l := div_pos hk₁ hk₂
  have hm : l * θ₁ t + m = θ₂ t := by dsimp only [m]; ring
  have hratio : l * k₂ = k₁ := div_mul_cancel₀ k₁ hk₂.ne'
  have htI := Ioo_subset_Icc_self ht
  have hpt : γ₁ (θ₁ t) = γ₂ (θ₂ t) :=
    ((hgraph₁ t htI).2).symm.trans (hgraph₂ t htI).2
  have h₁ : θ₁ t ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hr := (hgraph₁ t htI).1
    constructor <;> linarith [hr.1, hr.2]
  have h₂ : θ₂ t ∈ Ioo (-κ₂) (1 + κ₂) := by
    have hr := (hgraph₂ t htI).1
    constructor <;> linarith [hr.1, hr.2]
  have hgeoδ := hgeo₂.comp_affine' hl.ne' m
  have hδ : θ₁ t ∈ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂) := by
    change l * θ₁ t + m ∈ Ioo (-κ₂) (1 + κ₂)
    rwa [hm]
  have hx : γ₁ (θ₁ t) = (fun r => γ₂ (l * r + m)) (θ₁ t) := by
    dsimp only; rw [hm]; exact hpt
  have h1e : γ₁ (θ₁ t) ∈ e.source := by rw [← (hgraph₁ t htI).2]; exact (hcR t htI).1
  have h2e : γ₂ (θ₂ t) ∈ e.source := hpt ▸ h1e
  have hdiff : DifferentiableAt ℝ (fun s => e (γ₂ s)) (θ₂ t) :=
    (hgeo₂.hasDerivAt_chart S h₂ he h2e).differentiableAt
  have hderδ : deriv (fun r => e (γ₂ (l * r + m))) (θ₁ t) =
      l • deriv (fun s => e (γ₂ s)) (θ₂ t) := by
    have hd0 : HasDerivAt (fun s => e (γ₂ s))
        (deriv (fun s => e (γ₂ s)) (θ₂ t)) (l * θ₁ t + m) := by
      rw [hm]; exact hdiff.hasDerivAt
    have hd := hd0.scomp (θ₁ t)
      (((hasDerivAt_id (θ₁ t)).const_mul l).add_const m)
    simpa only [Function.comp_def, id_eq, mul_one] using hd.deriv
  have hv : vel (E := E) γ₁ (θ₁ t) = vel (E := E) (fun r => γ₂ (l * r + m)) (θ₁ t) := by
    apply (vel_eq_iff_deriv (hgeo₁.curveDiffAt S h₁) (hgeoδ.curveDiffAt S hδ) hx he h1e).1
    rw [hderδ, hd₁, hd₂, smul_smul, hratio]
  have hv' : vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) := by
    simpa only [vel_comp_affine_local, hm] using hv
  exact ⟨l, m, hl, hm.symm, hv', (hgeo₁.eqOn S hgeoδ h₁ hδ hx hv).1⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
