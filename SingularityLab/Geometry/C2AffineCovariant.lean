import SingularityLab.Geometry.C2AffineMaximalDomain
import SingularityLab.Geometry.C2Along

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Entire functions agree in the same fixed chart, before differentiating. -/
theorem rep_comp_affine (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E)
    (α β : ℝ) :
    rep e (fun r => γ (α*r+β)) (fun r => V (α*r+β)) =
      fun r => rep e γ V (α*r+β) := rfl

theorem AlongDiffAt.comp_affine {γ : ℝ → X} {V : ℝ → E} {α β s : ℝ}
    (hV : AlongDiffAt γ V (α*s+β)) :
    AlongDiffAt (fun r => γ (α*r+β)) (fun r => V (α*r+β)) s := by
  unfold AlongDiffAt at hV ⊢
  rw [rep_comp_affine]
  exact hV.comp s ((differentiableAt_id.const_mul α).add_const β)

namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- α may be zero or negative locally; no new geodesic/future property asserted. -/
theorem covDA_comp_affine (γ : ℝ → X) (V : ℝ → E) (α β s : ℝ)
    (hγ : CurveDiffAt (E := E) γ (α*s+β)) (hV : AlongDiffAt γ V (α*s+β)) :
    S.covDA (fun r => γ (α*r+β)) (fun r => V (α*r+β)) s =
      α • S.covDA γ V (α*s+β) := by
  let e := chartAt E (γ (α*s+β))
  have hφ : HasDerivAt (fun r : ℝ => α*r+β) α s := by
    simpa using ((hasDerivAt_id s).const_mul α).add_const β
  have hVd : DifferentiableAt ℝ (rep e γ V) (α*s+β) := hV
  have hγd : DifferentiableAt ℝ (fun r => e (γ r)) (α*s+β) := hγ.2
  have h1 : deriv (rep e (fun r => γ (α*r+β)) (fun r => V (α*r+β))) s =
      α • deriv (rep e γ V) (α*s+β) := by
    rw [rep_comp_affine]
    exact (hVd.hasDerivAt.scomp s hφ).deriv
  have hRead : (fun r => e (γ (α*r+β))) =
      (fun r => e (γ r)) ∘ (fun r => α*r+β) := rfl
  have h2 : deriv (fun r => e (γ (α*r+β))) s =
      α • deriv (fun r => e (γ r)) (α*s+β) := by
    rw [hRead]
    exact (hγd.hasDerivAt.scomp s hφ).deriv
  show (S.met (γ (α*s+β))).covD (fun r => e (γ (α*r+β)))
      (rep e (fun r => γ (α*r+β)) (fun r => V (α*r+β))) s =
    α • (S.met (γ (α*s+β))).covD (fun r => e (γ r)) (rep e γ V) (α*s+β)
  simp only [LorentzMetricC2.covD]
  rw [h1, h2, map_smul, smul_apply, smul_add]
  rfl

/-- The original actual D is retained through its literal affine preimage. -/
theorem covDA_comp_affine_on {γ : ℝ → X} {D : Set ℝ} {V : ℝ → E}
    (hG : S.IsSpacetimeGeodesic γ D) (hV : ∀ t ∈ D, AlongDiffAt γ V t)
    (α β : ℝ) {s : ℝ} (hs : s ∈ (fun r => α*r+β) ⁻¹' D) :
    S.covDA (fun r => γ (α*r+β)) (fun r => V (α*r+β)) s =
      α • S.covDA γ V (α*s+β) :=
  S.covDA_comp_affine γ V α β s (hG.curveDiffAt S hs) (hV (α*s+β) hs)

end LorentzSpacetimeC2
end SingularityLab.Geometry
