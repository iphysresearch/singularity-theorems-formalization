import SingularityLab.Geometry.C2ChartCorrectionPhase
import SingularityLab.Geometry.C2SurfacePrimitive

/-!
# Actual central future pairing and vanishing head first variation
These lemmas supply two concrete inputs of the finite-cell correction construction.
Future orientation is for the one actual ray velocity, and the first coefficient is computed
from the actual SG39 surface family and actual screen orthogonality.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

namespace SingularityLab.Geometry

open Set Filter Topology
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- The actual central chart-corrected phase is precisely the actual geodesic phase.
Its future pairing follows from the actual chart dictionary for this ONE causal vector. -/
theorem c2_chartCorr_central_future_pair (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {F : ℝ → ℝ → X} {ν : ℝ → ℝ} {L : ℝ → E} {t : ℝ}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hbase : F 0 =ᶠ[𝓝 t] γ) (hγ : CurveDiffAt (E := E) γ t)
    (hsrc : γ t ∈ e.source) (hvn : vel (E := E) γ t ≠ 0)
    (hcausal : S.gA γ (vel γ) (vel γ) t ≤ 0)
    (hfut : S.IsFutureVecC2 (γ t) (vel γ t)) :
    chartCorr e F ν L 0 t = γ t ∧
      c2ChartCorrVelocity e F ν L (0, t) = deriv (fun r => e (γ r)) t ∧
      (S.metric e he).g (e (chartCorr e F ν L 0 t))
        (S.timeField e he (e (chartCorr e F ν L 0 t)))
        (c2ChartCorrVelocity e F ν L (0, t)) < 0 := by
  have hsrcF : F 0 t ∈ e.source := by rw [hbase.self_of_nhds]; exact hsrc
  have hp : chartCorr e F ν L 0 t = γ t :=
    (chartCorr_zero e F ν L t hsrcF).trans hbase.self_of_nhds
  have hread : (fun r => e (F 0 r)) =ᶠ[𝓝 t] (fun r => e (γ r)) := by
    filter_upwards [hbase] with r hr
    rw [hr]
  have hv : c2ChartCorrVelocity e F ν L (0, t) = deriv (fun r => e (γ r)) t := by
    simp only [c2ChartCorrVelocity, zero_pow two_ne_zero, zero_smul, add_zero, famVelRead]
    exact hread.deriv_eq
  refine ⟨hp, hv, ?_⟩
  rw [hp, hv, deriv_chart hγ he hsrc]
  exact (S.isFutureVecC2_iff_chart hcausal hvn he hsrc).mp hfut

/-- The actual surface-start first coefficient vanishes by actual screen orthogonality.
The two radial fields and their boundary values are the genuine SG39 family inputs. -/
theorem c2_surface_head_first_zero (S : LorentzSpacetimeC2 E X)
    {d : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hscr : ∀ t ∈ normalDom S σ ell u₀,
      S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0) :
    ∀ t ∈ Ioo 0 τ, famFirst S (fun s r => headVar S σ ell u₀ w V₁ τ s r) t = 0 := by
  obtain ⟨hH1, -⟩ := surfaceDensityIndex S d σ ell u₀ w hσ V₁ V₂ τ t₁ b
    hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc
  obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hsub : Icc 0 b ⊆ normalDom S σ ell u₀ := hmax.1.2.1.Icc_subset h0D hbD
  intro t ht
  have hc := first_of_coeffs ((hH1 t ht).2)
  have hFH : ∀ s, famDensity S (surfFam S σ ell u₀ w V₁ V₂ τ t₁) s t =
      famDensity S (fun s r => headVar S σ ell u₀ w V₁ τ s r) s t :=
    famDensity_eq_of_local S (F := surfFam S σ ell u₀ w V₁ V₂ τ t₁)
      (G := fun s r => headVar S σ ell u₀ w V₁ τ s r)
      (a := t - 1) (c := τ) ⟨by linarith, ht.2⟩
      (fun s r hr => surfFam_eq_head S σ ell u₀ w V₁ V₂ hr.2.le s)
  have hfirst : famFirst S (fun s r => headVar S σ ell u₀ w V₁ τ s r) t =
      famFirst S (surfFam S σ ell u₀ w V₁ V₂ τ t₁) t := by
    unfold famFirst
    rw [funext hFH]
  rw [hfirst, hc, screen_cov S hmax.1 hV₁ hscr (hsub ⟨ht.1.le, by linarith [ht.2]⟩), mul_zero]

end SingularityLab.Geometry
