import SingularityLab.Geometry.RadialWarpTubeSlice
import SingularityLab.Geometry.C2HP1970Statement

/-! An actual coordinate-to-spacetime reader for hypersurface graphs.
The derivative, injectivity and radial orthogonality refer to the actual
coordinate function of the same carrier map, not to independent tangent data.
Constructing the sphere graphs and their exact embedded images is separate. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem hypersurface_surfRead_eq
    (σ : (Fin 3 → ℝ) → OpenMetric.Carrier (metric a ha hp Q L hQ hL)) (u₀ : Fin 3 → ℝ) :
    SG32Spec.surfRead (E := E4) σ u₀ = fun u => (σ u : E4) := by
  funext u
  exact OpenMetric.chartAt_apply _ _ _

theorem hypersurface_surfTan_eq
    (σ : (Fin 3 → ℝ) → OpenMetric.Carrier (metric a ha hp Q L hQ hL)) (u₀ w : Fin 3 → ℝ) :
    SG32Spec.surfTan σ u₀ w = fderiv ℝ (fun u => (σ u : E4)) u₀ w := by
  unfold SG32Spec.surfTan
  rw [hypersurface_surfRead_eq]

theorem hypersurface_gBase_eq
    (σ : (Fin 3 → ℝ) → OpenMetric.Carrier (metric a ha hp Q L hQ hL)) (u₀ : Fin 3 → ℝ) :
    SG32Spec.gBase (spacetime ha hp hQ hL).toC2 σ u₀ = (metric a ha hp Q L hQ hL).g (σ u₀ : E4) := rfl

/-- All three inputs concern the actual read of σ and its actual derivative.
No separate tangent-map or spacelike conclusion is an input. -/
theorem c2_spacelikeHypersurfaceAt_of_coordinates
    (σ : (Fin 3 → ℝ) → OpenMetric.Carrier (metric a ha hp Q L hQ hL)) (u₀ : Fin 3 → ℝ)
    (hc : ContDiffAt ℝ 2 (fun u => (σ u : E4)) u₀)
    (hinj : Function.Injective (fderiv ℝ (fun u => (σ u : E4)) u₀))
    (hperp : ∀ w, radialU (σ u₀ : E4) (fderiv ℝ (fun u => (σ u : E4)) u₀ w) = 0) :
    (spacetime ha hp hQ hL).toC2.C2SpacelikeHypersurfaceAt σ u₀ := by
  refine ⟨?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun u => by
      rw [OpenMetric.chartAt_eq, OpenMetric.chart_source]
      exact mem_univ (σ u)
  · rw [hypersurface_surfRead_eq]
    exact hc
  · intro w hw
    rw [hypersurface_gBase_eq, hypersurface_surfTan_eq]
    apply metricField_pos_of_radialU_zero a hp Q L (σ u₀).property ?_ (hperp w)
    intro hz
    exact hw (hinj (by simpa only [map_zero] using hz))

end SingularityLab.Geometry.RadialWarp.Tube
