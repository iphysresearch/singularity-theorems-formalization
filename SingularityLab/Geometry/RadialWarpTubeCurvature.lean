import SingularityLab.Geometry.RadialWarpTubeMetric
import SingularityLab.Geometry.RadialWarpQuadraticRicciAll

/-! Actual curvature of the constructed metric on the whole punctured domain.
The true cutoff-one neighborhood supplies its quadratic germ; no receiving
metric or curvature identity remains an external hypothesis. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.Tube
open Set Filter Topology
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hp : ∀ t, 0 < a t)
variable {Q L : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
  (hQ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j))
  (hL : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j))

theorem metric_axis_firstJet (t φ : ℝ) :
    (metric a ha hp Q L hQ hL).g (nullCirclePoint t φ) =
        (RadialWarp.metric a ha hp).g (nullCirclePoint t φ) ∧
      fderiv ℝ (metric a ha hp Q L hQ hL).g (nullCirclePoint t φ) =
        fderiv ℝ (RadialWarp.metric a ha hp).g (nullCirclePoint t φ) :=
  quadraticMetric_firstJet ha hp hQ hL _ t φ (metric_axis_germ ha hp hQ hL t φ)

theorem metric_tidal (t φ : ℝ) :
    quadraticPointTidal (metric a ha hp Q L hQ hL) a t φ =
      nullPointTidalScalar a t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * a t ^ 2)⁻¹ • (Q t + (Q t).transpose) :=
  quadraticPointTidal_eq ha hp hQ hL _ t φ (nullCirclePoint_mem_domain t φ)
    (metric_axis_germ ha hp hQ hL t φ)

theorem metric_ricci_null (t φ : ℝ) :
    (metric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ)
      (nullPointK a t φ) (nullPointK a t φ) =
      2 * nullPointTidalScalar a t + (Q t).trace / a t ^ 2 :=
  quadraticMetric_ricci_null ha hp hQ hL _ t φ (nullCirclePoint_mem_domain t φ)
    (metric_axis_germ ha hp hQ hL t φ)

theorem metric_ricci_all (t φ : ℝ) (v : E4) :
    (metric a ha hp Q L hQ hL).ricci (nullCirclePoint t φ) v v -
      (RadialWarp.metric a ha hp).ricci (nullCirclePoint t φ) v v =
      (Q t).trace * (doubleNullPlus a (nullCirclePoint t φ) v) ^ 2 +
        (L t).trace * (doubleNullMinus a (nullCirclePoint t φ) v) ^ 2 :=
  quadraticMetric_ricci_all ha hp hQ hL _ t φ (nullCirclePoint_mem_domain t φ)
    (metric_axis_germ ha hp hQ hL t φ) v

end SingularityLab.Geometry.RadialWarp.Tube
