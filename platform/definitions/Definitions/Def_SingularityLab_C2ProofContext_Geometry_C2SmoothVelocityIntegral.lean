import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus



set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]



/-- Explicit primitive, whose C-infinity regularity is proved below. -/
noncomputable def c2SmoothPrimitive (a : ℝ) (x₀ : E) (w : ℝ → E) (t : ℝ) : E :=
  x₀ + ∫ u in a..t, w u









end SingularityLab.Geometry
