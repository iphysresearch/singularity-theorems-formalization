import SingularityLab.Geometry.SG28CtlHalf

/-!
# SG-29 §0 (P0): the SG-28 §7 SH null instance actually fed to the §6 `RadialChainProps`

SG-28's `ControlSHNullCorner` builds the same instance but reads its strict length off the numbers
`0 < 2λ` and the SG-27 upper bound, so the frozen `RadialChainProps` block is never instantiated.
This module fixes that as a separate named target on a **new** module; the SG-28 sources,
specifications and seal are untouched.

The instance is exactly the frozen one: the actual flat half-space `HalfSpace.SH`, the single
chart `chart`, `p = chart.symm 0`, `x = chart.symm 0`, `z = qNH λ`, `y = qTH (2λ)` with
`x = 0`, `z = λ(e₀+e₂)`, `y = 2λe₀`, the same internal `ρ, κ, ro, ri, Φ` returned by the frozen
SG-27 block `LocalComparisonAt`, and the same `λ` family bounded by the same `ε`.

* `SHNullRadialChainConsumption` (§0 named target): on that data the two actual radial pieces
  `x → z` and `z → y` with the actual shift, the endpoint/containment data, `Rel0(x,z)`,
  `Rel0(z,y)` and non-positive-proportional actual join velocities are fed to the frozen §6 block
  `RadialChainProps`, and the strict length comparison, `RelT(x,y)` and the longer actual radial
  `x → y` are the §6 block's own outputs.  The §6 block is listed on the same `Φ, ro, ri`.
* `SHNullChainReadings` (§0 reading check): the numerical values `ρ_x(z) = 0`, `ρ_z(y) = 0`,
  `ρ_x(y) = 2λ` and the null chain length `0`.  These are reading checks only; they are not used
  as the source of the strict comparison.

Neither target claims any statement outside the SG-28 instance: no general corner analysis is
redone, no geodesic, convexity, global maximality or completeness conclusion is added.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG29Spec

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral
  SG26Spec SG27Spec SG28Spec

section HalfP0

open HalfSpace

/-- §0 **P0 main named target**: on the actual flat half-space `SH`, the same frozen comparison
data and the same `λ` family as SG-28's `ControlSHNullCorner`, the two actual radial pieces and
their shift are actually fed to the frozen §6 block `RadialChainProps` at `x = 0`,
`z = λ(e₀+e₂)`, `y = 2λe₀`, and the block's returns (additivity, strict comparison with `ρ_x(y)`,
`RelT(x,y)`, the longer actual radial `x → y` on `[0,1]` with its length) are the conclusion. -/
def SHNullRadialChainConsumption : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧
    RadialChainProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ ∧
    0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      let x : HX := chart.symm 0
      let z : HX := qNH lam
      let y : HX := qTH (2 * lam)
      x ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      z ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      y ∈ chartBallSet chart (chart (chart.symm 0)) ri ∧
      x ≠ z ∧ z ≠ y ∧
      SH.logRel0 chart chart_mem Φ x z ∧ SH.logRel0 chart chart_mem Φ z y ∧
      (∀ c : ℝ, 0 < c →
        vel (E := StrictC2.E4) (shift (SH.radialC chart Φ z y)) 1 ≠
          c • vel (E := StrictC2.E4) (SH.radialC chart Φ x z) 1) ∧
      SH.properTimeC2 (splice (SH.radialC chart Φ x z) (shift (SH.radialC chart Φ z y)) 1) 0 2
        = SH.logRho chart chart_mem Φ x z + SH.logRho chart chart_mem Φ z y ∧
      SH.properTimeC2 (splice (SH.radialC chart Φ x z) (shift (SH.radialC chart Φ z y)) 1) 0 2
        < SH.logRho chart chart_mem Φ x y ∧
      SH.logRelT chart chart_mem Φ x y ∧
      SH.TLPiece (SH.radialC chart Φ x y) 0 1 ∧
      SH.properTimeC2 (SH.radialC chart Φ x y) 0 1 = SH.logRho chart chart_mem Φ x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        SH.radialC chart Φ x y t ∈ chartBallSet chart (chart (chart.symm 0)) ro

/-- §0 **P0 reading check**: the numbers of the same instance, recorded separately from the §6
consumption above.  `ρ_x(z) = 0`, `ρ_z(y) = 0`, `ρ_x(y) = 2λ`, and the null chain length `0`.
These are checks on the frozen flat facts, not the source of the strict comparison. -/
def SHNullChainReadings : Prop :=
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ ro ri : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4) (ε : ℝ),
    LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧
    0 < ε ∧
    ∀ lam : ℝ, 0 < lam → lam < ε →
      SH.logRho chart chart_mem Φ (chart.symm 0) (qNH lam) = 0 ∧
      SH.logRho chart chart_mem Φ (qNH lam) (qTH (2 * lam)) = 0 ∧
      SH.logRho chart chart_mem Φ (chart.symm 0) (qTH (2 * lam)) = 2 * lam ∧
      SH.properTimeC2 (nullChain Φ lam) 0 2 = 0

end HalfP0

end SG29Spec

end SingularityLab.Geometry
