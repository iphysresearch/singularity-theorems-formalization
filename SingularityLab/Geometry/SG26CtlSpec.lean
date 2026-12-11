import SingularityLab.Geometry.SG26Spec
import SingularityLab.Geometry.SG23CtlSpec

/-!
# SG-26 C1 (control part): necessary positive and negative controls as transparent Props

Written and type-checked **before** any SG-26 main proof.  The objects are the frozen ones: the
actual flat half-space `HalfSpace.SH` (single chart, target `{x₁ < 1}`), the actual strict-`C²`
two-chart space-time `TwoChart.S` (`eMinus`, `ePlus`, time axis `gamma`, metric not `C³` at
`H.symm 0`), and the actual plane wave `SG23Spec.Spw` (`q ≡ 2`, through `toC2`) with its null
axis `PlaneWave.gamN`.  The only new input is the explicit rescaled field `jPWpi`.

* `ControlHalfExp` (§7.1 positive): coordinate lines staying in `{x₁ < 1}` on an open time
  interval `⊇ [0,1]` are the actual `expCurve` readings, `expRead x v = x + v`; the general root at
  `x₀ = 0` with `expRead = x + v`, `D_v expRead = id`, Minkowski Gauss read-back, and the local log
  identified by its uniqueness as `Φ x y = y − x`.
* `NegativeHalfExpDomain` (§7.1 negative): for `(x, v) = (0, e₁)` every legal time has reading
  `t e₁` with `t < 1`, so `1 ∉ domC`; the total `expRead` value is not the flat-line value `e₁`.
* `ControlTwoChartExp` (§7.2): metric not `C³` at the base point; general chart coordination;
  both charts call the general root at `H.symm 0`; for small `c` the same actual endpoint
  `gamma c` has `eMinus` reading `c e₀` and `ePlus` reading `c e₀ + c² e₁`, both logs read back
  `c e₀`, the general Gauss identity is instantiated in both charts, and for `c ≠ 0` the two chart
  readings differ.
* `ControlPWExpKernel` (§7.3): at the nonzero datum `(0, π e₀)` of the self chart the maximal
  domain is `ℝ`, the radial curve is `γN(πt)`, there is an actual open data neighbourhood with
  `[0,1]`-legal times on which the endpoint map is `C¹`, actual Fréchet derivatives exist, the
  actual variation field of `s ↦ π e₀ + s e₂` is the actual Jacobi field `(sin(πt)/π) e₂`
  (`J 0 = 0`, `D_tJ 0 = e₂`, `J 1 = 0`), hence `D_v expRead(0, π e₀)(e₂) = 0` with `e₂ ≠ 0`
  and the actual endpoint differential is not injective there.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG26Spec

open ContinuousLinearMap Filter Topology Set Manifold

section HalfCtl

open HalfSpace

/-- §7.1 positive control in the actual flat half-space. -/
def ControlHalfExp : Prop :=
  (∀ (x v : StrictC2.E4) (a b : ℝ), a < 0 → 1 < b → (∀ t ∈ Ioo a b, x + t • v ∈ HalfSpace.U) →
    Ioo a b ⊆ SH.domC chart 0 (x, v) ∧
    (∀ t ∈ Ioo a b, chart (SH.expCurve chart x v t) = x + t • v) ∧
    SH.expRead chart x v = x + v) ∧
  chart (chart.symm 0) = 0 ∧
  ∃ (ρ κ r : ℝ) (Φ : StrictC2.E4 → StrictC2.E4 → StrictC2.E4), 0 < ρ ∧ 0 < κ ∧
    ExpDomainProps SH chart 0 ρ κ ∧ ExpZeroProps SH chart 0 ρ ∧ ExpLogProps SH chart 0 ρ r Φ ∧
    ExpRadialProps SH chart 0 ρ ∧ ExpGaussProps SH chart chart_mem 0 ρ κ ∧
    (∀ x ∈ Metric.ball (0 : StrictC2.E4) ρ, ∀ v ∈ Metric.ball (0 : StrictC2.E4) ρ,
      SH.expRead chart x v = x + v ∧
      fderiv ℝ (SH.expRead chart x) v = ContinuousLinearMap.id ℝ StrictC2.E4 ∧
      ∀ u : StrictC2.E4,
        (SH.metric chart chart_mem).g (SH.expRead chart x v) (fderiv ℝ (SH.expRead chart x) v u)
          (fderiv ℝ (SH.expRead chart x) v v) = Minkowski.eta u v) ∧
    (∀ x ∈ Metric.ball (0 : StrictC2.E4) r, ∀ y ∈ Metric.ball (0 : StrictC2.E4) r, Φ x y = y - x)

/-- §7.1 negative control: the actual time-`1` datum `(0, e₁)` leaves the actual domain. -/
def NegativeHalfExpDomain : Prop :=
  (0 : StrictC2.E4) ∈ chart.target ∧
  (∀ t ∈ SH.domC chart 0 (0, StrictC2.ev 1),
    chart (SH.expCurve chart 0 (StrictC2.ev 1) t) = t • StrictC2.ev 1 ∧ t < 1) ∧
  (1 : ℝ) ∉ SH.domC chart 0 (0, StrictC2.ev 1) ∧
  SH.expRead chart 0 (StrictC2.ev 1) ≠ (0 : StrictC2.E4) + (1 : ℝ) • StrictC2.ev 1

end HalfCtl

section TwoChartCtl

open TwoChart

/-- §7.2 strict `C²` two-chart control: one actual endpoint, two different chart readings,
both logs read back, Gauss instantiated in both charts. -/
def ControlTwoChartExp : Prop :=
  ¬ ContDiffAt ℝ 3 (S.metric eMinus eMinus_mem).g 0 ∧
  ExpChartChange S ∧
  eMinus (H.symm 0) = 0 ∧ ePlus (H.symm 0) = 0 ∧ transition eMinus ePlus 0 = 0 ∧
  (∀ w : E4, fderiv ℝ (transition eMinus ePlus) 0 w = w) ∧
  ∃ (ρm κm rm ρp κp rp ε : ℝ) (Φm Φp : E4 → E4 → E4),
    0 < ρm ∧ 0 < κm ∧ ExpDomainProps S eMinus 0 ρm κm ∧ ExpZeroProps S eMinus 0 ρm ∧
    ExpLogProps S eMinus 0 ρm rm Φm ∧ ExpRadialProps S eMinus 0 ρm ∧
    ExpGaussProps S eMinus eMinus_mem 0 ρm κm ∧
    0 < ρp ∧ 0 < κp ∧ ExpDomainProps S ePlus 0 ρp κp ∧ ExpZeroProps S ePlus 0 ρp ∧
    ExpLogProps S ePlus 0 ρp rp Φp ∧ ExpRadialProps S ePlus 0 ρp ∧
    ExpGaussProps S ePlus ePlus_mem 0 ρp κp ∧
    0 < ε ∧
    ∀ c : ℝ, |c| < ε →
      c • StrictC2.ev 0 ∈ Metric.ball (0 : E4) ρm ∧ c • StrictC2.ev 0 ∈ Metric.ball (0 : E4) ρp ∧
      (∀ t : ℝ, S.expCurve eMinus 0 (c • StrictC2.ev 0) t = gamma (c * t)) ∧
      S.expCurve ePlus 0 (c • StrictC2.ev 0) = S.expCurve eMinus 0 (c • StrictC2.ev 0) ∧
      S.expPoint eMinus 0 (c • StrictC2.ev 0) = gamma c ∧
      S.expPoint ePlus 0 (c • StrictC2.ev 0) = gamma c ∧
      S.expRead eMinus 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0 ∧
      S.expRead ePlus 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1 ∧
      Φm 0 (c • StrictC2.ev 0) = c • StrictC2.ev 0 ∧
      Φp 0 (c • StrictC2.ev 0 + c ^ 2 • StrictC2.ev 1) = c • StrictC2.ev 0 ∧
      (∀ u : E4, (S.metric eMinus eMinus_mem).g (S.expRead eMinus 0 (c • StrictC2.ev 0))
          (fderiv ℝ (S.expRead eMinus 0) (c • StrictC2.ev 0) u)
          (fderiv ℝ (S.expRead eMinus 0) (c • StrictC2.ev 0) (c • StrictC2.ev 0)) =
        (S.metric eMinus eMinus_mem).g 0 u (c • StrictC2.ev 0)) ∧
      (∀ u : E4, (S.metric ePlus ePlus_mem).g (S.expRead ePlus 0 (c • StrictC2.ev 0))
          (fderiv ℝ (S.expRead ePlus 0) (c • StrictC2.ev 0) u)
          (fderiv ℝ (S.expRead ePlus 0) (c • StrictC2.ev 0) (c • StrictC2.ev 0)) =
        (S.metric ePlus ePlus_mem).g 0 u (c • StrictC2.ev 0)) ∧
      (c ≠ 0 → S.expRead eMinus 0 (c • StrictC2.ev 0) ≠ S.expRead ePlus 0 (c • StrictC2.ev 0))

end TwoChartCtl

section PlaneWaveCtl

open Minkowski (E4 ev)

/-- (Input) the explicit rescaled Jacobi field `(sin(πt)/π) e₂` along `γN(πt)`. -/
noncomputable def jPWpi (t : ℝ) : E4 := (Real.sin (Real.pi * t) / Real.pi) • ev 2

/-- §7.3 plane-wave conjugate control: the actual endpoint differential at the nonzero datum
`(0, π e₀)` has the nonzero kernel vector `e₂`. -/
def ControlPWExpKernel : Prop :=
  SG23Spec.Spw.domC (chartAt E4 (0 : E4)) 0 (0, Real.pi • ev 0) = univ ∧
  (∀ t : ℝ, SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0) t =
    PlaneWave.gamN (Real.pi * t)) ∧
  SG23Spec.Spw.expPoint (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0) = PlaneWave.gamN Real.pi ∧
  (∃ U : Set (E4 × E4), IsOpen U ∧ ((0 : E4), Real.pi • ev 0) ∈ U ∧
    (∀ z ∈ U, ∃ κ > (0 : ℝ), Ioo (-κ) (1 + κ) ⊆ SG23Spec.Spw.domC (chartAt E4 (0 : E4)) 0 z) ∧
    ContDiffOn ℝ 1 (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2) U) ∧
  HasFDerivAt (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
    (fderiv ℝ (fun z : E4 × E4 => SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) z.1 z.2)
      ((0 : E4), Real.pi • ev 0)) ((0 : E4), Real.pi • ev 0) ∧
  HasFDerivAt (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0)
    (fderiv ℝ (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) (Real.pi • ev 0)) (Real.pi • ev 0) ∧
  SG23Spec.Spw.IsJacobiAlong (SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0))
    jPWpi univ ∧
  jPWpi 0 = 0 ∧
  SG23Spec.Spw.covDA (SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0)) jPWpi 0 =
    ev 2 ∧
  jPWpi 1 = 0 ∧
  EqOn (varField fun s =>
      SG23Spec.Spw.expCurve (chartAt E4 (0 : E4)) 0 (Real.pi • ev 0 + s • ev 2)) jPWpi univ ∧
  fderiv ℝ (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) (Real.pi • ev 0) (ev 2) = 0 ∧
  (ev 2 : E4) ≠ 0 ∧
  ¬ Function.Injective (fderiv ℝ (SG23Spec.Spw.expRead (chartAt E4 (0 : E4)) 0) (Real.pi • ev 0))

end PlaneWaveCtl

end SG26Spec

end SingularityLab.Geometry
