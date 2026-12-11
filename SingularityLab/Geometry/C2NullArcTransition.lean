import SingularityLab.Geometry.C2NullArcAlignment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual C² local affine transitions of original trace parameters

Actual future C¹ regularity gives a scalar chart time with a local left
inverse. It cancels two continuous parameters whose actual curve values
agree locally. Applied to the verified affine geodesic alignment, it proves
the same affine relation between the original trace parameters near the
shared point, without assuming derivatives of those parameters.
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
variable {S : LorentzSpacetimeC2 E X}

/-- Continuous parameters through the same point of an actual future C¹
piece can be cancelled locally. Actual scalar chart time supplies the left
inverse internally, including at endpoints of the piece's closed interval. -/
theorem CCPiece.eventuallyEq_param_of_eventuallyEq_comp
    {γ : ℝ → X} {a b r t : ℝ} (hγ : S.CCPiece γ a b) (hr : r ∈ Icc a b)
    {α β : ℝ → ℝ} (hα : ContinuousAt α t) (hβ : ContinuousAt β t)
    (hαr : α t = r) (hβr : β t = r)
    (heq : (fun s => γ (α s)) =ᶠ[𝓝 t] fun s => γ (β s)) : α =ᶠ[𝓝 t] β := by
  have hct := hγ.2 r hr
  let e := chartAt E (γ r)
  let L : E →L[ℝ] ℝ := (S.met (γ r)).g (e (γ r)) (S.timeVecC2 (γ r))
  let f : ℝ → ℝ := fun s => L (e (γ s))
  let d : ℝ := L (vel (E := E) γ r)
  have hfC1 : ContDiffAt ℝ 1 f r := L.contDiff.contDiffAt.comp r hct.2.1
  have hd : HasDerivAt f d r :=
    L.hasFDerivAt.comp_hasDerivAt r (hct.2.1.differentiableAt (by norm_num)).hasDerivAt
  have hdneg : d < 0 := hct.2.2.2.2
  have hsd : HasStrictDerivAt f d r := hfC1.hasStrictDerivAt' hd (by norm_num)
  let inv : ℝ → ℝ := hsd.localInverse f d r hdneg.ne
  have hleft : ∀ᶠ s in 𝓝 r, inv (f s) = s := hsd.eventually_left_inverse hdneg.ne
  have hαlim : Tendsto α (𝓝 t) (𝓝 r) := by simpa only [hαr] using hα.tendsto
  have hβlim : Tendsto β (𝓝 t) (𝓝 r) := by simpa only [hβr] using hβ.tendsto
  filter_upwards [hαlim.eventually hleft, hβlim.eventually hleft, heq] with s hsa hsb hs
  have hscalar : f (α s) = f (β s) := congrArg (fun y => L (e y)) hs
  exact hsa.symm.trans ((congrArg inv hscalar).trans hsb)

variable {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The same positive affine map that aligns the actual geodesics also
relates the original continuous trace parameters throughout a neighborhood
of the shared interior point. No derivative of either trace parameter is assumed. -/
theorem c2_common_trace_affine_transition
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
      (θ₂ =ᶠ[𝓝 t] fun s => l * θ₁ s + m) ∧
      vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  obtain ⟨l, m, hl, hm, hv, heq⟩ := c2_common_trace_affine_alignment hcmp
    hκ₁ hκ₂ hgeo₁ hgeo₂ hcc₁ hcc₂ hcont₁ hmono₁ hcont₂ hmono₂
    hgraph₁ hcR haU hbU hnot ht hgraph₂
  have htI := Ioo_subset_Icc_self ht
  have hθ₁ : ContinuousAt θ₁ t := hcont₁.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hθ₂ : ContinuousAt θ₂ t := hcont₂.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hφ : ContinuousAt (fun s => l * θ₁ s + m) t :=
    (continuousAt_const.mul hθ₁).add continuousAt_const
  let D : Set ℝ := Ioo (-κ₁) (1 + κ₁) ∩
    (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)
  have hDo : IsOpen D := isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
  have hDt : θ₁ t ∈ D := by
    have h₁ := (hgraph₁ t htI).1
    have h₂ := (hgraph₂ t htI).1
    constructor
    · constructor <;> linarith [h₁.1, h₁.2]
    · change l * θ₁ t + m ∈ Ioo (-κ₂) (1 + κ₂)
      rw [← hm]
      constructor <;> linarith [h₂.1, h₂.2]
  have hpre : ∀ᶠ s in 𝓝 t, θ₁ s ∈ D := hθ₁.tendsto (hDo.mem_nhds hDt)
  have hcomp : (fun s => γ₂ (θ₂ s)) =ᶠ[𝓝 t] fun s => γ₂ (l * θ₁ s + m) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2, hpre] with s hs hsD
    exact ((hgraph₂ s hs).2).symm.trans ((hgraph₁ s hs).2.trans (heq hsD))
  have hparam : θ₂ =ᶠ[𝓝 t] fun s => l * θ₁ s + m :=
    hcc₂.eventuallyEq_param_of_eventuallyEq_comp (hgraph₂ t htI).1 hθ₂ hφ rfl hm.symm hcomp
  exact ⟨l, m, hl, hm, hparam, hv, heq⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
