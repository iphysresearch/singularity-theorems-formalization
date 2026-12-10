import SingularityLab.Geometry.C2NullArcTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Actual C² affine compatibility on whole original overlap intervals

Local cancellation makes affine parameter equality an open condition on
the original overlap; continuity makes it closed. Connected propagation
and endpoint continuity give the entire closed overlap. The boundary API
chooses its comparison chart and seeding subinterval internally.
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

/-- An affine parameter relation at one interior point propagates across
the full closed original interval, using actual regular-curve cancellation. -/
private theorem affine_params_eqOn_of_alignment
    {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ} {a b t κ₁ κ₂ l m : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hcont₂ : ContinuousOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s))
    (heq : EqOn γ₁ (fun r => γ₂ (l * r + m))
      (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)))
    (ht : t ∈ Ioo a b) (hseed : θ₂ t = l * θ₁ t + m) :
    EqOn θ₂ (fun s => l * θ₁ s + m) (Icc a b) := by
  let A : Set ℝ := {s | θ₂ s = l * θ₁ s + m}
  have hφcont : ContinuousOn (fun s => l * θ₁ s + m) (Icc a b) :=
    (continuousOn_const.mul hcont₁).add continuousOn_const
  have hkey : Ioo a b ⊆ A := by
    apply subset_of_open_closed isPreconnected_Ioo ?_ ?_ ht hseed
    · intro s hs hsA
      have hsI := Ioo_subset_Icc_self hs
      have hθ₁ := hcont₁.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hθ₂ := hcont₂.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hφ := hφcont.continuousAt (Icc_mem_nhds hs.1 hs.2)
      let D : Set ℝ := Ioo (-κ₁) (1 + κ₁) ∩
        (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)
      have hDo : IsOpen D := isOpen_Ioo.inter (isOpen_Ioo.preimage (by fun_prop))
      have hDs : θ₁ s ∈ D := by
        have h₁ := (hgraph₁ s hsI).1
        have h₂ := (hgraph₂ s hsI).1
        constructor
        · constructor <;> linarith [h₁.1, h₁.2]
        · change l * θ₁ s + m ∈ Ioo (-κ₂) (1 + κ₂)
          rw [← hsA]
          constructor <;> linarith [h₂.1, h₂.2]
      have hpre : ∀ᶠ r in 𝓝 s, θ₁ r ∈ D := hθ₁.tendsto (hDo.mem_nhds hDs)
      have hcomp : (fun r => γ₂ (θ₂ r)) =ᶠ[𝓝 s] fun r => γ₂ (l * θ₁ r + m) := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2, hpre] with r hr hrD
        exact ((hgraph₂ r hr).2).symm.trans ((hgraph₁ r hr).2.trans (heq hrD))
      exact hcc₂.eventuallyEq_param_of_eventuallyEq_comp (hgraph₂ s hsI).1
        hθ₂ hφ rfl hsA.symm hcomp
    · intro s hs hfreq
      exact tendsto_nhds_unique_of_frequently_eq
        (hcont₂.continuousAt (Icc_mem_nhds hs.1 hs.2))
        (hφcont.continuousAt (Icc_mem_nhds hs.1 hs.2)) hfreq
  exact (show EqOn θ₂ (fun s => l * θ₁ s + m) (Ioo a b) from hkey).of_subset_closure
    hcont₂ hφcont Ioo_subset_Icc_self
    (by rw [closure_Ioo (ht.1.trans ht.2).ne])

variable {e : OpenPartialHomeomorph X E}
  {he : e ∈ atlas E X} {p : X} {ρ κ ro ri : ℝ} {Φ : E → E → E}

/-- The derived affine relation holds on the whole closed original trace,
including its endpoints, for the same l,m and actual geodesic alignment. -/
theorem c2_common_trace_affine_overlap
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
      EqOn θ₂ (fun s => l * θ₁ s + m) (Icc a b) ∧
      vel (E := E) γ₁ (θ₁ t) = l • vel (E := E) γ₂ (θ₂ t) ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  obtain ⟨l, m, hl, hm, hnear, hv, heq⟩ := c2_common_trace_affine_transition hcmp
    hκ₁ hκ₂ hgeo₁ hgeo₂ hcc₁ hcc₂ hcont₁ hmono₁ hcont₂ hmono₂
    hgraph₁ hcR haU hbU hnot ht hgraph₂
  exact ⟨l, m, hl, hm, affine_params_eqOn_of_alignment hκ₁ hκ₂ hcc₂
    hcont₁ hcont₂ hgraph₁ hgraph₂ heq ht hm, hv, heq⟩

/-- Actual boundary trace inputs suffice: all comparison data and local
containment used to seed the affine relation are internally chosen. The
resulting parameter relation holds on the entire original closed interval. -/
theorem c2_boundary_common_trace_affine_overlap
    {A : Set X} {c γ₁ γ₂ : ℝ → X} {θ₁ θ₂ : ℝ → ℝ} {a b κ₁ κ₂ : ℝ}
    (hab : a < b) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hgeo₁ : S.IsSpacetimeGeodesic γ₁ (Ioo (-κ₁) (1 + κ₁)))
    (hgeo₂ : S.IsSpacetimeGeodesic γ₂ (Ioo (-κ₂) (1 + κ₂)))
    (hcc₁ : S.CCPiece γ₁ 0 1) (hcc₂ : S.CCPiece γ₂ 0 1)
    (hcont₁ : ContinuousOn θ₁ (Icc a b)) (hmono₁ : StrictMonoOn θ₁ (Icc a b))
    (hcont₂ : ContinuousOn θ₂ (Icc a b)) (hmono₂ : StrictMonoOn θ₂ (Icc a b))
    (hgraph₁ : ∀ s ∈ Icc a b, θ₁ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₁ (θ₁ s))
    (hgraph₂ : ∀ s ∈ Icc a b, θ₂ s ∈ Icc (0 : ℝ) 1 ∧ c s = γ₂ (θ₂ s))
    (hfront : ∀ s ∈ Icc a b, c s ∈ frontier (S.C2IFut A)) :
    ∃ l m : ℝ, 0 < l ∧ EqOn θ₂ (fun s => l * θ₁ s + m) (Icc a b) ∧
      EqOn γ₁ (fun r => γ₂ (l * r + m))
        (Ioo (-κ₁) (1 + κ₁) ∩ (fun r => l * r + m) ⁻¹' Ioo (-κ₂) (1 + κ₂)) := by
  let t : ℝ := (a + b) / 2
  have ht : t ∈ Ioo a b := by dsimp only [t]; constructor <;> linarith
  have hcont : ContinuousOn c (Icc a b) :=
    (hcc₁.continuousOn.comp hcont₁ (fun s hs => (hgraph₁ s hs).1)).congr
      (fun s hs => (hgraph₁ s hs).2)
  let e := chartAt E (c t)
  have he : e ∈ atlas E X := chart_mem_atlas E (c t)
  obtain ⟨ρ, κ, ro, ri, Φ, hcmp⟩ :=
    localComparisonAt_exists S e he (mem_chart_source E (c t))
  have hcmp0 := hcmp
  rcases hcmp.1 with ⟨hρ, hκ, hri, hriro, hroρ, hD, hZ, hL, hR, hG,
    hRO, hUO, hpU, hUR, hT, hlegal⟩
  have hpre : c ⁻¹' chartBallSet e (e (c t)) ri ∈ 𝓝[Icc a b] t :=
    (hcont t (Ioo_subset_Icc_self ht)).preimage_mem_nhdsWithin (hUO.mem_nhds hpU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  let u : ℝ := max a (t - δ / 2)
  let v : ℝ := min b (t + δ / 2)
  have hau : a ≤ u := le_max_left _ _
  have hut : u < t := max_lt ht.1 (by linarith)
  have htv : t < v := lt_min ht.2 (by linarith)
  have hvb : v ≤ b := min_le_left _ _
  have huv := hut.trans htv
  have hsub : Icc u v ⊆ Icc a b := fun s hs => ⟨hau.trans hs.1, hs.2.trans hvb⟩
  have hinner : ∀ s ∈ Icc u v, c s ∈ chartBallSet e (e (c t)) ri := by
    intro s hs
    apply hball
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hu : t - δ / 2 ≤ u := le_max_right _ _
    have hv : v ≤ t + δ / 2 := min_le_right _ _
    constructor <;> linarith [hs.1, hs.2]
  have huI : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hvI : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hnot := not_c2Chron_of_mem_frontier (hfront u (hsub huI)) (hfront v (hsub hvI))
  obtain ⟨l, m, hl, hm, hnear, hv, heq⟩ := c2_common_trace_affine_transition hcmp0
    hκ₁ hκ₂ hgeo₁ hgeo₂ hcc₁ hcc₂ (hcont₁.mono hsub) (hmono₁.mono hsub)
    (hcont₂.mono hsub) (hmono₂.mono hsub) (fun s hs => hgraph₁ s (hsub hs))
    (fun s hs => hUR (hinner s hs)) (hinner u huI) (hinner v hvI) hnot ⟨hut, htv⟩
    (fun s hs => hgraph₂ s (hsub hs))
  exact ⟨l, m, hl, affine_params_eqOn_of_alignment hκ₁ hκ₂ hcc₂
    hcont₁ hcont₂ hgraph₁ hgraph₂ heq ht hm, heq⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
