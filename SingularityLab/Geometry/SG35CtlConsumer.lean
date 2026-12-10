import SingularityLab.Geometry.SG35Bridge
import SingularityLab.Geometry.SG35Ctl

/-!
# SG-35 consumer controls and the control conjunction

* `ctlSurfaceVariationConsumer` (Ctl-22) obtains, for the ingoing unit sphere in `Smink`, the focal
  time `t₁ = 1` and, for `b = 2`, an actual surface-start variation with `E″(0) < 0` and
  negative-energy slices **through the general theorem `trappedSurfaceVariationPackage`** (G15);
  premises, the falsity of the incompleteness alternative and the forcing of the focal time are
  reused from the frozen SG-32 control `ctlSphereConsumer`.
* `ctlOutgoingNoNegEnergy` (Ctl-23, anti-control): on the outgoing sphere every actual
  surface-start variation of an admissible broken pair has `E″(0) ≥ 0` — through the general G13
  (`E″(0) = surfaceIndex`, uniqueness of the derivative) and the frozen SG-34 anti-control
  `ctlOutgoingNoNegIndex`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG35Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec
  LorentzSpacetimeC2
open Minkowski (E4 ev)

/-- **Ctl-22.** -/
theorem ctlSurfaceVariationConsumer : CtlSurfaceVariationConsumer := by
  intro J hJ
  obtain ⟨hdim, hprem, hortho, hθ, hRic, -, -, hninc, hforce⟩ := ctlSphereConsumer
  have hD : normalDom Smink sphS ellIn 0 = univ := ctlSphereIn.2.2.2.2.1
  obtain ⟨n, e, -, -, hdich⟩ := trappedSurfaceVariationPackage Smink 2 hdim (by norm_num) sphS
    ellIn 0 uStd hprem hortho hθ hRic J hJ
  rcases hdich with ⟨t₁, -, ht₁pos, ht₁le, -, -, c, hc, β, hfoc, -, hall⟩ | hinc
  · have ht₁ : t₁ = 1 := (hforce J hJ).1 t₁ ht₁pos (by simpa using ht₁le) ⟨c, hc, β, hfoc⟩
    subst ht₁
    obtain ⟨V₁, V₂, Q, -, -, -, -, -, -, -, hQ, τ₀, hτ₀, hvar⟩ :=
      hall 2 (by rw [hD]; exact mem_univ 2) (by norm_num)
    obtain ⟨δ, hδ, s₀, hs₀, hneg⟩ := hvar (min (τ₀ / 2) (1 / 2))
      ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    exact ⟨c, hc, β, hfoc, V₁, V₂, Q, _, δ, hQ, hδ, s₀, hs₀, hneg⟩
  · exact absurd (by simpa using hinc) hninc

/-- **Ctl-23.** -/
theorem ctlOutgoingNoNegEnergy : CtlOutgoingNoNegEnergy := by
  intro w V₁ V₂ τ t₁ b δ Q hC1₁ hC1₂ hperp h0 hj hb hsv
  have hprem : IsNullNormalSurfaceAt Smink sphS ellOut 0 := by
    rw [ellOut_eq']; exact prem_ellE (by norm_num)
  have hD : normalDom Smink sphS ellOut 0 = univ := by rw [ellOut_eq']; exact (normal_ellE 1).1
  obtain ⟨hτ, hτt₁, ht₁b, hδ, -, -, -, -, -, E₁, hE₁, -, hE₁'⟩ := hsv
  obtain ⟨-, hmain⟩ := surfaceStartBridge Smink 2 sphS ellOut 0 w hprem V₁ V₂ t₁ b hC1₁ hC1₂
    (by linarith) ht₁b (by rw [hD]; exact mem_univ b) h0 hj hb
  obtain ⟨δ', hsv'⟩ := hmain τ hτ hτt₁ fun t _ => by rw [chartAt_E4]; exact mem_univ _
  obtain ⟨-, -, -, hδ', -, -, -, -, -, E₁', hE₁'', -, hE₁'''⟩ := hsv'
  have heq : E₁ =ᶠ[𝓝 0] E₁' := by
    filter_upwards [Ioo_mem_nhds (by linarith [lt_min hδ hδ'] : -min δ δ' < 0) (lt_min hδ hδ')]
      with s hs
    exact (hE₁ s ⟨by linarith [hs.1, min_le_left δ δ'], by linarith [hs.2, min_le_left δ δ']⟩).unique
      (hE₁'' s ⟨by linarith [hs.1, min_le_right δ δ'], by linarith [hs.2, min_le_right δ δ']⟩)
  have hQ : Q = surfaceIndex Smink sphS ellOut 0 w V₁ V₂ t₁ b :=
    hE₁'.unique (hE₁'''.congr_of_eventuallyEq heq)
  rw [hQ]
  exact ctlOutgoingNoNegIndex w (by linarith) ht₁b.le hC1₁ hC1₂ hperp

/-- **All SG-35 controls.** -/
theorem sg35Controls : SG35Controls :=
  ⟨ctlSurfaceStartNumbers, ctlFocalZeroEnergy, ctlOutgoingEnergy, ctlBoundarySign,
    ctlNaiveEndpoints, ctlJunctionMismatch, ctlSurfaceVariationConsumer, ctlOutgoingNoNegEnergy⟩

end SG35Spec

end SingularityLab.Geometry
