import SingularityLab.Geometry.SG33Bridge
import SingularityLab.Geometry.SG33Ctl

/-!
# SG-33 consumer control and the control conjunction

`ctlPackageConsumer` (Ctl-8) obtains the packaged focal variation of the ingoing unit sphere in
`Smink` **through the general theorem `focalVariationPackage`** (G8); the premises, the falsity of
the incompleteness alternative and the forcing of the focal time to `1` are reused from the frozen
SG-32 control `ctlSphereConsumer`, and `J_a(1) = 0` from the frozen `ctlSphereSharp`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-- **Ctl-8.** -/
theorem ctlPackageConsumer : CtlPackageConsumer := by
  obtain ⟨hdim, hprem, hortho, hθ, hRic, hJex, -, hninc, hforce⟩ := ctlSphereConsumer
  refine ⟨hdim, hprem, hortho, hθ, hRic, hJex, fun J hJ => ?_⟩
  obtain ⟨n, e, hF, he0, hdich⟩ := focalVariationPackage Smink 2 hdim (by norm_num) sphS ellIn 0
    uStd hprem hortho hθ hRic J hJ
  rcases hdich with ⟨t₁, -, ht₁pos, ht₁le, -, hfoc, c, hc, β, hβ, -, L, R, δ, hR, hbox, hvf, -⟩ |
    ⟨hinc, -⟩
  · have ht₁ : t₁ = 1 := (hforce J hJ).1 t₁ ht₁pos (by simpa using ht₁le) ⟨c, hc, β, hβ⟩
    subst ht₁
    refine ⟨n, e, hF, he0, hfoc, c, hc, L, R, δ, hR, hbox, hvf, ?_⟩
    rw [hvf 1 ⟨lt_trans hbox.1 one_pos, hR⟩]
    have hJ1 : ∀ a, J a 1 = 0 := (ctlSphereSharp J hJ).2.1
    simp [hJ1]
  · exact absurd (by simpa using hinc) hninc

/-- **All SG-33 controls.** -/
theorem sg33Controls : SG33Controls :=
  ⟨ctlVarSphereIn, ctlVarFieldIn, ctlPackageConsumer, ctlMismatchVar, ctlEndpointIn,
    ctlVarSphereOut⟩

end SG33Spec

end SingularityLab.Geometry
