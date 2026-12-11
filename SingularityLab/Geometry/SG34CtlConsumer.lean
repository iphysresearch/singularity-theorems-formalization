import SingularityLab.Geometry.SG34Bridge
import SingularityLab.Geometry.SG34Ctl

/-!
# SG-34 consumer control and the control conjunction

`ctlFocalIndexConsumer` (Ctl-14) obtains, for the ingoing unit sphere in `Smink`, the focal time
`t₁ = 1` and an admissible broken screen field with negative surface index for `b = 2` **through the
general theorem `trappedFocalIndexPackage`** (G11); the premises, the falsity of the incompleteness
alternative and the forcing of the focal time to `1` are reused from the frozen SG-32 control
`ctlSphereConsumer`, and `normalDom = univ` from the frozen `ctlSphereIn`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec SG32Spec SG33Spec
  LorentzSpacetimeC2
open Minkowski (E4 ev)

/-- **Ctl-14.** -/
theorem ctlFocalIndexConsumer : CtlFocalIndexConsumer := by
  intro J hJ
  obtain ⟨hdim, hprem, hortho, hθ, hRic, -, -, hninc, hforce⟩ := ctlSphereConsumer
  have hD : normalDom Smink sphS ellIn 0 = univ := ctlSphereIn.2.2.2.2.1
  obtain ⟨n, e, -, -, hdich⟩ := trappedFocalIndexPackage Smink 2 hdim (by norm_num) sphS ellIn 0
    uStd hprem hortho hθ hRic J hJ
  rcases hdich with ⟨t₁, -, ht₁pos, ht₁le, -, -, c, hc, β, hfoc, -, -, hall⟩ | hinc
  · have ht₁ : t₁ = 1 := (hforce J hJ).1 t₁ ht₁pos (by simpa using ht₁le) ⟨c, hc, β, hfoc⟩
    subst ht₁
    obtain ⟨V₁, V₂, hC1, hC2, hperp, hV0, hV1, hV2, hneg⟩ :=
      hall 2 (by rw [hD]; exact mem_univ 2) (by norm_num)
    exact ⟨c, hc, β, hfoc, V₁, V₂, hC1, hC2, hperp, hV0, hV1, hV2, hneg⟩
  · exact absurd (by simpa using hinc) hninc

/-- **All SG-34 controls.** -/
theorem sg34Controls : SG34Controls :=
  ⟨ctlFocalZeroIndex, ctlFocalIndexNumbers, ctlFocalIndexConsumer, ctlOutgoingIndex⟩

end SG34Spec

end SingularityLab.Geometry
