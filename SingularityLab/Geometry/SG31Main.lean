import SingularityLab.Geometry.SG31Generic
import SingularityLab.Geometry.SG31Conj
import SingularityLab.Geometry.SG31Focus
import SingularityLab.Geometry.SG31Budget
import SingularityLab.Geometry.SG31Consumer

/-!
# SG-31 main root: the actual `C²` focusing bridge

Assembly of the SG-31 production roots, each proved in its own module from one arbitrary actual
`S : LorentzSpacetimeC2 E X`:

* `SG31Conj`: degenerate point-source tensors give actual conjugate pairs (timelike, and null with a
  screen-nontrivial field); tangential Jacobi fields never give conjugacy.
* `SG31Generic`: genericity of the actual `C²` curvature is non-vanishing of the tidal matrix in a
  parallel timelike / null frame, and `Ric(γ',γ')` is quadratic under `γ(c s)`.
* `SG31Focus` (M1, M2): complete actual causal geodesics with `PlateauAverageNonneg (ricA γ)` and
  genericity at one parameter carry actual conjugate pairs.
* `SG31Budget`: initial-contraction (budget) focusing and focal points of surface data.
* `SG31Consumer` (M3, M4): the HP (3.23)(ii) consumer on the maximal affine domain, and complete
  causal focusing consumed by SG-30 (`MaximalCausalNoInteriorConjugate`).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **SG-31 main root.** -/
theorem sg31MainRoot : SG31MainRoot S :=
  ⟨S.detZeroConjTimelike, S.detZeroConjNull, S.c2ActualTimelikeFocusing, S.c2ActualNullFocusing,
    S.c2ActualFocusingConsumer, S.completeFocusNoMax⟩

/-- The individual consequential roots, for consumers that need only part. -/
theorem sg31FocusingParts :
    SG31Spec.C2ActualTimelikeFocusing S ∧ SG31Spec.C2ActualNullFocusing S ∧
      SG31Spec.C2ActualFocusingConsumer S ∧ SG31Spec.CompleteFocusNoMax S :=
  ⟨S.c2ActualTimelikeFocusing, S.c2ActualNullFocusing, S.c2ActualFocusingConsumer,
    S.completeFocusNoMax⟩

/-- Concrete consumer form: a complete actual timelike geodesic with the plateau-average condition
and one generic parameter has an actual conjugate pair that no strictly containing segment can
extend as a length-maximal one. -/
theorem completeTimelike_focus_noMax {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {γ : ℝ → X} (hγ : S.IsSpacetimeGeodesic γ univ) (hneg : ∀ t, S.gA γ (vel γ) (vel γ) t < 0)
    (hav : MatrixODE.PlateauAverageNonneg (S.ricA γ))
    (hgen : ∃ t, SG31Spec.IsGenericAtC2 S (γ t) (vel γ t)) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b ∧
      ∀ a' c : ℝ, a' ≤ a → b < c → S.CCPiece γ a' c → ∀ C : Set X, IsOpen C →
        (∀ t ∈ Icc a' c, γ t ∈ C) → ¬ SG29Spec.LengthMaxIn S C γ a' c := by
  obtain ⟨-, a, b, hab, hconj⟩ := S.c2ActualTimelikeFocusing d hdim γ hγ hneg hav hgen
  refine ⟨a, b, hab, hconj, fun a' c ha' hbc hcc C hC hCmem hLM => ?_⟩
  exact S.maximalCausalNoInteriorConjugate C hC γ univ a' c hγ (subset_univ _) hcc hLM a b ha'
    hab hbc hconj

end LorentzSpacetimeC2

end SingularityLab.Geometry
