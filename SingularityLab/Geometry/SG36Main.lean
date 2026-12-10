import SingularityLab.Geometry.SG36Spec
import SingularityLab.Geometry.SG36Ctl

/-!
# SG-36 main results (P-03 main line Q2b, bounded)

* `futureSignPersists` — G17: on a connected interval a continuous nowhere-zero real function keeps
  the sign of its left endpoint (the velocity cannot leave the timelike cone without hitting `0`).
* The chord-regularity statement of G16 is **not** in this file: the corrected target
  `ChordRegularC` and its proof `chordRegularC` are in `SG36SpecB.lean` / `SG36MainB.lean`
  (the C1 statement was missing a chart-source hypothesis; the correction is C1b, recorded in
  `notes/SG36_CONTRACT.md` §4).
* The witness `chordConnectionWitness` (G20) is in `SG36CtlConsumer.lean`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG36Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

/-! ### G17: the sign persists on a connected interval -/

/-- **G17**: a continuous, nowhere-zero real function on `[a,b]` that is negative at `a` is
negative on all of `[a,b]`. -/
theorem futureSignPersists : FutureSignPersists := by
  intro f a b hab hcont hne hfa t ht
  rcases eq_or_lt_of_le ht.1 with hta | hta
  · rw [← hta]; exact hfa
  · by_contra hcon
    push Not at hcon
    have hpos : 0 < f t := lt_of_le_of_ne hcon (Ne.symm (hne t ht))
    have hsub : Icc a t ⊆ Icc a b := fun r hr => ⟨hr.1, le_trans hr.2 ht.2⟩
    have hc : ContinuousOn f (Icc a t) := hcont.mono hsub
    have h0mem : (0 : ℝ) ∈ Icc (f a) (f t) := ⟨hfa.le, hpos.le⟩
    obtain ⟨c, hcI, hfc⟩ := intermediate_value_Icc hta.le hc h0mem
    exact hne c (hsub hcI) hfc

end SG36Spec

end SingularityLab.Geometry
