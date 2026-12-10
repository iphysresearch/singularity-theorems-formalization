import SingularityLab.Geometry.RadialWarpControlledCurvature
import SingularityLab.Geometry.RadialWarpTubeHPCausalConsumer

/-! A single explicit smooth prototype with actual compact embedded S³ and
actual nonempty complete timelike/null test families. The later Good/gates
restriction and the all-geodesic hypotheses are separate open obligations. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp.ControlledTube
open Minkowski (E4)

noncomputable def Q := ControlProfile.qControl collarWarp collarWarp_contDiff
  (fun t => (collarWarp_bounds t).1)
noncomputable def L := ControlProfile.lControl collarWarp collarWarp_contDiff
  (fun t => (collarWarp_bounds t).1)
theorem Q_contDiff (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun t => Q t i j) :=
  ControlProfile.qControl_contDiff collarWarp_contDiff (fun t => (collarWarp_bounds t).1) i j
theorem L_contDiff (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun t => L t i j) :=
  ControlProfile.lControl_contDiff collarWarp_contDiff (fun t => (collarWarp_bounds t).1) i j

noncomputable def metric : LorentzMetric E4 :=
  Tube.metric collarWarp collarWarp_contDiff collarWarp_pos Q L Q_contDiff L_contDiff
noncomputable def spacetime :=
  Tube.spacetime collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff

theorem isChronological : spacetime.IsChronological :=
  Tube.spacetime_isChronological collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
theorem c2_isChronological : spacetime.toC2.C2IsChronological :=
  Tube.c2_spacetime_isChronological collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
theorem compactEmbeddedHypersurface :
    Nonempty spacetime.toC2.C2EmbeddedCompactSpacelikeHypersurface :=
  Tube.spacetime_compactEmbeddedHypersurface collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
theorem HPInitial : spacetime.toC2.C2HP1970Initial :=
  Tube.spacetime_HPInitial collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
theorem nonemptyTimelike_and_null :
    (∃ G, P07PlusSpec.IsCompleteTimelikeLine spacetime G) ∧
      ∃ G, P07PlusSpec.IsCompleteNullLine spacetime G :=
  Tube.spacetime_nonemptyTimelike_and_null collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff
    (fun t => (collarWarp_bounds t).1)
theorem not_allCausalGeodesicsConjugate :
    ¬spacetime.toC2.C2AllCausalGeodesicsConjugate :=
  Tube.spacetime_not_allCausalGeodesicsConjugate collarWarp_contDiff collarWarp_pos Q_contDiff L_contDiff

end SingularityLab.Geometry.RadialWarp.ControlledTube
