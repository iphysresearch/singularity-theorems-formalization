import SingularityLab.Geometry.SG31Main
import SingularityLab.Geometry.SG31CtlSpec
import SingularityLab.Geometry.C2ConjCtlPW
import SingularityLab.Geometry.C2NullCtlPW
import SingularityLab.Geometry.PlaneWaveCurvature

/-!
# SG-31 controls on the actual plane wave `Spw` (`q ≡ 2`)

Closes the SG-31 C1 controls: maximality of the two axes through the `toC2` bridge
(`toC2_isMaximal_iff`, `PlaneWave.isMaximal_gamT/N`), `Ric = 2` (`ricA_gamT`, `ricA_gamT/N` are the
frozen actual read-offs and `toC2_ricA` is `rfl`), `PlateauAverageNonneg` from pointwise
non-negativity, the actual conjugate pairs `(0, π)` (`pw_conj`, `pw_conjN`), the non-genericity of
the `∂_v` direction (`riem_ev_one`: `R(·, ∂_v) ∂_v = 0`, so the genericity tensor vanishes), and the
SG-31 main root instantiated at `Spw`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG31Spec

open ContinuousLinearMap Filter Topology Set Manifold MatrixODE
open Minkowski (E4 ev)

theorem ctl_ricA_gamT (t : ℝ) : SG23Spec.Spw.ricA PlaneWave.gamT t = 2 := by
  show (PlaneWave.spacetime (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2.ricA PlaneWave.gamT t = 2
  rw [LorentzSpacetime.toC2_ricA]
  exact PlaneWave.ricA_gamT (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t

theorem ctl_ricA_gamN (t : ℝ) : SG23Spec.Spw.ricA PlaneWave.gamN t = 2 := by
  show (PlaneWave.spacetime (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2.ricA PlaneWave.gamN t = 2
  rw [LorentzSpacetime.toC2_ricA]
  exact PlaneWave.ricA_gamN (q := fun _ : ℝ => (2 : ℝ)) contDiff_const t

theorem ctl_gA_gamN (t : ℝ) :
    SG23Spec.Spw.gA PlaneWave.gamN (vel PlaneWave.gamN) (vel PlaneWave.gamN) t = 0 :=
  PlaneWave.gamN_nullC2 t

theorem ctl_vel_gamN_ne (t : ℝ) : vel (E := E4) PlaneWave.gamN t ≠ 0 := by
  rw [PlaneWave.vel_gamN_ev]
  exact PlaneWave.ev_zero_ne_zero

theorem ctl_maximal_gamT : SG23Spec.Spw.IsMaximalSpacetimeGeodesic PlaneWave.gamT univ :=
  (LorentzSpacetime.toC2_isMaximal_iff _ _ _).2
    (PlaneWave.isMaximal_gamT (q := fun _ : ℝ => (2 : ℝ)) contDiff_const)

theorem ctl_maximal_gamN : SG23Spec.Spw.IsMaximalSpacetimeGeodesic PlaneWave.gamN univ :=
  (LorentzSpacetime.toC2_isMaximal_iff _ _ _).2
    (PlaneWave.isMaximal_gamN (q := fun _ : ℝ => (2 : ℝ)) contDiff_const)

/-- `CtlPWTimelike30PK`. -/
theorem ctlPWTimelike30PK : CtlPWTimelike30PK :=
  ⟨ctl_maximal_gamT, fun t => PlaneWave.pw_unit t, ctl_ricA_gamT,
    plateauAverageNonneg_of_nonneg fun t => by rw [ctl_ricA_gamT t]; norm_num,
    PlaneWave.pw_conj⟩

/-- `CtlPWNull30PK`. -/
theorem ctlPWNull30PK : CtlPWNull30PK :=
  ⟨ctl_maximal_gamN, ctl_gA_gamN, ctl_vel_gamN_ne, ctl_ricA_gamN,
    plateauAverageNonneg_of_nonneg fun t => by rw [ctl_ricA_gamN t]; norm_num,
    PlaneWave.pw_conjN⟩

/-- **The `∂_v` direction is nowhere generic**: `R(·, ∂_v)∂_v = 0` kills the genericity tensor. -/
theorem ctlNonGenericK : CtlNonGenericK := by
  intro x hg
  obtain ⟨a, b, c, d, hne⟩ := hg
  apply hne
  have hR : ∀ u : E4, ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).riem
      (chartAt E4 x x) u (ev 1) (ev 1) = 0 := fun u => by
    rw [LorentzMetric.toC2_riem]
    exact PlaneWave.riem_ev_one contDiff_const (chartAt E4 x x) u (ev 1)
  change ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
      (ev 1) a * ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g
        (chartAt E4 x x) (((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).riem
          (chartAt E4 x x) b (ev 1) (ev 1)) c *
      ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
        (ev 1) d -
    ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
        (ev 1) b * ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g
          (chartAt E4 x x) (((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).riem
            (chartAt E4 x x) a (ev 1) (ev 1)) c *
        ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
          (ev 1) d -
      ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
          (ev 1) a * ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g
            (chartAt E4 x x) (((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).riem
              (chartAt E4 x x) b (ev 1) (ev 1)) d *
          ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
            (ev 1) c +
        ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
            (ev 1) b * ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g
              (chartAt E4 x x) (((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).riem
                (chartAt E4 x x) a (ev 1) (ev 1)) d *
            ((PlaneWave.metric (fun _ : ℝ => (2 : ℝ)) contDiff_const).toC2).g (chartAt E4 x x)
              (ev 1) c = 0
  simp [hR]

/-- `CtlRootsOnSpw`. -/
theorem ctlRootsOnSpw : CtlRootsOnSpw :=
  LorentzSpacetimeC2.sg31MainRoot SG23Spec.Spw

end SG31Spec

end SingularityLab.Geometry
