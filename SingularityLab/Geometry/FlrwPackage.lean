import SingularityLab.Geometry.FlrwCausal
import SingularityLab.Geometry.FlrwTrapped
import SingularityLab.Geometry.HalfLineHP
import SingularityLab.Geometry.PlaneWaveControls

/-!
# SG-13 E: the fixed package on one actual space-time `S₂` (`H ∧ New ∧ ¬Old`), the SG-06 root
call, set strictness and the controls

Fixed definitions (unchanged library notions):
`H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`, `Old = RicciConvergence`,
`New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`.

* `flrw_H_new_not_old`: all of `H`, `New` and `¬Old` on the **same** `S₂ = Flrw.spacetime`
  (chronology from the clock, genericity for every future causal vector, the actual trapped unit
  sphere, the averaged conditions, the actual negative `Ric(−∂_τ, −∂_τ) = −6` at `p = 0`).
* `flrw_sg06_root`: the general SG-06 theorems `hawking_penrose_halfline` /
  `hawking_penrose_halfline_witness` (stated for **any** space-time) applied to `S₂`: causal
  incompleteness and an actual maximal future causal geodesic with finite, non-attained affine
  endpoint.
* `package_strict`: `Old ⇒ New` for every space-time (library
  `RicciConvergence.average_and_halfline`) together with the witness — the set of space-times with
  `H ∧ Old` is strictly contained in the set with `H ∧ New`.
* `vacuous_strictness` (**VACUOUS_STRICTNESS**): on `S₂` there is no complete future timelike and
  no complete future null affinely parametrised geodesic (`no_complete_future_causal_geodesic`,
  proved from the geodesic equation, not from any HP theorem), so `TimelikePlateauAverage` holds
  vacuously and the full-line test families of `New` are empty; the local causal geodesics are
  not empty (`ctrl_geodesic`).  This certifies the strict inclusion **for the exact present
  definitions only**: it is not a non-empty averaged compensation of negative curvature, not a new
  singularity prediction, and not the original `C²` range.
* `quarter_control`: same `S₂`, same `T = −1`: the radius-`1/4` sphere is a genuine closed spacelike
  surface but not a closed trapped surface.
* `controlP_scope`: the earlier plane-wave `controlP` has `New ∧ ¬Old` but is **not** causally
  generic, so it cannot enter the fixed `H`.
* `sg13_package`: everything above about `S₂` in one statement.
-/

set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace Flrw

open Set MatrixODE
open Minkowski (E4 ev)
open LorentzSpacetime (F2)

/-- **`H ∧ New ∧ ¬Old` on the same actual space-time `S₂`.** -/
theorem flrw_H_new_not_old :
    (spacetime.IsChronological ∧ spacetime.CausalGeneric ∧ spacetime.HPTrappingCondition) ∧
      (spacetime.TimelikePlateauAverage ∧ spacetime.NullHalfLinePlateauAverage) ∧
        ¬ spacetime.RicciConvergence :=
  ⟨⟨isChronological, causalGeneric, hpTrappingCondition⟩,
    ⟨timelikePlateauAverage, nullHalfLinePlateauAverage⟩, not_ricciConvergence⟩

/-- **The general SG-06 root applied to `S₂`**: incompleteness and an actual maximal future causal
geodesic whose maximal affine domain has a finite, non-attained supremum or infimum. -/
theorem flrw_sg06_root : ¬ spacetime.IsCausallyComplete ∧ ∃ (G : ℝ → E4) (D : Set ℝ),
    spacetime.IsMaximalSpacetimeGeodesic G D ∧ (∀ t ∈ D, spacetime.CCone (G t) (vel G t)) ∧
      ∃ T : ℝ, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  ⟨LorentzSpacetime.hawking_penrose_halfline isChronological timelikePlateauAverage
      nullHalfLinePlateauAverage causalGeneric hpTrappingCondition,
    LorentzSpacetime.hawking_penrose_halfline_witness isChronological timelikePlateauAverage
      nullHalfLinePlateauAverage causalGeneric hpTrappingCondition⟩

/-- **Strict inclusion** `{H ∧ Old} ⊊ {H ∧ New}` (among four-dimensional single-chart model
space-times `LorentzSpacetime E4 E4`; the inclusion itself holds for every space-time). -/
theorem package_strict :
    (∀ S : LorentzSpacetime E4 E4,
      (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧ S.RicciConvergence →
        (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧
          (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage)) ∧
    ∃ S : LorentzSpacetime E4 E4, (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧
      (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage) ∧ ¬ S.RicciConvergence :=
  ⟨fun _ h => ⟨h.1, h.2.average_and_halfline⟩, ⟨spacetime, flrw_H_new_not_old⟩⟩

/-- **VACUOUS_STRICTNESS diagnostic**: the full-line test families of `New` are empty on `S₂`,
while local causal geodesics exist. -/
theorem vacuous_strictness :
    (¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧ ∀ t, spacetime.TCone (G t) (vel G t)) ∧
    (¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧
        (∀ t, spacetime.CCone (G t) (vel G t)) ∧ ∀ t, spacetime.gA G (vel G) (vel G) t = 0) ∧
    (spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧ ∀ s ∈ Iio (0 : ℝ),
        spacetime.TCone (ctrlG s) (vel ctrlG s) ∧ spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1) :=
  ⟨no_complete_future_timelike_geodesic, no_complete_future_null_geodesic, ctrl_geodesic⟩

/-- **Mathematical negative control**: the radius-`1/4` sphere at `T = −1` is a genuine closed
spacelike surface of `S₂` that is not future trapped. -/
theorem quarter_control : (sphere (1 / 4)).Nonempty ∧ IsCompact (sphere (1 / 4)) ∧
    spacetime.IsSpacelikeSubmanifold (sphere (1 / 4)) F2 ∧
      ¬ spacetime.IsClosedTrappedSurface (sphere (1 / 4)) :=
  ⟨sphere_nonempty _ (by norm_num), isCompact_sphere _, isSpacelikeSubmanifold_sphere _ (by norm_num),
    not_isClosedTrappedSurface_quarter⟩

/-- **Scope control** (reused, same `controlP`): `New ∧ ¬Old` but not causally generic. -/
theorem controlP_scope : (PlaneWave.spacetime controlP contDiff_controlP).TimelikePlateauAverage ∧
    (PlaneWave.spacetime controlP contDiff_controlP).NullHalfLinePlateauAverage ∧
    ¬ (PlaneWave.spacetime controlP contDiff_controlP).RicciConvergence ∧
    ¬ (PlaneWave.spacetime controlP contDiff_controlP).CausalGeneric :=
  let h := PlaneWave.planeWave_curvature_pair_strictness
  ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- **The SG-13 package on the single actual space-time `S₂`.** -/
theorem sg13_package :
    ((spacetime.IsChronological ∧ spacetime.CausalGeneric ∧ spacetime.HPTrappingCondition) ∧
      (spacetime.TimelikePlateauAverage ∧ spacetime.NullHalfLinePlateauAverage) ∧
        ¬ spacetime.RicciConvergence) ∧
    (spacetime.TCone 0 (-ev 0) ∧
      (spacetime.met 0).ricci (chartAt E4 (0 : E4) 0) (-ev 0) (-ev 0) = -6) ∧
    spacetime.IsClosedTrappedSurface (sphere 1) ∧
    (¬ spacetime.IsCausallyComplete ∧ ∃ (G : ℝ → E4) (D : Set ℝ),
      spacetime.IsMaximalSpacetimeGeodesic G D ∧ (∀ t ∈ D, spacetime.CCone (G t) (vel G t)) ∧
        ∃ T : ℝ, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t)) ∧
    ((¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧
        ∀ t, spacetime.TCone (G t) (vel G t)) ∧
      (¬ ∃ G : ℝ → E4, spacetime.IsSpacetimeGeodesic G univ ∧
        (∀ t, spacetime.CCone (G t) (vel G t)) ∧ ∀ t, spacetime.gA G (vel G) (vel G) t = 0) ∧
      (spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧ ∀ s ∈ Iio (0 : ℝ),
        spacetime.TCone (ctrlG s) (vel ctrlG s) ∧
          spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1)) ∧
    ((sphere (1 / 4)).Nonempty ∧ IsCompact (sphere (1 / 4)) ∧
      spacetime.IsSpacelikeSubmanifold (sphere (1 / 4)) F2 ∧
        ¬ spacetime.IsClosedTrappedSurface (sphere (1 / 4))) :=
  ⟨flrw_H_new_not_old, ⟨negRicci_witness.1, negRicci_witness.2.1⟩, isClosedTrappedSurface_one,
    flrw_sg06_root, vacuous_strictness, quarter_control⟩

end Flrw

end SingularityLab.Geometry
