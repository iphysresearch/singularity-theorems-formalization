import SingularityLab.Geometry.FlrwPackage

/-!
# SG-13: the fixed expected types

Each `example` states the **complete** expected type of an SG-13 target and closes it by bare
application of the production theorem (exact-type check, not a name check): a weakened or added
hypothesis, a changed conclusion or a missing parameter fails to compile.

Checkpoint discipline: these statements were elaborated as `example : Prop := …` **before** any
proof was written (`scratch/sg13_expected_types.lean`, SG-13 checkpoint C1); this file is the
mechanical conversion `example : T := NAME` of that list (plus the summary `sg13_package`).  The
fixed package is written with the unchanged library notions only:
`H = IsChronological ∧ CausalGeneric ∧ HPTrappingCondition`, `Old = RicciConvergence`,
`New = TimelikePlateauAverage ∧ NullHalfLinePlateauAverage`; no hypothesis about curvature,
energy, completeness, genericity or trapped surfaces enters any statement about `S₂`.

Groups: M model/metric/orientation, K constructed connection and curvature, O actual `¬Old` and
NCC, C chronology and complete genericity, G geodesics/conserved quantities/no complete causal
geodesic/`New`/local control, T trapped unit sphere and radius-1/4 negative control, P package,
SG-06 root, set strictness, VACUOUS_STRICTNESS diagnostic, controls; the last two items use
existing general library theorems (any space-time) under their old names.
-/

set_option maxSynthPendingDepth 2

open SingularityLab.Geometry SingularityLab.Geometry.Flrw SingularityLab.MatrixODE Set
open Minkowski (E4 ev)
open LorentzSpacetime (F2)

/-! ## M: model, metric relation, orientation -/

-- ⟶ Flrw.g_apply
example : ∀ z V W : E4,
  g z V W = -Real.exp (2 * z 0) * (V 0 * W 0) + Real.exp (4 * z 0) * sdot V W :=
  Flrw.g_apply
-- ⟶ Flrw.isLorentzian_g
example : ∀ z : E4, IsLorentzian (g z) :=
  Flrw.isLorentzian_g
-- ⟶ Flrw.contDiff_g
example : ContDiff ℝ (⊤ : ℕ∞) g :=
  Flrw.contDiff_g
-- ⟶ Flrw.g_clock_form
example : ∀ x V : E4,
  g x V V = -(-Real.exp (x 0) * V 0) ^ 2 + clock x ^ 4 * sdot V V :=
  Flrw.g_clock_form
-- ⟶ Flrw.clock_neg
example : ∀ x : E4, clock x < 0 :=
  Flrw.clock_neg
-- ⟶ Flrw.spacetime_metric
example : ∀ (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4), Flrw.spacetime.metric e he = metric :=
  Flrw.spacetime_metric
-- ⟶ Flrw.spacetime_met
example : ∀ x : E4, Flrw.spacetime.met x = metric :=
  Flrw.spacetime_met
-- ⟶ Flrw.met_g_apply
example : ∀ x V W : E4, (Flrw.spacetime.met x).g (chartAt E4 x x) V W = g x V W :=
  Flrw.met_g_apply
-- ⟶ Flrw.timeAt_eq
example : ∀ x : E4, Flrw.spacetime.timeAt x = -ev 0 :=
  Flrw.timeAt_eq
-- ⟶ Flrw.isFutureVec_iff
example : ∀ x v : E4, Flrw.spacetime.IsFutureVec x v ↔ v 0 < 0 :=
  Flrw.isFutureVec_iff
-- ⟶ Flrw.gMat_mul_ginvMat
example : ∀ z : E4, gMat z * ginvMat z = 1 :=
  Flrw.gMat_mul_ginvMat

/-! ## K: constructed connection and curvature -/

-- ⟶ Flrw.Γ_eq
example : ∀ z a b : E4, metric.Γ z a b = Gam z a b :=
  Flrw.Γ_eq
-- ⟶ Flrw.Γ_coord
example : ∀ z : E4, metric.Γ z (ev 0) (ev 0) = ev 0 ∧
  (∀ i : Fin 3, metric.Γ z (ev i.succ) (ev i.succ) = (2 * Real.exp (2 * z 0)) • ev 0 ∧
    metric.Γ z (ev 0) (ev i.succ) = (2 : ℝ) • ev i.succ ∧
    metric.Γ z (ev i.succ) (ev 0) = (2 : ℝ) • ev i.succ) ∧
  ∀ i j : Fin 3, i ≠ j → metric.Γ z (ev i.succ) (ev j.succ) = 0 :=
  Flrw.Γ_coord
-- ⟶ Flrw.fderiv_Γ_apply
example : ∀ z d a b : E4, fderiv ℝ metric.Γ z d a b = DGam z d a b :=
  Flrw.fderiv_Γ_apply
-- ⟶ Flrw.riem_eq
example : ∀ z u v w : E4, metric.riem z u v w = Rf z u v w :=
  Flrw.riem_eq
-- ⟶ Flrw.ricci_eq
example : ∀ z V W : E4,
  metric.ricci z V W = -6 * (V 0 * W 0) + 10 * Real.exp (2 * z 0) * sdot V W :=
  Flrw.ricci_eq
-- ⟶ Flrw.ricci_coord
example : ∀ z : E4, metric.ricci z (ev 0) (ev 0) = -6 ∧
  (∀ i : Fin 3, metric.ricci z (ev i.succ) (ev i.succ) = 10 * Real.exp (2 * z 0)) ∧
  ∀ i j : Fin 4, i ≠ j → metric.ricci z (ev i) (ev j) = 0 :=
  Flrw.ricci_coord
-- ⟶ Flrw.scalar_eq
example : ∀ z : E4,
  ∑ a, ∑ b, ginvMat z a b * metric.ricci z (ev a) (ev b) = 36 * Real.exp (-2 * z 0) :=
  Flrw.scalar_eq

/-! ## O: actual failure of `Old` and pointwise null convergence -/

-- ⟶ Flrw.negRicci_witness
example : Flrw.spacetime.TCone 0 (-ev 0) ∧
  (Flrw.spacetime.met 0).ricci (chartAt E4 (0 : E4) 0) (-ev 0) (-ev 0) = -6 ∧ clock 0 = -1 :=
  Flrw.negRicci_witness
-- ⟶ Flrw.not_ricciConvergence
example : ¬ Flrw.spacetime.RicciConvergence :=
  Flrw.not_ricciConvergence
-- ⟶ Flrw.ricci_null
example : ∀ x v : E4, Flrw.spacetime.CCone x v → (Flrw.spacetime.met x).g (chartAt E4 x x) v v = 0 →
  (Flrw.spacetime.met x).ricci (chartAt E4 x x) v v = 4 * v 0 ^ 2 ∧ 0 < (Flrw.spacetime.met x).ricci (chartAt E4 x x) v v :=
  Flrw.ricci_null
-- ⟶ Flrw.nullRicciConvergence
example : Flrw.spacetime.NullRicciConvergence :=
  Flrw.nullRicciConvergence

/-! ## C: chronology and complete causal genericity -/

-- ⟶ Flrw.clock_lt_of_causalCurve
example : ∀ (c : ℝ → E4) (a b : ℝ), Flrw.spacetime.IsCausalCurve c a b → clock (c a) < clock (c b) :=
  Flrw.clock_lt_of_causalCurve
-- ⟶ Flrw.isChronological
example : Flrw.spacetime.IsChronological :=
  Flrw.isChronological
-- ⟶ Flrw.tidalForm_self
example : ∀ z u w : E4, metric.tidalForm z u w w =
  Real.exp (4 * z 0) * (-2 * sdot (w 0 • u - u 0 • w) (w 0 • u - u 0 • w) +
    4 * Real.exp (2 * z 0) * (sdot u u * sdot w w - sdot u w ^ 2)) :=
  Flrw.tidalForm_self
-- ⟶ Flrw.isGenericAt_of_ne
example : ∀ x v : E4, v 0 ≠ 0 → Flrw.spacetime.IsGenericAt x v :=
  Flrw.isGenericAt_of_ne
-- ⟶ Flrw.isGenericAt_of_cCone
example : ∀ x v : E4, Flrw.spacetime.CCone x v → Flrw.spacetime.IsGenericAt x v :=
  Flrw.isGenericAt_of_cCone
-- ⟶ Flrw.causalGeneric
example : Flrw.spacetime.CausalGeneric :=
  Flrw.causalGeneric

/-! ## G: geodesic equations, conserved quantities, no complete causal geodesic -/

-- ⟶ Flrw.isSpacetimeGeodesic_iff
example : ∀ (G : ℝ → E4) (I : Set ℝ), Flrw.spacetime.IsSpacetimeGeodesic G I ↔ metric.IsGeodesic G I :=
  Flrw.isSpacetimeGeodesic_iff
-- ⟶ Flrw.geod_momentum
example : ∀ (G : ℝ → E4) (I : Set ℝ), Flrw.spacetime.IsSpacetimeGeodesic G I → ∀ i : Fin 3,
  ∀ s ∈ I, ∀ t ∈ I,
    Real.exp (4 * G s 0) * deriv G s i.succ = Real.exp (4 * G t 0) * deriv G t i.succ :=
  Flrw.geod_momentum
-- ⟶ Flrw.geod_energy
example : ∀ (G : ℝ → E4) (I : Set ℝ), Flrw.spacetime.IsSpacetimeGeodesic G I → ∀ s ∈ I, ∀ t ∈ I,
  Real.exp (2 * G s 0) * deriv G s 0 ^ 2 - Real.exp (4 * G s 0) * sdot (deriv G s) (deriv G s) =
    Real.exp (2 * G t 0) * deriv G t 0 ^ 2 - Real.exp (4 * G t 0) * sdot (deriv G t) (deriv G t) :=
  Flrw.geod_energy
-- ⟶ Flrw.clock_hasDerivAt
example : ∀ (G : ℝ → E4) (I : Set ℝ), Flrw.spacetime.IsSpacetimeGeodesic G I → ∀ s ∈ I,
  HasDerivAt (fun u => clock (G u)) (-Real.exp (G s 0) * deriv G s 0) s :=
  Flrw.clock_hasDerivAt
-- ⟶ Flrw.clock_deriv_sq
example : ∀ (G : ℝ → E4) (s : ℝ),
  (-Real.exp (G s 0) * deriv G s 0) ^ 2 =
    (Real.exp (2 * G s 0) * deriv G s 0 ^ 2 - Real.exp (4 * G s 0) * sdot (deriv G s) (deriv G s)) +
      (∑ i : Fin 3, (Real.exp (4 * G s 0) * deriv G s i.succ) ^ 2) / clock (G s) ^ 4 :=
  Flrw.clock_deriv_sq
-- ⟶ Flrw.no_complete_future_causal_geodesic
example : ∀ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ →
  (∀ t, Flrw.spacetime.CCone (G t) (vel G t)) → False :=
  Flrw.no_complete_future_causal_geodesic
-- ⟶ Flrw.no_complete_future_timelike_geodesic
example : ¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧ ∀ t, Flrw.spacetime.TCone (G t) (vel G t) :=
  Flrw.no_complete_future_timelike_geodesic
-- ⟶ Flrw.no_complete_future_null_geodesic
example : ¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧
  (∀ t, Flrw.spacetime.CCone (G t) (vel G t)) ∧ ∀ t, Flrw.spacetime.gA G (vel G) (vel G) t = 0 :=
  Flrw.no_complete_future_null_geodesic
-- ⟶ Flrw.timelikePlateauAverage
example : Flrw.spacetime.TimelikePlateauAverage :=
  Flrw.timelikePlateauAverage
-- ⟶ Flrw.nullHalfLinePlateauAverage
example : Flrw.spacetime.NullHalfLinePlateauAverage :=
  Flrw.nullHalfLinePlateauAverage
-- ⟶ Flrw.ctrl_geodesic
example : Flrw.spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧
  ∀ s ∈ Iio (0 : ℝ), Flrw.spacetime.TCone (ctrlG s) (vel ctrlG s) ∧ Flrw.spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1 :=
  Flrw.ctrl_geodesic

/-! ## T: the actual trapped unit sphere and the radius-1/4 negative control -/

-- ⟶ Flrw.sphere_nonempty
example : ∀ r : ℝ, 0 ≤ r → (sphere r).Nonempty :=
  Flrw.sphere_nonempty
-- ⟶ Flrw.isCompact_sphere
example : ∀ r : ℝ, IsCompact (sphere r) :=
  Flrw.isCompact_sphere
-- ⟶ Flrw.isSpacelikeSubmanifold_sphere
example : ∀ r : ℝ, 0 < r → Flrw.spacetime.IsSpacelikeSubmanifold (sphere r) F2 :=
  Flrw.isSpacelikeSubmanifold_sphere
-- ⟶ Flrw.normal_trace
example : ∀ (r : ℝ), 0 < r → ∀ (P : Flrw.spacetime.SpacelikePatch (sphere r) F2) (y : F2), y ∈ P.V →
  ∀ k : E4, (Flrw.spacetime.metric P.e P.he).g (P.φ y) k k = 0 →
  (∀ w, (Flrw.spacetime.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
  ∀ u : Fin 2 → F2, (∀ i j, (Flrw.spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) →
  ∑ i, Flrw.spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) = -4 * k 0 - 2 * sdot k (P.φ y) / r ^ 2 :=
  Flrw.normal_trace
-- ⟶ Flrw.future_null_normal_trace
example : ∀ (r : ℝ), 0 < r → ∀ (P : Flrw.spacetime.SpacelikePatch (sphere r) F2) (y : F2), y ∈ P.V →
  ∀ k : E4, (Flrw.spacetime.metric P.e P.he).g (P.φ y) k k = 0 →
  (∀ w, (Flrw.spacetime.metric P.e P.he).g (P.φ y) k (fderiv ℝ P.φ y w) = 0) →
  (Flrw.spacetime.metric P.e P.he).g (P.φ y) (Flrw.spacetime.timeField P.e P.he (P.φ y)) k < 0 →
  ∀ u : Fin 2 → F2, (∀ i j, (Flrw.spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) →
  0 < -k 0 ∧ (∑ i, Flrw.spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) = -k 0 * (4 - 2 / r) ∨
    ∑ i, Flrw.spacetime.secondFFv (he := P.he) P.φ y k (u i) (u i) = -k 0 * (4 + 2 / r)) :=
  Flrw.future_null_normal_trace
-- ⟶ Flrw.isTrappedPatch_one
example : ∀ P : Flrw.spacetime.SpacelikePatch (sphere 1) F2, P.IsTrappedPatch :=
  Flrw.isTrappedPatch_one
-- ⟶ Flrw.isClosedTrappedSurface_one
example : Flrw.spacetime.IsClosedTrappedSurface (sphere 1) :=
  Flrw.isClosedTrappedSurface_one
-- ⟶ Flrw.hpTrappingCondition
example : Flrw.spacetime.HPTrappingCondition :=
  Flrw.hpTrappingCondition
-- ⟶ Flrw.quarter_bad
example : ∀ (P : Flrw.spacetime.SpacelikePatch (sphere (1 / 4)) F2) (y : F2), y ∈ P.V →
  (Flrw.spacetime.metric P.e P.he).g (P.φ y) (kOut (1 / 4) (P.φ y)) (kOut (1 / 4) (P.φ y)) = 0 ∧
  (∀ w, (Flrw.spacetime.metric P.e P.he).g (P.φ y) (kOut (1 / 4) (P.φ y)) (fderiv ℝ P.φ y w) = 0) ∧
  (Flrw.spacetime.metric P.e P.he).g (P.φ y) (Flrw.spacetime.timeField P.e P.he (P.φ y)) (kOut (1 / 4) (P.φ y)) < 0 ∧
  ∃ u : Fin 2 → F2, (∀ i j, (Flrw.spacetime.metric P.e P.he).g (P.φ y) (fderiv ℝ P.φ y (u i))
      (fderiv ℝ P.φ y (u j)) = if i = j then 1 else 0) ∧
    ∑ i, Flrw.spacetime.secondFFv (he := P.he) P.φ y (kOut (1 / 4) (P.φ y)) (u i) (u i) = -4 :=
  Flrw.quarter_bad
-- ⟶ Flrw.not_isTrappedPatch_quarter
example : ∀ P : Flrw.spacetime.SpacelikePatch (sphere (1 / 4)) F2, P.V.Nonempty → ¬ P.IsTrappedPatch :=
  Flrw.not_isTrappedPatch_quarter
-- ⟶ Flrw.not_isClosedTrappedSurface_quarter
example : ¬ Flrw.spacetime.IsClosedTrappedSurface (sphere (1 / 4)) :=
  Flrw.not_isClosedTrappedSurface_quarter

/-! ## P: the same-`S₂` package, the SG-06 root call, set strictness and controls -/

-- ⟶ Flrw.flrw_H_new_not_old
example : (Flrw.spacetime.IsChronological ∧ Flrw.spacetime.CausalGeneric ∧ Flrw.spacetime.HPTrappingCondition) ∧
  (Flrw.spacetime.TimelikePlateauAverage ∧ Flrw.spacetime.NullHalfLinePlateauAverage) ∧ ¬ Flrw.spacetime.RicciConvergence :=
  Flrw.flrw_H_new_not_old
-- ⟶ Flrw.flrw_sg06_root
example : ¬ Flrw.spacetime.IsCausallyComplete ∧ ∃ (G : ℝ → E4) (D : Set ℝ),
  Flrw.spacetime.IsMaximalSpacetimeGeodesic G D ∧ (∀ t ∈ D, Flrw.spacetime.CCone (G t) (vel G t)) ∧
    ∃ T : ℝ, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  Flrw.flrw_sg06_root
-- ⟶ Flrw.package_strict
example : (∀ S : LorentzSpacetime E4 E4,
    (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧ S.RicciConvergence →
      (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧
        (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage)) ∧
  ∃ S : LorentzSpacetime E4 E4, (S.IsChronological ∧ S.CausalGeneric ∧ S.HPTrappingCondition) ∧
    (S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage) ∧ ¬ S.RicciConvergence :=
  Flrw.package_strict
-- ⟶ Flrw.vacuous_strictness
example : (¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧ ∀ t, Flrw.spacetime.TCone (G t) (vel G t)) ∧
  (¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧ (∀ t, Flrw.spacetime.CCone (G t) (vel G t)) ∧
      ∀ t, Flrw.spacetime.gA G (vel G) (vel G) t = 0) ∧
  (Flrw.spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧ ∀ s ∈ Iio (0 : ℝ),
      Flrw.spacetime.TCone (ctrlG s) (vel ctrlG s) ∧ Flrw.spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1) :=
  Flrw.vacuous_strictness
-- ⟶ Flrw.quarter_control
example : (sphere (1 / 4)).Nonempty ∧ IsCompact (sphere (1 / 4)) ∧
  Flrw.spacetime.IsSpacelikeSubmanifold (sphere (1 / 4)) F2 ∧ ¬ Flrw.spacetime.IsClosedTrappedSurface (sphere (1 / 4)) :=
  Flrw.quarter_control
-- ⟶ Flrw.controlP_scope
example : (PlaneWave.spacetime controlP contDiff_controlP).TimelikePlateauAverage ∧
  (PlaneWave.spacetime controlP contDiff_controlP).NullHalfLinePlateauAverage ∧
  ¬ (PlaneWave.spacetime controlP contDiff_controlP).RicciConvergence ∧
  ¬ (PlaneWave.spacetime controlP contDiff_controlP).CausalGeneric :=
  Flrw.controlP_scope

/-! ## Existing general results used as stated (no new name) -/

-- ⟶ LorentzSpacetime.RicciConvergence.average_and_halfline (any S)
example : ∀ S : LorentzSpacetime E4 E4, S.RicciConvergence →
  S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage :=
  fun S h => LorentzSpacetime.RicciConvergence.average_and_halfline (S := S) h
-- ⟶ LorentzSpacetime.hawking_penrose_halfline_witness (any S)
example : ∀ S : LorentzSpacetime E4 E4, S.IsChronological → S.TimelikePlateauAverage →
  S.NullHalfLinePlateauAverage → S.CausalGeneric → S.HPTrappingCondition →
  ∃ (G : ℝ → E4) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
    (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  fun S h1 h2 h3 h4 h5 => LorentzSpacetime.hawking_penrose_halfline_witness (S := S) h1 h2 h3 h4 h5

-- ⟶ Flrw.sg13_package
example :
    ((Flrw.spacetime.IsChronological ∧ Flrw.spacetime.CausalGeneric ∧
        Flrw.spacetime.HPTrappingCondition) ∧
      (Flrw.spacetime.TimelikePlateauAverage ∧ Flrw.spacetime.NullHalfLinePlateauAverage) ∧
        ¬ Flrw.spacetime.RicciConvergence) ∧
    (Flrw.spacetime.TCone 0 (-ev 0) ∧
      (Flrw.spacetime.met 0).ricci (chartAt E4 (0 : E4) 0) (-ev 0) (-ev 0) = -6) ∧
    Flrw.spacetime.IsClosedTrappedSurface (sphere 1) ∧
    (¬ Flrw.spacetime.IsCausallyComplete ∧ ∃ (G : ℝ → E4) (D : Set ℝ),
      Flrw.spacetime.IsMaximalSpacetimeGeodesic G D ∧
        (∀ t ∈ D, Flrw.spacetime.CCone (G t) (vel G t)) ∧
        ∃ T : ℝ, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t)) ∧
    ((¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧
        ∀ t, Flrw.spacetime.TCone (G t) (vel G t)) ∧
      (¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧
        (∀ t, Flrw.spacetime.CCone (G t) (vel G t)) ∧
          ∀ t, Flrw.spacetime.gA G (vel G) (vel G) t = 0) ∧
      (Flrw.spacetime.IsSpacetimeGeodesic ctrlG (Iio 0) ∧ ∀ s ∈ Iio (0 : ℝ),
        Flrw.spacetime.TCone (ctrlG s) (vel ctrlG s) ∧
          Flrw.spacetime.gA ctrlG (vel ctrlG) (vel ctrlG) s = -1)) ∧
    ((sphere (1 / 4)).Nonempty ∧ IsCompact (sphere (1 / 4)) ∧
      Flrw.spacetime.IsSpacelikeSubmanifold (sphere (1 / 4)) F2 ∧
        ¬ Flrw.spacetime.IsClosedTrappedSurface (sphere (1 / 4))) :=
  Flrw.sg13_package
