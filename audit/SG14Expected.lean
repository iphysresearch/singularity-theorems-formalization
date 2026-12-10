import SingularityLab.Geometry.CosmicFlrwControls

/-!
# SG-14: the fixed expected types

Each `example` states the **complete** expected type of an SG-14 target and closes it by bare
application of the production theorem (exact-type check, not a name check): a weakened or added
hypothesis, a changed conclusion or a missing parameter fails to compile.

Checkpoint discipline: these statements were elaborated as `example … : Prop := …` **before** any
proof was written (`scratch/sg14_expected_types.lean`, SG-14 checkpoint C1, commit `4fa03fe`);
this file is the mechanical conversion `example … : T := NAME …` of that list
(`scratch/sg14/gen/gen_expected.py`), followed by the post-checkpoint extras, marked as such.
Inputs about the scale are only `ha : ContDiff ℝ (⊤ : ℕ∞) a` and `hpos : ∀ t, 0 < a t`.
`H`, `Old`, `New` are explicit conjunctions of the unchanged library notions.
-/

set_option maxSynthPendingDepth 2

open SingularityLab.Geometry SingularityLab.Geometry.CosmicFlrw SingularityLab.MatrixODE Set
open Minkowski (E4 ev)
open Flrw (sdot)
open Matrix (transpose)
open scoped Matrix

/-! ### M: model readings -/

-- ⟶ met_g_apply
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ x V W : E4, ((spacetime a ha hpos).met x).g (chartAt E4 x x) V W = g a x V W :=
  met_g_apply ha hpos
-- ⟶ timeAt_eq
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ x : E4, (spacetime a ha hpos).timeAt x = ev 0 :=
  timeAt_eq ha hpos
-- ⟶ isFutureVec_iff
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ x v : E4, (spacetime a ha hpos).IsFutureVec x v ↔ 0 < v 0 :=
  isFutureVec_iff ha hpos

/-! ### K: constructed connection and curvature -/

-- ⟶ fderiv_g_apply
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ∀ z w V W : E4, fderiv ℝ (g a) z w V W = w 0 * (2 * a (z 0) * deriv a (z 0) * sdot V W) :=
  fderiv_g_apply ha
-- ⟶ Γ_eq
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z u v : E4, (metric a ha hpos).Γ z u v = Gam a z u v :=
  Γ_eq ha hpos
-- ⟶ Γ_coord
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z : E4, (metric a ha hpos).Γ z (ev 0) (ev 0) = 0 ∧
      (∀ j : Fin 3, (metric a ha hpos).Γ z (ev 0) (ev j.succ) = (deriv a (z 0) / a (z 0)) • ev j.succ ∧
        (metric a ha hpos).Γ z (ev j.succ) (ev 0) = (deriv a (z 0) / a (z 0)) • ev j.succ) ∧
      ∀ i j : Fin 3, (metric a ha hpos).Γ z (ev i.succ) (ev j.succ) =
        (if i = j then a (z 0) * deriv a (z 0) else 0) • ev 0 :=
  Γ_coord ha hpos
-- ⟶ fderiv_Γ_apply
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z d u v : E4, fderiv ℝ (metric a ha hpos).Γ z d u v = DGam a z d u v :=
  fderiv_Γ_apply ha hpos
-- ⟶ riem_eq
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z u v w : E4, (metric a ha hpos).riem z u v w = Rf a z u v w :=
  riem_eq ha hpos
-- ⟶ ricci_eq
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z V W : E4, (metric a ha hpos).ricci z V W =
      -3 * (deriv (deriv a) (z 0) / a (z 0)) * (V 0 * W 0) +
        (a (z 0) * deriv (deriv a) (z 0) + 2 * deriv a (z 0) ^ 2) * sdot V W :=
  ricci_eq ha hpos
-- ⟶ met_ricci
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ x V W : E4, ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W =
      -3 * (deriv (deriv a) (x 0) / a (x 0)) * (V 0 * W 0) +
        (a (x 0) * deriv (deriv a) (x 0) + 2 * deriv a (x 0) ^ 2) * sdot V W :=
  met_ricci ha hpos
-- ⟶ tidalForm_e0
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ z v w : E4, (metric a ha hpos).tidalForm z (ev 0) v w =
      -(a (z 0) * deriv (deriv a) (z 0)) * sdot v w :=
  tidalForm_e0 ha hpos
-- ⟶ scr_orthonormal
example (a : ℝ → ℝ) (hpos : ∀ t, 0 < a t) :
    ∀ (z : E4) (i j : Fin 3), g a z (scr a z i) (scr a z j) = (if i = j then 1 else 0) ∧
      g a z (ev 0) (scr a z i) = 0 :=
  scr_orthonormal hpos
-- ⟶ tidal_screen
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ (z : E4) (i j : Fin 3),
      (metric a ha hpos).tidalForm z (ev 0) (scr a z i) (scr a z j) = matK a (z 0) i j :=
  tidal_screen ha hpos
-- ⟶ trace_matK
example (a : ℝ → ℝ) :
    ∀ t : ℝ, (matK a t).trace = -3 * (deriv (deriv a) t / a t) :=
  trace_matK

/-! ### L: the comoving lines (actual non-empty complete test family) -/

-- ⟶ hasDerivAt_line
example :
    ∀ (y : Fin 3 → ℝ) (s : ℝ), HasDerivAt (line y) (ev 0) s :=
  hasDerivAt_line
-- ⟶ line_time
example :
    ∀ (y : Fin 3 → ℝ) (s : ℝ), line y s 0 = s :=
  line_time
-- ⟶ line_geodesic
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ y : Fin 3 → ℝ, (spacetime a ha hpos).IsSpacetimeGeodesic (line y) univ :=
  line_geodesic ha hpos
-- ⟶ line_maximal
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ y : Fin 3 → ℝ, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic (line y) univ :=
  line_maximal ha hpos
-- ⟶ line_unit
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ (y : Fin 3 → ℝ) (s : ℝ), (spacetime a ha hpos).TCone (line y s) (vel (line y) s) ∧
      (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s = -1 :=
  line_unit ha hpos
-- ⟶ ricA_line
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ (y : Fin 3 → ℝ) (s : ℝ), (spacetime a ha hpos).ricA (line y) s = -3 * (deriv (deriv a) s / a s) :=
  ricA_line ha hpos
-- ⟶ ricA_line_eq_trace
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ y : Fin 3 → ℝ, (spacetime a ha hpos).ricA (line y) = fun t => (matK a t).trace :=
  ricA_line_eq_trace ha hpos
-- ⟶ exists_complete_unit_timeline
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∃ G : ℝ → E4, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic G univ ∧
      ∀ t, (spacetime a ha hpos).TCone (G t) (vel G t) ∧
        (spacetime a ha hpos).gA G (vel G) (vel G) t = -1 :=
  exists_complete_unit_timeline ha hpos

/-! ### R: matrix route A and the main rigidity -/

-- ⟶ hasMDerivAt_matA
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    ∀ t : ℝ, HasMDerivAt (matA a) (matP a t) t :=
  hasMDerivAt_matA ha
-- ⟶ hasMDerivAt_matP
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ t : ℝ, HasMDerivAt (matP a) (-(matK a t * matA a t)) t :=
  hasMDerivAt_matP ha hpos
-- ⟶ continuous_matK
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    Continuous (matK a) :=
  continuous_matK ha hpos
-- ⟶ matK_symm
example (a : ℝ → ℝ) :
    ∀ t : ℝ, (matK a t)ᵀ = matK a t :=
  matK_symm
-- ⟶ expTensor_symm
example (a : ℝ → ℝ) (hpos : ∀ t, 0 < a t) :
    ∀ t : ℝ, (expTensor (matA a t) (matP a t))ᵀ = expTensor (matA a t) (matP a t) :=
  expTensor_symm hpos
-- ⟶ det_matA
example (a : ℝ → ℝ) :
    ∀ t : ℝ, (matA a t).det = a t ^ 3 :=
  det_matA
-- ⟶ index_nonneg
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ∀ s b : ℝ, s ≤ b → ∀ V V' : ℝ → Fin 3 → ℝ, (∀ t ∈ Icc s b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc s b, ContinuousAt V' t) → V s = 0 → V b = 0 → 0 ≤ indexForm (matK a) V V' s b :=
  index_nonneg ha hpos
-- ⟶ matK_eq_zero_of_avg
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    PlateauAverageNonneg (fun t => (matK a t).trace) → ∀ t, matK a t = 0 :=
  matK_eq_zero_of_avg ha hpos
-- ⟶ deriv2_eq_zero_of_avg
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    PlateauAverageNonneg (fun t => -3 * (deriv (deriv a) t / a t)) → ∀ t, deriv (deriv a) t = 0 :=
  deriv2_eq_zero_of_avg ha hpos
-- ⟶ const_of_deriv2_eq_zero
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    (∀ t, deriv (deriv a) t = 0) → ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c :=
  const_of_deriv2_eq_zero ha hpos
-- ⟶ met_ricci_eq_zero_of_const
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    (∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) →
      ∀ x V W : E4, ((spacetime a ha hpos).met x).ricci (chartAt E4 x x) V W = 0 :=
  met_ricci_eq_zero_of_const ha hpos
-- ⟶ riem_eq_zero_of_const
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    (∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) → ∀ z u v w : E4, (metric a ha hpos).riem z u v w = 0 :=
  riem_eq_zero_of_const ha hpos
-- ⟶ timelikePlateauAverage_iff  (main)
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    (spacetime a ha hpos).TimelikePlateauAverage ↔ ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c :=
  timelikePlateauAverage_iff ha hpos

/-! ### X: exclusion through the original genericity -/

-- ⟶ line_not_generic
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    (∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) → ∀ (y : Fin 3 → ℝ) (s : ℝ),
      ¬ (spacetime a ha hpos).IsGenericAt (line y s) (vel (line y) s) :=
  line_not_generic ha hpos
-- ⟶ not_TPA_and_causalGeneric
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ¬ ((spacetime a ha hpos).TimelikePlateauAverage ∧ (spacetime a ha hpos).CausalGeneric) :=
  not_TPA_and_causalGeneric ha hpos
-- ⟶ no_H_new_not_old
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ¬ (((spacetime a ha hpos).IsChronological ∧ (spacetime a ha hpos).CausalGeneric ∧
        (spacetime a ha hpos).HPTrappingCondition) ∧
      ((spacetime a ha hpos).TimelikePlateauAverage ∧
        (spacetime a ha hpos).NullHalfLinePlateauAverage) ∧
      ¬ (spacetime a ha hpos).RicciConvergence) :=
  no_H_new_not_old ha hpos

/-! ### C: controls -/

-- ⟶ one_g_eq_eta  (a = 1 reads as Minkowski, proved componentwise)
example :
    ∀ z V W : E4, g (fun _ => (1 : ℝ)) z V W = Minkowski.eta V W :=
  one_g_eq_eta
-- ⟶ one_line
example :
    (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).IsMaximalSpacetimeGeodesic
        (line 0) univ ∧
      ∀ s, (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).TCone (line 0 s)
          (vel (line 0) s) ∧
        (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).gA (line 0) (vel (line 0))
          (vel (line 0)) s = -1 :=
  one_line
-- ⟶ one_new
example :
    (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).TimelikePlateauAverage ∧
      (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).NullHalfLinePlateauAverage :=
  one_new
-- ⟶ one_not_causalGeneric
example :
    ¬ (spacetime (fun _ => (1 : ℝ)) contDiff_const fun _ => one_pos).CausalGeneric :=
  one_not_causalGeneric
-- ⟶ exp_ricA_line
example :
    (spacetime Real.exp Real.contDiff_exp Real.exp_pos).ricA (line 0) = fun _ => -3 :=
  exp_ricA_line
-- ⟶ plateauQ_negThree_le
example :
    ∀ t₀ R : ℝ, 0 < R → plateauQ (fun _ => (-3 : ℝ)) t₀ R ≤ -6 * R :=
  plateauQ_negThree_le
-- ⟶ not_plateauAverage_negThree
example :
    ¬ PlateauAverageNonneg fun _ => (-3 : ℝ) :=
  not_plateauAverage_negThree
-- ⟶ exp_not_TPA  (direct: actual complete line + weighted integral)
example :
    ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).TimelikePlateauAverage :=
  exp_not_TPA
-- ⟶ exp_not_const  (the main iff's right side fails for exp)
example :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ t, Real.exp t = c :=
  exp_not_const
-- ⟶ sg13_clock_range
example :
    range Flrw.clock = Iio 0 :=
  sg13_clock_range
-- ⟶ sg13_scope
example :
    range Flrw.clock = Iio 0 ∧
      (¬ ∃ G : ℝ → E4, Flrw.spacetime.IsSpacetimeGeodesic G univ ∧
        ∀ t, Flrw.spacetime.TCone (G t) (vel G t)) ∧
      ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t),
        ∃ G : ℝ → E4, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic G univ ∧
          ∀ t, (spacetime a ha hpos).TCone (G t) (vel G t) :=
  sg13_scope

/-! ### P: summary -/

-- ⟶ sg14_package
example (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hpos : ∀ t, 0 < a t) :
    ((spacetime a ha hpos).TimelikePlateauAverage ↔ ∃ c : ℝ, 0 < c ∧ ∀ t, a t = c) ∧
      ¬ ((spacetime a ha hpos).TimelikePlateauAverage ∧ (spacetime a ha hpos).CausalGeneric) ∧
      ∀ y : Fin 3 → ℝ, (spacetime a ha hpos).IsMaximalSpacetimeGeodesic (line y) univ ∧
        (∀ s, (spacetime a ha hpos).TCone (line y s) (vel (line y) s) ∧
          (spacetime a ha hpos).gA (line y) (vel (line y)) (vel (line y)) s = -1) ∧
        ∀ s, (spacetime a ha hpos).ricA (line y) s = -3 * (deriv (deriv a) s / a s) :=
  sg14_package ha hpos


/-! ### Post-checkpoint extras (not part of the C1 list) -/

-- ⟶ exp_not_TPA_via_iff  (the a = exp failure through the main iff)
example : ¬ (spacetime Real.exp Real.contDiff_exp Real.exp_pos).TimelikePlateauAverage :=
  exp_not_TPA_via_iff
