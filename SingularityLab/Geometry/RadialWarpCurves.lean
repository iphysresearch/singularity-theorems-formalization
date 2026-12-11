import SingularityLab.Geometry.RadialWarpConnection
import SingularityLab.Geometry.RadialWarpSpacetime
import SingularityLab.Geometry.P07PlusSpec

/-! Actual complete future unit timelike radial geodesics in the SAME radial
background spacetime. These are background controls, not witnesses for the
later perturbed/gated G2 spacetime. Their full affine domain is proved here. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

theorem radiusSquare_smul (c : ℝ) (z : E4) : radiusSquare (c • z) = c ^ 2 * radiusSquare z := by
  simp [radiusSquare, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

noncomputable def radialCurveCoords (y : Carrier) (t : ℝ) : E4 := Real.exp t • (y : E4)
theorem radialCurveCoords_mem_domain (y : Carrier) (t : ℝ) : radialCurveCoords y t ∈ domain := by
  change 0 < radiusSquare (Real.exp t • (y : E4))
  rw [radiusSquare_smul]
  exact mul_pos (pow_pos (Real.exp_pos t) 2) y.property
noncomputable def radialCurve (y : Carrier) (t : ℝ) : Carrier :=
  ⟨radialCurveCoords y t, radialCurveCoords_mem_domain y t⟩
theorem radialCurve_val (y : Carrier) (t : ℝ) : (radialCurve y t : E4) = radialCurveCoords y t := rfl
theorem radialCurve_zero (y : Carrier) : radialCurve y 0 = y := by
  apply Subtype.ext
  simp [radialCurve_val, radialCurveCoords]
theorem radialCurveCoords_hasDerivAt (y : Carrier) (t : ℝ) :
    HasDerivAt (radialCurveCoords y) (radialCurveCoords y t) t := by
  unfold radialCurveCoords
  convert (Real.hasDerivAt_exp t).smul_const (y : E4) using 1 <;> first | rfl | simp
theorem radialCurveCoords_deriv (y : Carrier) (t : ℝ) :
    deriv (radialCurveCoords y) t = radialCurveCoords y t := (radialCurveCoords_hasDerivAt y t).deriv

theorem spacetime_metric (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (e : OpenPartialHomeomorph Carrier E4) (he : e ∈ atlas E4 Carrier) :
    (spacetime a ha hpos).metric e he = metric a ha hpos := rfl
theorem spacetime_met (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (x : Carrier) :
    (spacetime a ha hpos).met x = metric a ha hpos := rfl

theorem spacetime_geodesic_iff (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) {G : ℝ → Carrier} {I : Set ℝ} :
    (spacetime a ha hpos).IsSpacetimeGeodesic G I ↔
      (metric a ha hpos).IsGeodesic (fun s => (G s : E4)) I := by
  constructor
  · intro h
    simpa only [spacetime_metric, chart_apply] using
      (LorentzSpacetime.IsSpacetimeGeodesic.chart (spacetime a ha hpos) h chart_mem_atlas
        h.1 h.2.1 h.2.2.1 subset_rfl (fun _ _ => by rw [chart_source]; exact mem_univ _))
  · intro h
    refine ⟨h.isOpen, h.isPreconnected, h.nonempty, fun t ht =>
      ⟨chart, chart_mem_atlas, I, ht, subset_rfl, ?_, ?_⟩⟩
    · intro s _
      rw [chart_source]
      exact mem_univ _
    · simpa only [spacetime_metric, chart_apply] using h

theorem spacetime_vel (G : ℝ → Carrier) (s : ℝ) :
    vel (E := E4) G s = deriv (fun u => (G u : E4)) s := rfl

theorem isGeodesic_radialCurveCoords (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) :
    (metric a ha hpos).IsGeodesic (radialCurveCoords y) univ := by
  have he : deriv (radialCurveCoords y) = radialCurveCoords y := funext (radialCurveCoords_deriv y)
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun t _ => radialCurveCoords_mem_domain y t,
    fun t _ => by rw [he]; exact radialCurveCoords_hasDerivAt y t, fun t _ => ?_⟩
  rw [he, Γ_radial_self ha hpos (radialCurveCoords_mem_domain y t), neg_neg]
  exact radialCurveCoords_hasDerivAt y t

theorem isSpacetimeGeodesic_radialCurve (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) :
    (spacetime a ha hpos).IsSpacetimeGeodesic (radialCurve y) univ :=
  (spacetime_geodesic_iff a ha hpos).mpr (isGeodesic_radialCurveCoords a ha hpos y)
theorem isMaximal_radialCurve (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) :
    (spacetime a ha hpos).IsMaximalSpacetimeGeodesic (radialCurve y) univ :=
  ⟨isSpacetimeGeodesic_radialCurve a ha hpos y, fun _ _ _ _ _ => subset_univ _⟩

theorem radialCurve_vel (y : Carrier) (t : ℝ) :
    vel (E := E4) (radialCurve y) t = (radialCurve y t : E4) := by
  rw [spacetime_vel]
  exact radialCurveCoords_deriv y t
theorem radialCurve_unit (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) (t : ℝ) :
    (spacetime a ha hpos).gA (radialCurve y) (vel (E := E4) (radialCurve y))
      (vel (E := E4) (radialCurve y)) t = -1 := by
  unfold LorentzSpacetime.gA
  rw [spacetime_g, radialCurve_vel]
  exact g_time_time a _ (radialCurveCoords_mem_domain y t)
theorem radialCurve_tCone (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) (t : ℝ) :
    (spacetime a ha hpos).TCone (radialCurve y t) (vel (E := E4) (radialCurve y) t) := by
  constructor
  · change (spacetime a ha hpos).gA (radialCurve y) (vel (E := E4) (radialCurve y))
      (vel (E := E4) (radialCurve y)) t < 0
    rw [radialCurve_unit a ha hpos y t]
    norm_num
  · unfold LorentzSpacetime.IsFutureVec
    rw [spacetime_g, spacetime_timeAt, radialCurve_vel]
    change g a (radialCurveCoords y t) (timeVector (radialCurveCoords y t))
      (timeVector (radialCurveCoords y t)) < 0
    rw [g_time_time a _ (radialCurveCoords_mem_domain y t)]
    norm_num

theorem completeTimelikeLine_radialCurve (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) (y : Carrier) :
    P07PlusSpec.IsCompleteTimelikeLine (spacetime a ha hpos) (radialCurve y) :=
  ⟨isSpacetimeGeodesic_radialCurve a ha hpos y, radialCurve_tCone a ha hpos y⟩
theorem spacetime_nonemptyTimelike (a : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hpos : ∀ t, 0 < a t) : P07PlusSpec.P07PlusNonemptyTimelike (spacetime a ha hpos) :=
  ⟨radialCurve point, completeTimelikeLine_radialCurve a ha hpos point⟩

end SingularityLab.Geometry.RadialWarp
