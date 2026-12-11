import SingularityLab.Geometry.RadialWarpNullScreenParallel
import SingularityLab.Geometry.AlongFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry.RadialWarp
open Set
open Minkowski (E4)

variable {a : ℝ → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hlower : ∀ t, 1 ≤ a t)

theorem nullCircleVelocity_eq_pointK (s : ℝ) :
    nullCircleVelocity a ha hlower s =
      nullPointK a (nullTime a ha hlower s) (nullAngle a ha hlower s) := rfl

theorem completeNullCircle_nullFrame :
    (spacetime a ha (nullWarpPositive hlower)).IsNullFrameAlong
      (completeNullCircle a ha hlower) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ := by
  refine ⟨completeNullCircle_isSpacetimeGeodesic ha hlower,
    nullCompanionField_parallel ha hlower, fun i => nullScreenField_parallel ha hlower i,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    exact completeNullCircle_norm ha hlower s
  · intro s _
    unfold LorentzSpacetime.gA
    rw [spacetime_g]
    exact nullPointL_g_self a _ _
  · intro s _
    unfold LorentzSpacetime.gA
    rw [spacetime_g, completeNullCircle_vel, nullCircleVelocity_eq_pointK]
    exact nullPointK_g_l a _ _ (nullWarpPositive hlower _).ne'
  · intro s _ i
    unfold LorentzSpacetime.gA
    rw [spacetime_g, completeNullCircle_vel, nullCircleVelocity_eq_pointK]
    change g a (nullCirclePoint _ _) (nullPointK _ _ _) (nullPointScreen _ _ _) = 0
    rw [g_symm a _]
    exact nullPointScreen_g_k a _ _ i
  · intro s _ i
    unfold LorentzSpacetime.gA
    rw [spacetime_g]
    change g a (nullCirclePoint _ _) (nullPointL _ _ _) (nullPointScreen _ _ _) = 0
    rw [g_symm a _]
    exact nullPointScreen_g_l a _ _ i
  · intro s _ i j
    unfold LorentzSpacetime.gA
    rw [spacetime_g]
    exact nullPointScreen_g a _ _ (nullWarpPositive hlower _).ne' i j

theorem completeNullCircle_tidalA (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).tidalA (completeNullCircle a ha hlower)
      (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := nullPointTidal_eq a ha (nullWarpPositive hlower)
    (nullTime a ha hlower s) (nullAngle a ha hlower s)
  convert h using 1
  ext i j
  simp only [LorentzSpacetime.tidalA, LorentzSpacetime.gA, LorentzSpacetime.riemA,
    spacetime_met, chartAt_apply, completeNullCircle_val, completeNullCircle_vel,
    nullCircleVelocity_eq_pointK, nullScreenField, nullCircleCoords, nullPointTidal] <;> rfl

theorem completeNullCircle_ricA_trace (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).ricA (completeNullCircle a ha hlower) s =
      ((spacetime a ha (nullWarpPositive hlower)).tidalA (completeNullCircle a ha hlower)
        (nullScreenField a ha hlower) s).trace := by
  symm
  exact (spacetime a ha (nullWarpPositive hlower)).tidalA_trace_null
    (completeNullCircle_nullFrame ha hlower) (by simpa using Minkowski.finrank_E4) (mem_univ s)

theorem c2_completeNullCircle_nullFrame :
    (spacetime a ha (nullWarpPositive hlower)).toC2.IsNullFrameAlong
      (completeNullCircle a ha hlower) (nullCompanionField a ha hlower)
      (nullScreenField a ha hlower) univ :=
  ((spacetime a ha (nullWarpPositive hlower)).toC2_nullFrame_iff _ _ _ _).mpr
    (completeNullCircle_nullFrame ha hlower)

theorem c2_completeNullCircle_tidalA (s : ℝ) :
    (spacetime a ha (nullWarpPositive hlower)).toC2.tidalA (completeNullCircle a ha hlower)
      (nullScreenField a ha hlower) s =
      nullPointTidalScalar a (nullTime a ha hlower s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  completeNullCircle_tidalA ha hlower s

end SingularityLab.Geometry.RadialWarp
