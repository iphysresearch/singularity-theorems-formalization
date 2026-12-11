import SingularityLab.Geometry.C2TidalScreenLift

/-! The physical screen lift is an injective linear map in an actual
orthonormal screen. The prescribed physical tests truly span six dimensions. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
namespace SingularityLab.Geometry
open Set MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

noncomputable def c2ScreenLiftMap (e : Fin 2 → ℝ → E) :
    (ℝ → Fin 2 → ℝ) →ₗ[ℝ] (ℝ → E) where
  toFun := c2ScreenLift e
  map_add' w z := by
    ext t
    simp [c2ScreenLift, add_smul]
    abel
  map_smul' c w := by
    ext t
    simp [c2ScreenLift, smul_add, smul_smul]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2ScreenLift_component {γ : ℝ → X} {e : Fin 2 → ℝ → E} {t : ℝ}
    (hon : ∀ i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0)
    (w : ℝ → Fin 2 → ℝ) (i : Fin 2) :
    S.gA γ (e i) (c2ScreenLift e w) t = w t i := by
  simp only [gA] at hon
  fin_cases i <;> simp [gA, c2ScreenLift, map_add, map_smul, hon]

theorem c2ScreenLift_injective {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (hon : ∀ t i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0) :
    Function.Injective (c2ScreenLift e) := by
  intro w z h
  ext t i
  have he : S.gA γ (e i) (c2ScreenLift e w) t = S.gA γ (e i) (c2ScreenLift e z) t := by
    unfold gA
    rw [congrFun h t]
  simpa only [c2ScreenLift_component (hon t)] using he

theorem c2ScreenLift_linearIndependent {ι : Type*} {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (hon : ∀ t i j, S.gA γ (e i) (e j) t = if i = j then 1 else 0)
    {φ : ι → ℝ → Fin 2 → ℝ} (hφ : LinearIndependent ℝ φ) :
    LinearIndependent ℝ (fun i => c2ScreenLift e (φ i)) :=
  hφ.map' (c2ScreenLiftMap e) (LinearMap.ker_eq_bot.mpr (c2ScreenLift_injective hon))

end LorentzSpacetimeC2
end SingularityLab.Geometry
