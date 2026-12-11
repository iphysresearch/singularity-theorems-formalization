import SingularityLab.Geometry.C2ThreeBlockRaw
import SingularityLab.Geometry.C2SurfacePrimitive

/-!
Actual global SG39 coefficient/primitive restricted to every
cell of the constructed single flattened grid. Cell coefficient and primitive-difference
facts are CONCLUSIONS, not uninstantiated providers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

theorem c2_nat_strict_grid_bounds {N : ℕ} {T : ℕ → ℝ}
    (hstep : ∀ i < N, T i < T (i + 1)) :
    ∀ i ≤ N, T 0 ≤ T i ∧ T i ≤ T N := by
  let t : Fin (N + 1) → ℝ := fun i => T i.val
  have ht : StrictMono t := Fin.strictMono_iff_lt_succ.2 (fun i => hstep i.val i.isLt)
  intro i hi
  let j : Fin (N + 1) := ⟨i, by omega⟩
  exact ⟨ht.monotone (show (0 : Fin (N + 1)) ≤ j from bot_le), ht.monotone (Fin.le_last j)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Restrict the actual branch coefficient identities and the ONE global primitive to all
active cells. Boundary coefficient values may differ; only open-cell identities are used. -/
theorem c2_three_block_profile_restrict (S : LorentzSpacetimeC2 E X)
    (H R₁ R₂ : ℝ → ℝ → X) {N₁ N₂ : ℕ}
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ)
    (hu : StrictMono u) (hv : StrictMono v) {τ t₁ b avg : ℝ}
    (hτ : 0 < τ) (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b)
    {Q ν : ℝ → ℝ}
    (hQH : ∀ t ∈ Ioo 0 τ, Q t = famSecond S H t)
    (hQ₁ : ∀ t ∈ Ioo τ t₁, Q t = famSecond S R₁ t)
    (hQ₂ : ∀ t ∈ Ioo t₁ b, Q t = famSecond S R₂ t)
    (hν : ∀ a ∈ Icc 0 b, ∀ t ∈ Icc a b, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)) :
    let T := c2ThreeBlockTime u v
    ∀ i < N₁ + 1 + N₂,
      (∀ t ∈ Ioo (T i) (T (i + 1)), Q t = famSecond S (c2ThreeBlockRaw H R₁ R₂ N₁ i) t) ∧
      (∀ t ∈ Icc (T i) (T (i + 1)),
        ν t = ν (T i) + 1 / 4 * ∫ x in (T i)..t, (Q x - avg)) := by
  dsimp only
  let T := c2ThreeBlockTime u v
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  have hstep : ∀ i < N₁ + 1 + N₂, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells u v hu hv hj (by rw [hu0]; exact hτ)
  have hend := c2ThreeBlockTime_endpoints u v hu0 hu1 hv0 hv1
  have hub : ∀ j : Fin (N₁ + 1), τ ≤ u j ∧ u j ≤ t₁ := by
    intro j
    exact ⟨by simpa only [hu0] using hu.monotone (show (0 : Fin (N₁ + 1)) ≤ j from bot_le),
      by simpa only [hu1] using hu.monotone (Fin.le_last j)⟩
  have hvb : ∀ j : Fin (N₂ + 1), t₁ ≤ v j ∧ v j ≤ b := by
    intro j
    exact ⟨by simpa only [hv0] using hv.monotone (show (0 : Fin (N₂ + 1)) ≤ j from bot_le),
      by simpa only [hv1] using hv.monotone (Fin.le_last j)⟩
  intro i hi
  constructor
  · intro t ht
    by_cases hi0 : i = 0
    · subst i
      have ht' : t ∈ Ioo 0 τ := by simpa only [T, hend.1, hend.2.1] using ht
      simpa [c2ThreeBlockRaw] using hQH t ht'
    · by_cases hi₁ : i ≤ N₁
      · let j : Fin N₁ := ⟨i - 1, by omega⟩
        have hij : i = j.val + 1 := by dsimp [j]; omega
        have hl : T i = u j.castSucc := by rw [hij]; exact (c2ThreeBlockTime_first_cell u v j).1
        have hr : T (i + 1) = u j.succ := by
          rw [hij]
          exact (c2ThreeBlockTime_first_cell u v j).2
        have ht' : t ∈ Ioo τ t₁ := by
          constructor
          · exact (hub j.castSucc).1.trans_lt (by rw [← hl]; exact ht.1)
          · exact (show t < u j.succ by rw [← hr]; exact ht.2).trans_le (hub j.succ).2
        simpa only [c2ThreeBlockRaw, if_neg hi0, if_pos hi₁] using hQ₁ t ht'
      · let j : Fin N₂ := ⟨i - (N₁ + 1), by omega⟩
        have hij : i = N₁ + 1 + j.val := by dsimp [j]; omega
        have hl : T i = v j.castSucc := by rw [hij]; exact (c2ThreeBlockTime_second_cell u v hj j).1
        have hr : T (i + 1) = v j.succ := by
          rw [hij]
          exact (c2ThreeBlockTime_second_cell u v hj j).2
        have ht' : t ∈ Ioo t₁ b := by
          constructor
          · exact (hvb j.castSucc).1.trans_lt (by rw [← hl]; exact ht.1)
          · exact (show t < v j.succ by rw [← hr]; exact ht.2).trans_le (hvb j.succ).2
        simpa only [c2ThreeBlockRaw, if_neg hi0, if_neg hi₁] using hQ₂ t ht'
  · intro t ht
    have hleft : 0 ≤ T i ∧ T i ≤ b := by
      simpa only [T, hend.1, hend.2.2.2] using c2_nat_strict_grid_bounds hstep i hi.le
    have hright : T (i + 1) ≤ b := by
      simpa only [T, hend.2.2.2] using (c2_nat_strict_grid_bounds hstep (i + 1) (by omega)).2
    exact hν (T i) hleft t ⟨ht.1, ht.2.trans hright⟩

/-- Genuine SG39 negative-index data construct the global ν and ALL cell-local scalar
inputs needed by head/radial constructors, on the actual flattened strict grid. -/
theorem c2_surface_three_block_primitive (S : LorentzSpacetimeC2 E X)
    {d N₁ N₂ : ℕ} (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0)
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ)
    (hu : StrictMono u) (hv : StrictMono v)
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b) :
    let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
    let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
    let T := c2ThreeBlockTime u v
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S (normalGeo S σ ell u₀) V₁) (radialFam S (normalGeo S σ ell u₀) V₂) N₁
    ∃ ν : ℝ → ℝ, avg < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
      (∀ t : ℝ, ν t = 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)) ∧
      ∀ i < N₁ + 1 + N₂,
        (∀ t ∈ Ioo (T i) (T (i + 1)), Q t = famSecond S (R i) t) ∧
        ∀ t ∈ Icc (T i) (T (i + 1)),
          ν t = ν (T i) + 1 / 4 * ∫ x in (T i)..t, (Q x - avg) := by
  obtain ⟨-, hQH, hQ₁, hQ₂, ν, hνformula, havg, hν0, hνb, hνc, hνsub⟩ :=
    c2_surface_negative_coefficient_primitive S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc hSI
  refine ⟨ν, havg, hν0, hνb, hνc, hνformula, ?_⟩
  exact c2_three_block_profile_restrict S
    (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S (normalGeo S σ ell u₀) V₁) (radialFam S (normalGeo S σ ell u₀) V₂)
    u v hu hv hτ hu0 hu1 hv0 hv1 hQH hQ₁ hQ₂ hνsub

end SingularityLab.Geometry
