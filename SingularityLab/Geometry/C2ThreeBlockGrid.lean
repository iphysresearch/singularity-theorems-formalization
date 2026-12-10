import SingularityLab.Geometry.C2FiniteAtlasSubdivision
import SingularityLab.Geometry.C2PostFocalAssemblyHelpers

/-!
One actual flattened index list for head + two strict atlas
subdivisions. The auxiliary clamping makes functions total on ℕ; every active index is
proved to equal the exact original Fin node/cell. No timelike/Chron conclusion is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

def c2ClampedNode (N k : ℕ) : Fin (N + 1) :=
  ⟨min k N, by have := min_le_right k N; omega⟩

theorem c2ClampedNode_eq {N : ℕ} (j : Fin (N + 1)) : c2ClampedNode N j.val = j := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ j.isLt)

def c2ClampedCell {N : ℕ} (hN : 0 < N) (k : ℕ) : Fin N :=
  ⟨min k (N - 1), by have := min_le_right k (N - 1); omega⟩

theorem c2ClampedCell_eq {N : ℕ} (hN : 0 < N) (j : Fin N) :
    c2ClampedCell hN j.val = j := by
  apply Fin.ext
  exact min_eq_left (by have := j.isLt; omega)

/-- Active cells: 0=head, 1..N₁=first radial block, N₁+1..N₁+N₂=second radial block.
The actual number of cells is N₁+1+N₂, and τ/t₁ appear once each as shared nodes. -/
def c2ThreeBlockTime {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ)
    (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ N₁ + 1 then u (c2ClampedNode N₁ (i - 1))
    else v (c2ClampedNode N₂ (i - (N₁ + 1)))

theorem c2ThreeBlockTime_zero {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) : c2ThreeBlockTime u v 0 = 0 := by
  simp [c2ThreeBlockTime]

theorem c2ThreeBlockTime_first_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (j : Fin (N₁ + 1)) :
    c2ThreeBlockTime u v (j.val + 1) = u j := by
  have hne : j.val + 1 ≠ 0 := by omega
  have hle : j.val + 1 ≤ N₁ + 1 := by omega
  have hsub : j.val + 1 - 1 = j.val := by omega
  simp only [c2ThreeBlockTime, if_neg hne, if_pos hle, hsub, c2ClampedNode_eq]

theorem c2ThreeBlockTime_second_node {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (hjoin : u (Fin.last N₁) = v 0)
    (j : Fin (N₂ + 1)) :
    c2ThreeBlockTime u v (N₁ + 1 + j.val) = v j := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa only [Fin.val_zero, Nat.add_zero, Fin.val_last] using
      (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hjoin
  · have hne : N₁ + 1 + j.val ≠ 0 := by omega
    have hgt : ¬ N₁ + 1 + j.val ≤ N₁ + 1 := by omega
    have hsub : N₁ + 1 + j.val - (N₁ + 1) = j.val := by omega
    simp only [c2ThreeBlockTime, if_neg hne, if_neg hgt, hsub, c2ClampedNode_eq]

theorem c2ThreeBlockTime_first_cell {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (j : Fin N₁) :
    c2ThreeBlockTime u v (j.val + 1) = u j.castSucc ∧
      c2ThreeBlockTime u v (j.val + 2) = u j.succ := by
  exact ⟨c2ThreeBlockTime_first_node u v j.castSucc,
    c2ThreeBlockTime_first_node u v j.succ⟩

theorem c2ThreeBlockTime_second_cell {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (hjoin : u (Fin.last N₁) = v 0) (j : Fin N₂) :
    c2ThreeBlockTime u v (N₁ + 1 + j.val) = v j.castSucc ∧
      c2ThreeBlockTime u v (N₁ + 1 + j.val + 1) = v j.succ := by
  refine ⟨c2ThreeBlockTime_second_node u v hjoin j.castSucc, ?_⟩
  simpa only [Fin.val_succ, Nat.add_assoc] using c2ThreeBlockTime_second_node u v hjoin j.succ

theorem c2ThreeBlockTime_endpoints {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) {τ t₁ b : ℝ}
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁)
    (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b) :
    c2ThreeBlockTime u v 0 = 0 ∧ c2ThreeBlockTime u v 1 = τ ∧
      c2ThreeBlockTime u v (N₁ + 1) = t₁ ∧
      c2ThreeBlockTime u v (N₁ + 1 + N₂) = b := by
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  exact ⟨c2ThreeBlockTime_zero u v, (c2ThreeBlockTime_first_node u v 0).trans hu0,
    (c2ThreeBlockTime_first_node u v (Fin.last N₁)).trans hu1,
    (c2ThreeBlockTime_second_node u v hj (Fin.last N₂)).trans hv1⟩

/-- Every active flattened cell retains strictly positive length. -/
theorem c2ThreeBlockTime_strict_cells {N₁ N₂ : ℕ} (u : Fin (N₁ + 1) → ℝ)
    (v : Fin (N₂ + 1) → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hjoin : u (Fin.last N₁) = v 0) (hhead : 0 < u 0) :
    ∀ i < N₁ + 1 + N₂, c2ThreeBlockTime u v i < c2ThreeBlockTime u v (i + 1) := by
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    rw [c2ThreeBlockTime_zero]
    simpa only [Fin.val_zero, Nat.zero_add] using
      hhead.trans_eq (c2ThreeBlockTime_first_node u v 0).symm
  · by_cases hi₁ : i ≤ N₁
    · let j : Fin N₁ := ⟨i - 1, by omega⟩
      have hij : i = j.val + 1 := by dsimp [j]; omega
      rw [hij, (c2ThreeBlockTime_first_cell u v j).1]
      have hs : j.val + 1 + 1 = j.val + 2 := by omega
      rw [hs, (c2ThreeBlockTime_first_cell u v j).2]
      exact hu j.castSucc_lt_succ
    · let j : Fin N₂ := ⟨i - (N₁ + 1), by omega⟩
      have hij : i = N₁ + 1 + j.val := by dsimp [j]; omega
      rw [hij, (c2ThreeBlockTime_second_cell u v hjoin j).1,
        (c2ThreeBlockTime_second_cell u v hjoin j).2]
      exact hv j.castSucc_lt_succ

variable {E : Type*} [NormedAddCommGroup E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

noncomputable def c2ThreeBlockChart {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (e₀ : OpenPartialHomeomorph X E) (e₁ : Fin N₁ → OpenPartialHomeomorph X E)
    (e₂ : Fin N₂ → OpenPartialHomeomorph X E) (i : ℕ) : OpenPartialHomeomorph X E :=
  if i = 0 then e₀ else if i ≤ N₁ then e₁ (c2ClampedCell hN₁ (i - 1))
    else e₂ (c2ClampedCell hN₂ (i - (N₁ + 1)))

/-- Exact atlas source coverage for the ONE flattened list. The inputs are precisely two
outputs of c2_exists_strict_atlas_subdivision and the actually constructed small head. -/
theorem c2ThreeBlockChart_actual_sources {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {γ : ℝ → X} (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ)
    (hjoin : u (Fin.last N₁) = v 0)
    (e₀ : OpenPartialHomeomorph X E) (e₁ : Fin N₁ → OpenPartialHomeomorph X E)
    (e₂ : Fin N₂ → OpenPartialHomeomorph X E) (he₀ : e₀ ∈ atlas E X)
    (hsrc₀ : ∀ r ∈ Icc 0 (u 0), γ r ∈ e₀.source)
    (hsrc₁ : ∀ j : Fin N₁, e₁ j ∈ atlas E X ∧
      ∀ r ∈ Icc (u j.castSucc) (u j.succ), γ r ∈ (e₁ j).source)
    (hsrc₂ : ∀ j : Fin N₂, e₂ j ∈ atlas E X ∧
      ∀ r ∈ Icc (v j.castSucc) (v j.succ), γ r ∈ (e₂ j).source) :
    ∀ i < N₁ + 1 + N₂,
      c2ThreeBlockChart hN₁ hN₂ e₀ e₁ e₂ i ∈ atlas E X ∧
      ∀ r ∈ Icc (c2ThreeBlockTime u v i) (c2ThreeBlockTime u v (i + 1)),
        γ r ∈ (c2ThreeBlockChart hN₁ hN₂ e₀ e₁ e₂ i).source := by
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    have ht1 : c2ThreeBlockTime u v 1 = u 0 := c2ThreeBlockTime_first_node u v 0
    simpa only [c2ThreeBlockChart, if_pos rfl, c2ThreeBlockTime_zero, ht1] using ⟨he₀, hsrc₀⟩
  · by_cases hi₁ : i ≤ N₁
    · let j : Fin N₁ := ⟨i - 1, by omega⟩
      have hij : i = j.val + 1 := by dsimp [j]; omega
      have he : c2ThreeBlockChart hN₁ hN₂ e₀ e₁ e₂ i = e₁ j := by
        simp only [c2ThreeBlockChart, if_neg hi0, if_pos hi₁]
        congr 1
        apply Fin.ext
        exact min_eq_left (by omega)
      rw [he, hij, (c2ThreeBlockTime_first_cell u v j).1]
      have hs : j.val + 1 + 1 = j.val + 2 := by omega
      rw [hs, (c2ThreeBlockTime_first_cell u v j).2]
      exact hsrc₁ j
    · let j : Fin N₂ := ⟨i - (N₁ + 1), by omega⟩
      have hij : i = N₁ + 1 + j.val := by dsimp [j]; omega
      have he : c2ThreeBlockChart hN₁ hN₂ e₀ e₁ e₂ i = e₂ j := by
        simp only [c2ThreeBlockChart, if_neg hi0, if_neg hi₁]
        congr 1
        apply Fin.ext
        exact min_eq_left (by omega)
      rw [he, hij, (c2ThreeBlockTime_second_cell u v hjoin j).1,
        (c2ThreeBlockTime_second_cell u v hjoin j).2]
      exact hsrc₂ j

end SingularityLab.Geometry
