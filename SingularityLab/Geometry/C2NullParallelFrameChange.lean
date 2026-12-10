import SingularityLab.Geometry.C2AlongFrame

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FormAlg

/-- Old basis vectors index rows, new basis vectors index columns. -/
theorem screenOverlap_transpose_mul
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hs : IsSymmForm b) (k l : E) (e f : Fin 2 → E)
    (hk : b k k = 0) (hl : b l l = 0) (hkl : b k l = -1)
    (hke : ∀ i, b k (e i) = 0) (hle : ∀ i, b l (e i) = 0)
    (hee : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hkf : ∀ j, b k (f j) = 0)
    (hff : ∀ i j, b (f i) (f j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = 4) :
    (Matrix.of fun i j => b (e i) (f j))ᵀ *
      Matrix.of (fun i j => b (e i) (f j)) = 1 := by
  ext i j
  have hexp := null_expand hs hk hl hkl hke hle hee hdim (hkf i)
  have hon := hff i j
  rw [hexp] at hon
  simp only [map_add, map_smul, map_sum, _root_.add_apply, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, hkf j, mul_zero, zero_add] at hon
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  exact hon

end FormAlg

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Actual pairing at the fixed legal anchor; this is a constant matrix. -/
def nullFrameOverlap (γ : ℝ → X) (e f : Fin 2 → ℝ → E) (t₀ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := fun i j => S.gA γ (e i) (f j) t₀

/-- Actual tangential coefficient at the same anchor; constant for full-parallel lifts. -/
def nullFrameTangential (γ : ℝ → X) (l : ℝ → E) (f : Fin 2 → ℝ → E) (t₀ : ℝ) :
    Fin 2 → ℝ := fun j => -S.gA γ l (f j) t₀

variable {S} {γ : ℝ → X} {D : Set ℝ} {l l' : ℝ → E}
variable {e f : Fin 2 → ℝ → E} {t₀ : ℝ}

theorem nullFrameOverlap_pairing_const (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (ht₀ : t₀ ∈ D) {t : ℝ} (ht : t ∈ D)
    (i j : Fin 2) :
    S.gA γ (e i) (f j) t = S.nullFrameOverlap γ e f t₀ i j :=
  IsParallelAlong.gA_const S hF.geod (hF.parallel i) (hF'.parallel j) ht ht₀

theorem nullFrameTangential_pairing_const (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (ht₀ : t₀ ∈ D) {t : ℝ} (ht : t ∈ D)
    (j : Fin 2) :
    -S.gA γ l (f j) t = S.nullFrameTangential γ l f t₀ j := by
  change -S.gA γ l (f j) t = -S.gA γ l (f j) t₀
  rw [IsParallelAlong.gA_const S hF.geod hF.parallel_l (hF'.parallel j) ht ht₀]

/-- Actual preferred-chart vector equality at every legal parameter, not just a quotient class. -/
theorem nullFrame_expand_const (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) {t : ℝ} (ht : t ∈ D) (j : Fin 2) :
    f j t = ∑ i, S.nullFrameOverlap γ e f t₀ i j • e i t +
      S.nullFrameTangential γ l f t₀ j • vel γ t := by
  have hexp : f j t = -S.gA γ l (f j) t • vel γ t +
      ∑ i, S.gA γ (e i) (f j) t • e i t :=
    FormAlg.null_expand ((S.met (γ t)).isSymmForm_g (S.met_mem_U (γ t)))
      (hF.null t ht) (hF.null_l t ht) (hF.cross t ht) (hF.perp_k t ht)
      (hF.perp_l t ht) (hF.orthonormal t ht) hdim (hF'.perp_k t ht j)
  have hO : ∀ i, S.gA γ (e i) (f j) t = S.nullFrameOverlap γ e f t₀ i j :=
    fun i => nullFrameOverlap_pairing_const hF hF' ht₀ ht i j
  have hη := nullFrameTangential_pairing_const hF hF' ht₀ ht j
  rw [hη] at hexp
  simp_rw [hO] at hexp
  exact hexp.trans (add_comm _ _)

theorem nullFrameOverlap_transpose_mul (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) :
    (S.nullFrameOverlap γ e f t₀)ᵀ * S.nullFrameOverlap γ e f t₀ = 1 :=
  FormAlg.screenOverlap_transpose_mul ((S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)))
    ((S.met (γ t₀)).isSymmForm_g (S.met_mem_U (γ t₀)))
    (vel γ t₀) (l t₀) (fun i => e i t₀) (fun i => f i t₀)
    (hF.null t₀ ht₀) (hF.null_l t₀ ht₀) (hF.cross t₀ ht₀)
    (hF.perp_k t₀ ht₀) (hF.perp_l t₀ ht₀) (hF.orthonormal t₀ ht₀)
    (hF'.perp_k t₀ ht₀) (hF'.orthonormal t₀ ht₀) hdim

theorem nullFrameOverlap_mul_transpose (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) :
    S.nullFrameOverlap γ e f t₀ * (S.nullFrameOverlap γ e f t₀)ᵀ = 1 := by
  exact (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) ℝ rfl).mp
    (nullFrameOverlap_transpose_mul hF hF' hdim ht₀)

/-- Bounded full-parallel frame comparison, retaining gamma/D/t0 and actual fields. -/
theorem nullFrame_const_orthogonal_change (hF : S.IsNullFrameAlong γ l e D)
    (hF' : S.IsNullFrameAlong γ l' f D) (hdim : Module.finrank ℝ E = 4)
    (ht₀ : t₀ ∈ D) :
    ((S.nullFrameOverlap γ e f t₀)ᵀ * S.nullFrameOverlap γ e f t₀ = 1) ∧
    (S.nullFrameOverlap γ e f t₀ * (S.nullFrameOverlap γ e f t₀)ᵀ = 1) ∧
    (∀ t ∈ D, ∀ j, f j t = ∑ i, S.nullFrameOverlap γ e f t₀ i j • e i t +
      S.nullFrameTangential γ l f t₀ j • vel γ t) :=
  ⟨nullFrameOverlap_transpose_mul hF hF' hdim ht₀,
    nullFrameOverlap_mul_transpose hF hF' hdim ht₀,
    fun _ ht j => nullFrame_expand_const hF hF' hdim ht₀ ht j⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
