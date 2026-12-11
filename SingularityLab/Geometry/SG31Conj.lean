import SingularityLab.Geometry.SG31Spec
import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.Geometry.C2NullScreen

/-!
# SG-31 §2: degenerate point-source tensors give actual conjugate pairs

`conjugate_of_det_zero_along` (timelike) and `conjugate_of_det_zero_null_along` (null screen)
along an actual `C²` space-time geodesic, from the actual Jacobi columns `J_j` with `J_j(a) = 0`,
`D_tJ_j(a) = e_j(a)` and `det A(b) = 0`: the kernel vector `c ≠ 0` gives `J₀ = Σ c_j J_j`, whose
initial covariant derivative `Σ c_j e_j(a)` is non-zero; in the null case `J₀(b)` lies in `ℝγ'(b)`
and the tangential Jacobi field `(β/(b−a))(t−a)γ'` is subtracted, so the conjugate field has
`D_tJ(a) = Σ c_j e_j(a) − μγ'(a)`, with screen components `c` (never of the form `fγ'`).
`tangentJacobiNoConj`: a Jacobi field vanishing at `a` with tangent initial derivative is the
tangent field, hence never vanishes again on a non-degenerate geodesic.  Closes `DetZeroConjTimelike`,
`DetZeroConjNull`, `TangentJacobiNoConj`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- `Σ c_j e_j(a) ≠ 0` for `c ≠ 0` (orthonormality of the frame at `a`). -/
theorem frame_comb_ne_zero {γ : ℝ → X} {e : Fin d → ℝ → E} {a : ℝ}
    (hon : ∀ i j, S.gA γ (e i) (e j) a = if i = j then 1 else 0) {c : Fin d → ℝ} (hc : c ≠ 0) :
    ∑ j, c j • e j a ≠ 0 := by
  intro h0
  apply hc
  ext i
  have := congrArg ((S.met (γ a)).g (chartAt E (γ a) (γ a)) (e i a)) h0
  have hon' := hon i
  simp only [gA] at hon'
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, hon', mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  exact this

/-- **Degenerate point-source tensor ⇒ conjugate point** (timelike branch, actual `C²`). -/
theorem conjugate_of_det_zero_along {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hdet : (S.jacobiMatA γ e J b).det = 0) : S.IsConjugateAlong γ I a b := by
  have hγ := hF.geod
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  refine ⟨hγ, ha, hb, hab, fun τ => ∑ j, c j • J j τ, hJs, by simp [hJa], ?_, ?_⟩
  · rw [hDs a ha]
    simp only [hDJa]
    exact S.frame_comb_ne_zero (hF.orthonormal a ha) hc
  · have hperp : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) b = 0 :=
      (IsJacobiAlong.perp S hγ hJs ha (by simp [gA, hJa]) (by
        rw [show S.gA γ (vel γ) (S.covDA γ fun τ => ∑ j, c j • J j τ) a =
          ∑ j, c j * S.gA γ (vel γ) (e j) a by simp [gA, hDs a ha, hDJa, map_sum]]
        simp [hF.perp a ha]) hb).1
    simp only [gA] at hperp
    show ∑ j, c j • J j b = 0
    have hon := hF.orthonormal b hb
    have hun := hF.unit b hb
    have hpe := hF.perp b hb
    simp only [gA] at hon hun hpe
    rw [FormAlg.timelike_expand ((S.met (γ b)).isSymmForm_g (S.met_mem_U (γ b))) hun hpe hon
      hdim hperp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
    have h2 : (S.met (γ b)).g (chartAt E (γ b) (γ b)) (e i b) (∑ j, c j • J j b) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2, zero_smul]

/-- **Degenerate point-source screen tensor ⇒ conjugate point with a screen-nontrivial field**
(null branch, actual `C²`): the tangential Jacobi field is subtracted; the screen components of
the initial covariant derivative of the conjugate field are the kernel vector `c ≠ 0`. -/
theorem conjugate_of_det_zero_null_along {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
    {I : Set ℝ} (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hJ : ∀ j, S.IsJacobiAlong γ (J j) I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hJa : ∀ j, J j a = 0) (hDJa : ∀ j, S.covDA γ (J j) a = e j a)
    (hdet : (S.jacobiMatA γ e J b).det = 0) :
    ∃ J' : ℝ → E, S.IsJacobiAlong γ J' I ∧ J' a = 0 ∧ J' b = 0 ∧ S.covDA γ J' a ≠ 0 ∧
      (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧ ∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a := by
  have hγ := hF.geod
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨hJs, hDs⟩ := IsJacobiAlong.sum S hγ Finset.univ c fun j _ => hJ j
  set J₀ : ℝ → E := fun τ => ∑ j, c j • J j τ
  have hperp : S.gA γ (vel γ) J₀ b = 0 :=
    (IsJacobiAlong.perp S hγ hJs ha (by simp [J₀, gA, hJa]) (by
      rw [show S.gA γ (vel γ) (S.covDA γ J₀) a = ∑ j, c j * S.gA γ (vel γ) (e j) a by
        simp [J₀, gA, hDs a ha, hDJa, map_sum]]
      simp [hF.perp_k a ha]) hb).1
  have hon := hF.orthonormal b hb
  have hnull := hF.null b hb
  have hll := hF.null_l b hb
  have hkl := hF.cross b hb
  have hke := hF.perp_k b hb
  have hle := hF.perp_l b hb
  simp only [gA] at hperp hon hnull hll hkl hke hle
  have hscreen : ∀ i, (S.met (γ b)).g (chartAt E (γ b) (γ b)) (e i b) (J₀ b) = 0 := fun i => by
    have h1 := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, jacobiMatA, gA, Pi.zero_apply] at h1
    simp only [J₀, map_sum, map_smul, smul_eq_mul]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  set β := -(S.met (γ b)).g (chartAt E (γ b) (γ b)) (l b) (J₀ b)
  have hJb : J₀ b = β • vel γ b := by
    rw [FormAlg.null_expand ((S.met (γ b)).isSymmForm_g (S.met_mem_U (γ b))) hnull hll hkl hke
      hle hon hdim hperp, Finset.sum_eq_zero (fun i _ => by rw [hscreen i, zero_smul]), add_zero]
  -- subtract the tangential Jacobi field `μ (t − a) γ'`
  set μ := β / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  obtain ⟨hT, hDT⟩ := S.tangent_jacobi hγ μ a
  obtain ⟨hJt, hDt⟩ := IsJacobiAlong.sum S hγ (Finset.univ : Finset (Fin 2)) ![1, -1]
    (J := ![J₀, fun t => (μ * (t - a)) • vel γ t]) (by
      intro j _; fin_cases j
      · exact hJs
      · exact hT)
  set J' : ℝ → E := fun τ => ∑ j : Fin 2, ![(1 : ℝ), -1] j •
    (![J₀, fun t => (μ * (t - a)) • vel γ t] : Fin 2 → ℝ → E) j τ
  have hJ'a : J' a = 0 := by simp [J', J₀, hJa]
  have hJ'b : J' b = 0 := by
    simp only [J', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_one_smul]
    rw [hJb, ← sub_eq_add_neg, ← sub_smul]
    have : β - μ * (b - a) = 0 := by simp only [μ]; rw [div_mul_cancel₀ β hba, sub_self]

    rw [this, zero_smul]
  have hcov : S.covDA γ J' a = ∑ j, c j • e j a - μ • vel γ a := by
    rw [hDt a ha]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
      neg_one_smul, hDT a ha, hDs a ha, hDJa]
    rw [← sub_eq_add_neg]
  have hscr : ∀ i, S.gA γ (e i) (S.covDA γ J') a = c i := by
    intro i
    have hon' := hF.orthonormal a ha i
    have hke' := hF.perp_k a ha i
    simp only [gA] at hon' hke' ⊢
    rw [(S.met (γ a)).symm (S.met_mem_U (γ a))] at hke'
    rw [hcov]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, hon', mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hke', sub_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hne : S.covDA γ J' a ≠ 0 := by
    intro h0
    apply hi₀
    rw [← hscr i₀]
    simp only [gA, h0, map_zero]
  refine ⟨J', hJt, hJ'a, hJ'b, hne, ⟨i₀, by rw [hscr i₀]; exact hi₀⟩, fun ν hν => ?_⟩
  apply hi₀
  have := hscr i₀
  have hke' := hF.perp_k a ha i₀
  simp only [gA] at hke' this
  rw [hν] at this
  rw [(S.met (γ a)).symm (S.met_mem_U (γ a))] at hke'
  simp only [map_smul, smul_eq_mul, hke', mul_zero] at this
  exact this.symm

/-- `DetZeroConjTimelike`. -/
theorem detZeroConjTimelike : DetZeroConjTimelike S :=
  fun _ hdim _ _ _ _ _ _ hF hJ ha hb hab hJa hDJa hdet =>
    S.conjugate_of_det_zero_along hF hdim hJ ha hb hab hJa hDJa hdet

/-- `DetZeroConjNull`. -/
theorem detZeroConjNull : DetZeroConjNull S := by
  intro d hdim γ I l e J a b hF hJ ha hb hab hJa hDJa hdet
  obtain ⟨J', hJ', hJ'a, hJ'b, hne, hscr, htan⟩ :=
    S.conjugate_of_det_zero_null_along hF hdim hJ ha hb hab hJa hDJa hdet
  exact ⟨⟨hF.geod, ha, hb, hab, J', hJ', hJ'a, hne, hJ'b⟩, J', hJ', hJ'a, hJ'b, hscr, htan⟩

/-- `TangentJacobiNoConj`: a Jacobi field with `J(a) = 0`, `D_tJ(a) = μγ'(a)` is `μ(t−a)γ'`. -/
theorem tangentJacobiNoConj : TangentJacobiNoConj S := by
  intro γ I J a b μ hγ ha hb hab hvb hJ hJa hJb hDJ
  obtain ⟨hT, hDT⟩ := S.tangent_jacobi hγ μ a
  have hEq := IsJacobiAlong.eqOn₂ S hγ hγ.1 hγ.2.1 subset_rfl hJ hT ha
    (by rw [hJa]; simp) (by rw [hDJ, hDT a ha])
  have hb' := hEq hb
  have hμ : μ = 0 := by
    have h := hb'.1
    rw [hJb] at h
    have h' : (μ * (b - a)) • vel (E := E) γ b = 0 := h.symm
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact (mul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hab.ne')
    · exact absurd h0 hvb
  refine ⟨hμ, fun t ht => ?_⟩
  have ht' := hEq ht
  rw [ht'.1, ht'.2, hDT t ht, hμ]
  simp

end LorentzSpacetimeC2

end SingularityLab.Geometry
