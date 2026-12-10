import SingularityLab.Geometry.SG30Roots
import SingularityLab.Geometry.SG30Scale
import SingularityLab.Geometry.SG29RStrong

/-!
# SG-30 §1, §6, §7: the full-speed constructive root, the maximality exclusion, the same-`Γ` root

* `causalConjugateLongerIn`: an arbitrary nonzero future causal actual affine segment has constant
  actual norm `q ≤ 0` (conservation).  `q = 0`: the null root.  `q < 0`: with `μ = √(−q)` the actual
  curve `γ̂(s) = γ(s/μ)` is a unit future timelike actual geodesic on the rescaled domain, the actual
  conjugate pair moves to `(μt₀, μt₁)` through the new positive-multiple bridge, the unit root gives an
  actual competitor `d̂` on `[μa, μb]`, and `d(t) = d̂(μt)` is transported back (finite piecewise
  timelike structure by induction on the actual pieces, original endpoints, `C`-containment, invariant
  actual length).  No maximality is assumed.
* `maximalCausalNoInteriorConjugate`: the actual competitor of the constructive root is fed into the
  original `LengthMaxIn` quantifier.
* `spliceNoInteriorConjugate`: the SG-29R strong root's same `Γ`, `J`, `a`, `T` and its
  `CCPiece`/`LengthMaxIn` are fed into the exclusion root.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG29RSpec SG30Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- the actual finite piecewise future timelike structure under `t ↦ μ t`, `μ > 0`. -/
theorem pwTL_comp_mul {S : LorentzSpacetimeC2 E X} {c : ℝ → X} {u v μ : ℝ} (hμ : 0 < μ)
    (h : S.IsPWFutureTimelikeC2 c u v) :
    S.IsPWFutureTimelikeC2 (fun t => c (μ * t)) (u / μ) (v / μ) := by
  unfold IsPWFutureTimelikeC2 at h ⊢
  induction h with
  | @piece a b σ hσ heq =>
    have hσ' : S.TLPiece σ a b := hσ
    have h1 := TLPiece.comp_affine (S := S) (m := 0) hσ' hμ
    simp only [add_zero, sub_zero] at h1
    refine PWC2.piece (fun s => σ (μ * s)) h1 ?_
    intro t ht
    show c (μ * t) = σ (μ * t)
    apply heq
    have h2 : a ≤ t * μ := (div_le_iff₀ hμ).1 ht.1
    have h3 : t * μ ≤ b := (le_div_iff₀ hμ).1 ht.2
    exact ⟨by linarith [mul_comm t μ], by linarith [mul_comm t μ]⟩
  | trans _ _ ih₁ ih₂ => exact PWC2.trans ih₁ ih₂

/-- the actual length is invariant under `t ↦ μ t`, `μ > 0`. -/
theorem properTimeC2_comp_mul (S : LorentzSpacetimeC2 E X) (σ : ℝ → X) {μ : ℝ} (hμ : 0 < μ)
    (u v : ℝ) : S.properTimeC2 (fun t => σ (μ * t)) (u / μ) (v / μ) = S.properTimeC2 σ u v := by
  have h := properTimeC2_comp_affine (S := S) σ hμ 0 u v
  simpa using h

/-- §6 **full-speed causal constructive root**. -/
theorem causalConjugateLongerIn (S : LorentzSpacetimeC2 E X) : CausalConjugateLongerIn S := by
  intro C hC γ I a b t₀ t₁ hγ hI hcc hat₀ ht₁b hconj hCγ
  have ht01 : t₀ < t₁ := hconj.2.2.2.1
  have ht₀ab : t₀ ∈ Icc a b := ⟨hat₀, by linarith⟩
  have ht₀I : t₀ ∈ I := hconj.2.1
  obtain ⟨-, -, hne, hgA, -⟩ := hcc.2 t₀ ht₀ab
  have hfutAll : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t) :=
    fun t ht => (hcc.2 t ht).2.2.2.2
  rcases eq_or_lt_of_le hgA with hq | hq
  · -- null branch
    obtain ⟨d, hPW, hPWc, hda, hdb, hdC, h0, hpos⟩ :=
      nullConjugateLongerIn S C hC γ I a b t₀ t₁ hγ hI hat₀ ht₁b hconj hne hq hfutAll hCγ
    exact ⟨d, hPW, hPWc, hda, hdb, hdC, by rw [h0]; exact hpos⟩
  · -- timelike branch: internal unit normalisation
    set q : ℝ := S.gA γ (vel γ) (vel γ) t₀ with hqdef
    set μ : ℝ := Real.sqrt (-q) with hμdef
    have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
    have hμsq : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
    set l : ℝ := μ⁻¹ with hldef
    have hl : 0 < l := inv_pos.2 hμ
    have hls : ∀ s : ℝ, l * s = s / μ := fun s => by rw [hldef]; ring
    obtain ⟨hgeo, -, -, hconjS⟩ := conjugateScaleProps S γ I l hl hγ
    have hconj' := hconjS t₀ t₁ hconj
    have hdivl : ∀ x : ℝ, x / l = x * μ := fun x => by rw [hldef, div_inv_eq_mul]
    rw [hdivl, hdivl] at hconj'
    have hlμ : ∀ x : ℝ, l * (x * μ) = x := fun x => by rw [hls]; field_simp
    have hmem : ∀ s ∈ Icc (a * μ) (b * μ), l * s ∈ Icc a b := by
      intro s hs
      rw [hls]
      exact ⟨(le_div_iff₀ hμ).2 hs.1, (div_le_iff₀ hμ).2 hs.2⟩
    have hI' : Icc (a * μ) (b * μ) ⊆ (fun s => l * s) ⁻¹' I := fun s hs => hI (hmem s hs)
    have hvel : ∀ s, vel (E := E) (fun r => γ (l * r)) s = l • vel (E := E) γ (l * s) := by
      intro s
      have h := vel_comp_affine_local (E := E) (X := X) γ l 0 s
      simpa using h
    have hunit : ∀ s ∈ Icc (a * μ) (b * μ),
        S.gA (fun r => γ (l * r)) (vel (fun r => γ (l * r))) (vel (fun r => γ (l * r))) s = -1 := by
      intro s hs
      have h := S.gA_comp_affine γ l 0 s
      simp only [add_zero] at h
      rw [h, hγ.gA_vel_const S (hI (hmem s hs)) ht₀I, ← hqdef, hldef, inv_pow, hμsq]
      have hq0 : q ≠ 0 := hq.ne
      field_simp
    have hfut : ∀ s ∈ Icc (a * μ) (b * μ),
        S.IsFutureVecC2 ((fun r => γ (l * r)) s) (vel (fun r => γ (l * r)) s) := by
      intro s hs
      rw [hvel]
      show (S.met (γ (l * s))).g (chartAt E (γ (l * s)) (γ (l * s))) (S.timeVecC2 (γ (l * s)))
        (l • vel (E := E) γ (l * s)) < 0
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hl (hfutAll (l * s) (hmem s hs))
    have hCγ' : ∀ s ∈ Icc (a * μ) (b * μ), (fun r => γ (l * r)) s ∈ C :=
      fun s hs => hCγ (l * s) (hmem s hs)
    obtain ⟨dh, hPW, -, hda, hdb, hdC, hPT1, hlt⟩ :=
      unitTLConjugateLongerIn S C hC (fun r => γ (l * r)) ((fun s => l * s) ⁻¹' I)
        (a * μ) (b * μ) (t₀ * μ) (t₁ * μ) hgeo hI'
        (mul_le_mul_of_nonneg_right hat₀ hμ.le) (mul_lt_mul_of_pos_right ht₁b hμ) hconj'
        hunit hfut hCγ'
    -- transport back by `t ↦ μ t`
    have hcancel : ∀ x : ℝ, x * μ / μ = x := fun x => mul_div_cancel_right₀ x hμ.ne'
    have hPWd : S.IsPWFutureTimelikeC2 (fun t => dh (μ * t)) a b := by
      have h := pwTL_comp_mul hμ hPW
      rwa [hcancel, hcancel] at h
    have hγeq : (fun t => (fun r => γ (l * r)) (μ * t)) = γ := by
      funext t
      show γ (l * (μ * t)) = γ t
      rw [mul_comm μ t, hlμ]
    have hPTd : S.properTimeC2 (fun t => dh (μ * t)) a b = S.properTimeC2 dh (a * μ) (b * μ) := by
      have h := S.properTimeC2_comp_mul dh hμ (a * μ) (b * μ)
      rwa [hcancel, hcancel] at h
    have hPTγ : S.properTimeC2 γ a b
        = S.properTimeC2 (fun r => γ (l * r)) (a * μ) (b * μ) := by
      have h := S.properTimeC2_comp_mul (fun r => γ (l * r)) hμ (a * μ) (b * μ)
      rw [hcancel, hcancel, hγeq] at h
      exact h
    refine ⟨fun t => dh (μ * t), hPWd, pw_timelike_causal hPWd, ?_, ?_, ?_, ?_⟩
    · show dh (μ * a) = γ a
      rw [mul_comm, hda]; exact congrArg γ (hlμ a)
    · show dh (μ * b) = γ b
      rw [mul_comm, hdb]; exact congrArg γ (hlμ b)
    · intro t ht
      apply hdC
      exact ⟨by rw [mul_comm μ t]; exact mul_le_mul_of_nonneg_right ht.1 hμ.le,
        by rw [mul_comm μ t]; exact mul_le_mul_of_nonneg_right ht.2 hμ.le⟩
    · rw [hPTγ, hPTd]; exact hlt

/-- §1 **length maximality in an open `C` forbids strict interior conjugacy**. -/
theorem maximalCausalNoInteriorConjugate (S : LorentzSpacetimeC2 E X) :
    MaximalCausalNoInteriorConjugate S := by
  intro C hC γ I a b hγ hI hcc hLM t₀ t₁ hat₀ _ ht₁b hconj
  obtain ⟨d, -, hPWc, hda, hdb, hdC, hlt⟩ :=
    causalConjugateLongerIn S C hC γ I a b t₀ t₁ hγ hI hcc hat₀ ht₁b hconj hLM.2.1
  have hle := hLM.2.2 d a b hPWc hdC hda hdb
  linarith

/-- §7 **the same SG-29R common geodesic has no strict interior conjugate pair**. -/
theorem spliceNoInteriorConjugate (S : LorentzSpacetimeC2 E X) : SpliceNoInteriorConjugate S := by
  intro C hC γ₀ I₀ γ₁ I₁ hγ₀ hγ₁ a m b ham hmb hI₀ hI₁ hσ₀ hσ₁ hjoin hC₀ hC₁ hLM
  obtain ⟨k, Γ, J, hk, hmax, -, hΓm, -, hvelk, -, -, -, -, hATJ, hΓa, hΓT, hccΓ, -, -, hPT,
    hLMΓ, -, -, hgraph⟩ :=
    rigidityStrongProps S C hC γ₀ I₀ γ₁ I₁ hγ₀ hγ₁ a m b ham hmb hI₀ hI₁ hσ₀ hσ₁ hjoin hC₀ hC₁
      hLM
  refine ⟨k, Γ, J, hk, hmax, hΓm, hvelk, hATJ, hΓa, hΓT, hccΓ, hLMΓ, hPT, hgraph, ?_⟩
  intro r s har hrs hsT
  exact maximalCausalNoInteriorConjugate S C hC Γ J a (m + k * (b - m)) hmax.1 hATJ hccΓ hLMΓ
    r s har hrs hsT

/-- **SG-30 main root**. -/
theorem mainRoot30 (S : LorentzSpacetimeC2 E X) : MainRoot30 S :=
  ⟨causalConjugateLongerIn S, maximalCausalNoInteriorConjugate S, spliceNoInteriorConjugate S⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
