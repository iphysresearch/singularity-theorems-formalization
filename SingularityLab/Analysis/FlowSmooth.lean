import SingularityLab.Analysis.Nemytskii
import SingularityLab.Analysis.LinearODE

/-!
# SG-02 closeout 3b: smooth dependence of ODE solutions on parameters and initial data

Mathlib (at the locked revision) has Picard–Lindelöf with Lipschitz dependence on the initial value,
but no `C^k` dependence.  We prove it with the inverse function theorem on the Banach space
`C([a,b], F)`:

`Ψ(p, x, α) = (p, x, α − x − ∫₀^· f(p, α))`

is `C^∞` (composition operator `Nemytskii`), its derivative is invertible (it reduces to a linear
Volterra equation, solved by `exists_linearODE` and unique by the Gronwall uniqueness theorem), and
the solutions are `Ψ⁻¹(p, x, 0)`.

Main result `exists_smooth_solution`: given a solution `α₀` of `α' = f(p₀, α)` on `[a,b] ∋ 0`
staying in the open set `W` where `f` is smooth, there is an open neighbourhood `U` of
`(p₀, α₀ 0)` and solutions `sol q` (`q = (p, x) ∈ U`, `sol q 0 = x`) on `[a,b]` such that
`q ↦ sol q τ` is `C^∞` at `(p₀, α₀ 0)` for every `τ ∈ [a,b]`, and `sol (p₀, α₀ 0) = α₀` on
`[a,b]`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Analysis

open Set Filter Topology ContinuousLinearMap MeasureTheory intervalIntegral

universe u

section Ops

variable {a b : ℝ} (hab : a ≤ b)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extension of `α ∈ C([a,b],F)` to `ℝ` (constant outside `[a,b]`). -/
noncomputable def ext (α : C(Icc a b, F)) : ℝ → F := IccExtend hab α

theorem continuous_ext (α : C(Icc a b, F)) : Continuous (ext hab α) :=
  α.continuous.Icc_extend'

theorem ext_of_mem (α : C(Icc a b, F)) {τ : ℝ} (hτ : τ ∈ Icc a b) : ext hab α τ = α ⟨τ, hτ⟩ :=
  IccExtend_of_mem hab α hτ

theorem norm_ext_le (α : C(Icc a b, F)) (τ : ℝ) : ‖ext hab α τ‖ ≤ ‖α‖ := by
  simp only [ext, IccExtend]
  exact ContinuousMap.norm_coe_le_norm α _

variable [CompleteSpace F]

/-- `α ↦ (τ ↦ ∫₀^τ α)` as a continuous linear operator on `C([a,b],F)`. -/
noncomputable def intL : C(Icc a b, F) →L[ℝ] C(Icc a b, F) :=
  LinearMap.mkContinuous
    { toFun := fun α => ⟨fun τ => ∫ s in (0 : ℝ)..τ, ext hab α s,
        (continuous_primitive (fun _ _ => (continuous_ext hab α).intervalIntegrable _ _) 0).comp
          continuous_subtype_val⟩
      map_add' := fun α β => by
        ext τ
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← integral_add ((continuous_ext hab α).intervalIntegrable _ _)
          ((continuous_ext hab β).intervalIntegrable _ _)]
        rfl
      map_smul' := fun c α => by
        ext τ
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [← intervalIntegral.integral_smul]
        rfl }
    (|a| + |b|) fun α => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      refine (norm_integral_le_of_norm_le_const fun s _ => norm_ext_le hab α s).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := τ.2.1
      have h2 := τ.2.2
      rw [sub_zero]
      rcases le_or_gt 0 (τ : ℝ) with h | h
      · rw [abs_of_nonneg h]; linarith [le_abs_self b, abs_nonneg a]
      · rw [abs_of_neg h]; linarith [neg_abs_le a, abs_nonneg b]

theorem intL_apply (α : C(Icc a b, F)) (τ : Icc a b) :
    intL hab α τ = ∫ s in (0 : ℝ)..τ, ext hab α s := rfl

/-- Constant maps. -/
noncomputable def constL : F →L[ℝ] C(Icc a b, F) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const _ x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl

@[simp] theorem constL_apply (x : F) (τ : Icc a b) : constL (a := a) (b := b) x τ = x := rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `(p, α) ↦ (τ ↦ (p, α τ))`. -/
noncomputable def pairL : P × C(Icc a b, F) →L[ℝ] C(Icc a b, P × F) :=
  LinearMap.mkContinuous
    { toFun := fun q => ⟨fun τ => (q.1, q.2 τ), continuous_const.prodMk q.2.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun q => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun τ => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Prod.norm_def]
      exact max_le_max le_rfl (ContinuousMap.norm_coe_le_norm _ _)

@[simp] theorem pairL_apply (q : P × C(Icc a b, F)) (τ : Icc a b) :
    pairL q τ = (q.1, q.2 τ) := rfl

end Ops

/-! ### Linear Volterra equations -/

section Volterra

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {a b : ℝ}

theorem uIcc_subset_Icc_of_mem {τ : ℝ} (h0 : (0 : ℝ) ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    uIcc 0 τ ⊆ Icc a b :=
  uIcc_subset_Icc h0 hτ

/-- **Existence for the linear Volterra equation** `u = g + ∫₀ A u` on `[a,b] ∋ 0`. -/
theorem volterra_exists {A : ℝ → F →L[ℝ] F} (hA : Continuous A) {g : ℝ → F} (hg : Continuous g)
    (h0 : (0 : ℝ) ∈ Icc a b) :
    ∃ u : ℝ → F, ContinuousOn u (Icc a b) ∧
      ∀ τ ∈ Icc a b, u τ = g τ + ∫ s in (0 : ℝ)..τ, A s (u s) := by
  -- augmented homogeneous system on `F × ℝ`
  set Ã : ℝ → (F × ℝ) →L[ℝ] (F × ℝ) := fun s =>
    ((A s).comp (ContinuousLinearMap.fst ℝ F ℝ) +
      (ContinuousLinearMap.snd ℝ F ℝ).smulRight (A s (g s))).prod 0
  have hÃ : ∀ s (z : F × ℝ), Ã s z = (A s z.1 + z.2 • A s (g s), 0) := fun s z => rfl
  have hÃc : ContinuousOn Ã univ := by
    rw [continuousOn_clm_apply]
    intro z
    simp only [hÃ]
    exact ((hA.clm_apply continuous_const).add
      (continuous_const.smul (hA.clm_apply hg))).prodMk continuous_const |>.continuousOn
  obtain ⟨z, hz0, hz⟩ := exists_linearODE isOpen_univ ordConnected_univ hÃc (mem_univ a)
    (mem_univ b) h0 ((0 : F), (1 : ℝ))
  have hzc : ContinuousOn z (Icc a b) := fun τ hτ => (hz τ hτ).continuousAt.continuousWithinAt
  have hz2 : ∀ τ ∈ Icc a b, (z τ).2 = 1 := by
    intro τ hτ
    have hd : ∀ s ∈ uIcc 0 τ, HasDerivAt (fun s => (z s).2) 0 s := fun s hs => by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s
        (hz s (uIcc_subset_Icc_of_mem h0 hτ hs))
      rw [hÃ] at this
      exact this
    have := integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
    simp only [intervalIntegral.integral_zero] at this
    rw [hz0] at this
    simp only at this
    linarith
  refine ⟨fun τ => (z τ).1 + g τ, (hzc.fst).add hg.continuousOn, fun τ hτ => ?_⟩
  have hd : ∀ s ∈ uIcc 0 τ, HasDerivAt (fun s => (z s).1) (A s ((z s).1 + g s)) s := fun s hs => by
    have hs' := uIcc_subset_Icc_of_mem h0 hτ hs
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s (hz s hs')
    simp only [hÃ, hz2 s hs', one_smul] at this
    rw [map_add]; exact this
  have hint : IntervalIntegrable (fun s => A s ((z s).1 + g s)) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_
    have : ContinuousOn (fun s => (z s).1 + g s) (uIcc 0 τ) :=
      ((hzc.mono (uIcc_subset_Icc_of_mem h0 hτ)).fst).add hg.continuousOn
    exact hA.continuousOn.clm_apply this
  have := integral_eq_sub_of_hasDerivAt hd hint
  rw [hz0] at this
  simp only at this
  rw [this]; abel

/-- **Uniqueness for the linear Volterra equation**: `u = ∫₀ A u` on `[a,b] ∋ 0` forces `u = 0`. -/
theorem volterra_unique {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (hab : a ≤ b)
    (h0 : (0 : ℝ) ∈ Icc a b) {u : ℝ → F} (hu : ContinuousOn u (Icc a b))
    (h : ∀ τ ∈ Icc a b, u τ = ∫ s in (0 : ℝ)..τ, A s (u s)) : ∀ τ ∈ Icc a b, u τ = 0 := by
  -- a continuous extension and the primitive
  set ũ : ℝ → F := IccExtend hab (fun τ : Icc a b => u τ)
  have hũc : Continuous ũ := (hu.domRestrict).Icc_extend'
  have hũ : ∀ τ ∈ Icc a b, ũ τ = u τ := fun τ hτ => IccExtend_of_mem hab _ hτ
  set û : ℝ → F := fun τ => ∫ s in (0 : ℝ)..τ, A s (ũ s)
  have hcont : Continuous fun s => A s (ũ s) := hA.clm_apply hũc
  have hûd : ∀ τ, HasDerivAt û (A τ (ũ τ)) τ := fun τ =>
    integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hûu : ∀ τ ∈ Icc a b, û τ = u τ := fun τ hτ => by
    rw [h τ hτ]
    refine integral_congr fun s hs => ?_
    simp only [hũ s (uIcc_subset_Icc_of_mem h0 hτ hs)]
  -- a uniform Lipschitz bound for `A` on `[a,b]`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (fun x => A t x) univ := fun t ht =>
    ((A t).lipschitz.weaken (by
      show ‖A t‖₊ ≤ K
      rw [← NNReal.coe_le_coe]; exact (hC t ht).trans (le_max_left _ _))).lipschitzOnWith
  have hû0 : û 0 = 0 := by simp [û]
  have hkey : ∀ t ∈ Icc a b, HasDerivAt û (A t (û t)) t := fun t ht => by
    rw [hûu t ht, ← hũ t ht]; exact hûd t
  have hûc : Continuous û := continuous_iff_continuousAt.2 fun τ => (hûd τ).continuousAt
  intro τ hτ
  rw [← hûu τ hτ]
  rcases le_total 0 τ with hτ0 | hτ0
  · have hsub : Icc 0 b ⊆ Icc a b := Icc_subset_Icc h0.1 le_rfl
    have := ODE_solution_unique_of_mem_Icc_right (v := fun t x => A t x) (s := fun _ => univ)
      (K := K) (fun t ht => hlip t (hsub (Ico_subset_Icc_self ht))) hûc.continuousOn
      (fun t ht => (hkey t (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => by simpa using (hasDerivWithinAt_const t (Ici t) (0 : F)))
      (fun _ _ => mem_univ _) hû0
    exact this ⟨hτ0, hτ.2⟩
  · have hsub : Icc a 0 ⊆ Icc a b := Icc_subset_Icc le_rfl h0.2
    have := ODE_solution_unique_of_mem_Icc_left (v := fun t x => A t x) (s := fun _ => univ)
      (K := K) (fun t ht => hlip t (hsub (Ioc_subset_Icc_self ht))) hûc.continuousOn
      (fun t ht => (hkey t (hsub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const
      (fun t _ => by simpa using (hasDerivWithinAt_const t (Iic t) (0 : F)))
      (fun _ _ => mem_univ _) hû0
    exact this ⟨hτ.1, hτ0⟩

end Volterra

/-! ### The solution map is `C^∞` -/

section Main

variable {P : Type} {F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Smooth dependence of ODE solutions on parameters and initial data.** -/
theorem exists_smooth_solution {f : P × F → F} {W : Set (P × F)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W) {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∈ Icc a b) {p₀ : P}
    {α₀ : ℝ → F} (hα₀ : ∀ τ ∈ Icc a b, HasDerivAt α₀ (f (p₀, α₀ τ)) τ)
    (hW₀ : ∀ τ ∈ Icc a b, (p₀, α₀ τ) ∈ W) :
    ∃ (U : Set (P × F)) (sol : P × F → ℝ → F), IsOpen U ∧ (p₀, α₀ 0) ∈ U ∧
      (∀ q ∈ U, sol q 0 = q.2 ∧ (∀ τ ∈ Icc a b, (q.1, sol q τ) ∈ W) ∧
        ∀ τ ∈ Ioo a b, HasDerivAt (sol q) (f (q.1, sol q τ)) τ) ∧
      (∀ τ ∈ Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) (fun q => sol q τ) (p₀, α₀ 0)) ∧
      ∀ τ ∈ Icc a b, sol (p₀, α₀ 0) τ = α₀ τ := by
  classical
  have hα₀c : ContinuousOn α₀ (Icc a b) := fun τ hτ => (hα₀ τ hτ).continuousAt.continuousWithinAt
  set A₀ : C(Icc a b, F) := ⟨fun τ => α₀ τ, hα₀c.domRestrict⟩
  have hA₀ext : ∀ s, ext hab A₀ s = α₀ (projIcc a b hab s) := fun s => rfl
  set x₀ := α₀ 0
  set β₀ : C(Icc a b, P × F) := pairL (p₀, A₀)
  have hβ₀ : ∀ τ, β₀ τ ∈ W := fun τ => hW₀ τ τ.2
  set πL : P × F × C(Icc a b, F) →L[ℝ] C(Icc a b, P × F) :=
    pairL ∘L ((ContinuousLinearMap.fst ℝ P (F × C(Icc a b, F))).prod
      ((ContinuousLinearMap.snd ℝ F (C(Icc a b, F))) ∘L
        (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F)))))
  have hπL : ∀ q, πL q = pairL (q.1, q.2.2) := fun _ => rfl
  set Ψ : P × F × C(Icc a b, F) → P × F × C(Icc a b, F) := fun q =>
    (q.1, q.2.1, q.2.2 - constL q.2.1 - intL hab (nem f (πL q)))
  set q₀ : P × F × C(Icc a b, F) := (p₀, x₀, A₀)
  have hπq₀ : πL q₀ = β₀ := rfl
  -- smoothness of `Ψ`
  have hnem : ContDiffAt ℝ (⊤ : ℕ∞) (nem f) (πL q₀) := contDiffAt_nem_top hW hf hβ₀
  have hΨs : ContDiffAt ℝ (⊤ : ℕ∞) Ψ q₀ := by
    refine contDiffAt_fst.prodMk ((contDiffAt_fst.comp q₀ contDiffAt_snd).prodMk ?_)
    refine ((contDiffAt_snd.comp q₀ contDiffAt_snd).sub
      ((constL (a := a) (b := b)).contDiff.contDiffAt.comp q₀
        (contDiffAt_fst.comp q₀ contDiffAt_snd))).sub ?_
    exact (intL hab).contDiff.contDiffAt.comp q₀ (hnem.comp q₀ πL.contDiff.contDiffAt)
  -- its derivative
  set L₀ := appL (K := Icc a b) (nem (fderiv ℝ f) β₀)
  set D : P × F × C(Icc a b, F) →L[ℝ] P × F × C(Icc a b, F) :=
    (ContinuousLinearMap.fst ℝ P (F × C(Icc a b, F))).prod
      (((ContinuousLinearMap.fst ℝ F (C(Icc a b, F))) ∘L
        (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F)))).prod
      ((ContinuousLinearMap.snd ℝ F (C(Icc a b, F))) ∘L
          (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F))) -
        constL ∘L (ContinuousLinearMap.fst ℝ F (C(Icc a b, F))) ∘L
          (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F))) -
        (intL hab) ∘L L₀ ∘L πL))
  have hΨd : HasFDerivAt Ψ D q₀ := by
    have hN : HasFDerivAt (nem f) L₀ (πL q₀) := hasFDerivAt_nem hW (hf.of_le (by exact_mod_cast le_top)) hβ₀
    have h3' : HasFDerivAt (fun q => nem f (πL q)) (L₀.comp πL) q₀ := hN.comp q₀ πL.hasFDerivAt
    have h3 : HasFDerivAt (fun q => intL hab (nem f (πL q))) ((intL hab).comp (L₀.comp πL)) q₀ :=
      (ContinuousLinearMap.hasFDerivAt (intL (F := F) hab)).comp q₀ h3'
    have h1 : HasFDerivAt (fun q : P × F × C(Icc a b, F) => q.2.1)
        ((ContinuousLinearMap.fst ℝ F (C(Icc a b, F))).comp
          (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F)))) q₀ :=
      hasFDerivAt_fst.comp q₀ hasFDerivAt_snd
    have h2 : HasFDerivAt (fun q : P × F × C(Icc a b, F) => q.2.2)
        ((ContinuousLinearMap.snd ℝ F (C(Icc a b, F))).comp
          (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F)))) q₀ :=
      hasFDerivAt_snd.comp q₀ hasFDerivAt_snd
    have hc : HasFDerivAt (fun q : P × F × C(Icc a b, F) => constL (a := a) (b := b) q.2.1)
        ((constL (a := a) (b := b)).comp ((ContinuousLinearMap.fst ℝ F (C(Icc a b, F))).comp
          (ContinuousLinearMap.snd ℝ P (F × C(Icc a b, F))))) q₀ :=
      (ContinuousLinearMap.hasFDerivAt (constL (F := F) (a := a) (b := b))).comp q₀ h1
    exact hasFDerivAt_fst.prodMk (h1.prodMk ((h2.sub hc).sub h3))
  -- the Volterra kernel
  have hWext : ∀ s, (p₀, ext hab A₀ s) ∈ W := fun s => hW₀ _ (projIcc a b hab s).2
  have hDf : ContinuousOn (fderiv ℝ f) W := hf.continuousOn_fderiv_of_isOpen hW (by simp)
  have hDfc : Continuous fun s => fderiv ℝ f (p₀, ext hab A₀ s) :=
    hDf.comp_continuous (continuous_const.prodMk (continuous_ext hab A₀)) hWext
  set Aop : ℝ → F →L[ℝ] F := fun s => fderiv ℝ f (p₀, ext hab A₀ s) ∘L ContinuousLinearMap.inr ℝ P F
  set Bop : ℝ → P →L[ℝ] F := fun s => fderiv ℝ f (p₀, ext hab A₀ s) ∘L ContinuousLinearMap.inl ℝ P F
  have hAc : Continuous Aop := hDfc.clm_comp continuous_const
  have hBc : Continuous Bop := hDfc.clm_comp continuous_const
  have hc3 : Continuous fun τ => fderiv ℝ f (β₀ τ) := continuous_comp_of_mapsTo hDf hβ₀
  have hkey : ∀ (δp : P) (γ : C(Icc a b, F)) (τ : Icc a b),
      intL hab (L₀ (pairL (δp, γ))) τ = ∫ s in (0 : ℝ)..τ, (Bop s δp + Aop s (ext hab γ s)) := by
    intro δp γ τ
    rw [intL_apply]
    congr 1; funext s
    simp only [ext, IccExtend, Function.comp_apply, L₀, appL_apply, nem_apply hc3, pairL_apply,
      Aop, Bop, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have hDapp : ∀ q : P × F × C(Icc a b, F), D q =
      (q.1, q.2.1, q.2.2 - constL q.2.1 - intL hab (L₀ (pairL (q.1, q.2.2)))) := fun q => rfl
  -- `D` is bijective
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun q hq => ?_
    rw [hDapp] at hq
    simp only [Prod.mk_eq_zero] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hvol : ∀ τ ∈ Icc a b, ext hab q.2.2 τ = ∫ s in (0 : ℝ)..τ, Aop s (ext hab q.2.2 s) := by
      intro τ hτ
      have := congrArg (fun γ : C(Icc a b, F) => γ ⟨τ, hτ⟩) h3
      simp only [ContinuousMap.sub_apply, h2, map_zero, ContinuousMap.zero_apply, sub_zero,
        h1, hkey] at this
      rw [ext_of_mem hab _ hτ, sub_eq_zero.1 this]
      congr 1; funext s; simp
    have hz := volterra_unique hAc hab h0 (continuous_ext hab q.2.2).continuousOn hvol
    have h3' : q.2.2 = 0 := by
      ext τ; have := hz τ τ.2; rwa [ext_of_mem hab _ τ.2] at this
    exact Prod.ext h1 (Prod.ext h2 h3')
  have hsurj : Function.Surjective D := by
    intro y
    set g : ℝ → F := fun τ => ext hab y.2.2 τ + y.2.1 + ∫ s in (0 : ℝ)..τ, Bop s y.1
    have hgc : Continuous g := ((continuous_ext hab y.2.2).add continuous_const).add
      (continuous_primitive (fun _ _ => (hBc.clm_apply continuous_const).intervalIntegrable _ _) 0)
    obtain ⟨u, huc, hu⟩ := volterra_exists hAc hgc h0
    set δα : C(Icc a b, F) := ⟨fun τ => u τ, huc.domRestrict⟩
    have hδα : ∀ τ ∈ Icc a b, ext hab δα τ = u τ := fun τ hτ => ext_of_mem hab _ hτ
    refine ⟨(y.1, y.2.1, δα), ?_⟩
    rw [hDapp]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext τ
    simp only [ContinuousMap.sub_apply, constL_apply, hkey]
    have hτ := τ.2
    have hi1 : IntervalIntegrable (fun s => Bop s y.1) volume 0 τ :=
      (hBc.clm_apply continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => Aop s (ext hab δα s)) volume 0 τ :=
      (hAc.clm_apply (continuous_ext hab δα)).intervalIntegrable _ _
    rw [integral_add hi1 hi2]
    have hcong : ∫ s in (0 : ℝ)..τ, Aop s (ext hab δα s) = ∫ s in (0 : ℝ)..τ, Aop s (u s) :=
      integral_congr fun s hs => by simp only [hδα s (uIcc_subset_Icc_of_mem h0 hτ hs)]
    rw [hcong]
    show u τ - y.2.1 - _ = _
    rw [hu τ hτ]
    simp only [g]
    rw [ext_of_mem hab _ hτ]; abel
  set D' := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have hΨd' : HasFDerivAt Ψ (D' : P × F × C(Icc a b, F) →L[ℝ] P × F × C(Icc a b, F)) q₀ := by
    have : (D' : P × F × C(Icc a b, F) →L[ℝ] P × F × C(Icc a b, F)) = D :=
      ContinuousLinearEquiv.coe_ofBijective _ _ _
    rw [this]; exact hΨd
  -- `Ψ q₀ = (p₀, x₀, 0)`
  have hfc : ContinuousOn f W := hf.continuousOn
  have hc2 : Continuous fun τ => f (β₀ τ) := continuous_comp_of_mapsTo hfc hβ₀
  have hΨ0 : Ψ q₀ = (p₀, x₀, 0) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ext τ
    have hτ := τ.2
    simp only [Ψ, ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, intL_apply]
    have hint : ∀ s, ext hab (nem f (πL q₀)) s = f (p₀, ext hab A₀ s) := fun s => by
      simp only [ext, IccExtend, Function.comp_apply, hπq₀, nem_apply hc2]; rfl
    simp only [hint]
    have hd : ∀ s ∈ uIcc 0 (τ : ℝ), HasDerivAt α₀ (f (p₀, ext hab A₀ s)) s := fun s hs => by
      have hs' := uIcc_subset_Icc_of_mem h0 hτ hs
      rw [ext_of_mem hab _ hs']; exact hα₀ s hs'
    have hcI : IntervalIntegrable (fun s => f (p₀, ext hab A₀ s)) volume 0 τ :=
      (hfc.comp_continuous (continuous_const.prodMk (continuous_ext hab A₀)) hWext).intervalIntegrable _ _
    rw [integral_eq_sub_of_hasDerivAt hd hcI]
    show α₀ τ - α₀ 0 - (α₀ τ - α₀ 0) = 0
    abel
  -- inverse function theorem
  set Φ := hΨs.toOpenPartialHomeomorph Ψ hΨd' (by simp)
  have hΦΨ : (Φ : P × F × C(Icc a b, F) → P × F × C(Icc a b, F)) = Ψ :=
    hΨs.toOpenPartialHomeomorph_coe hΨd' (by simp)
  have hq₀s : q₀ ∈ Φ.source := hΨs.mem_toOpenPartialHomeomorph_source hΨd' (by simp)
  have hΨt : Ψ q₀ ∈ Φ.target := hΨs.image_mem_toOpenPartialHomeomorph_target hΨd' (by simp)
  have hsymm0 : Φ.symm (Ψ q₀) = q₀ := by
    rw [← hΦΨ]; exact Φ.left_inv hq₀s
  have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) Φ.symm (Ψ q₀) := by
    refine Φ.contDiffAt_symm (f₀' := D') hΨt ?_ ?_
    · rw [hsymm0, hΦΨ]; exact hΨd'
    · rw [hsymm0, hΦΨ]; exact hΨs
  set ι : P × F → P × F × C(Icc a b, F) := fun q => (q.1, q.2, 0)
  have hιc : Continuous ι := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hι0 : ι (p₀, x₀) = Ψ q₀ := by rw [hΨ0]
  set U : Set (P × F) := ι ⁻¹' Φ.target ∩
    (fun q => πL (Φ.symm (ι q))) ⁻¹' {β : C(Icc a b, P × F) | ∀ τ, β τ ∈ W}
  have hUo : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (Φ.open_target.preimage hιc) (isOpen_mapsTo hW)
    exact πL.continuous.comp_continuousOn (Φ.continuousOn_symm.comp hιc.continuousOn
      fun q hq => hq)
  set sol : P × F → ℝ → F := fun q => ext hab (Φ.symm (ι q)).2.2
  -- properties of the inverse at points of `U`
  have hprop : ∀ q ∈ U, (Φ.symm (ι q)).1 = q.1 ∧ (Φ.symm (ι q)).2.1 = q.2 ∧
      (Φ.symm (ι q)).2.2 - constL q.2 - intL hab (nem f (πL (Φ.symm (ι q)))) = 0 := by
    intro q hq
    have h := Φ.right_inv hq.1
    rw [hΦΨ] at h
    simp only [Ψ, ι, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, by rw [← h2]; exact h3⟩
  have hsolW : ∀ q ∈ U, ∀ s, (q.1, sol q s) ∈ W := fun q hq s => by
    have := hq.2 (projIcc a b hab s)
    change πL (Φ.symm (ι q)) (projIcc a b hab s) ∈ W at this
    rw [hπL, pairL_apply, (hprop q hq).1] at this
    exact this
  have hsolint : ∀ q ∈ U, ∀ τ ∈ Icc a b,
      sol q τ = q.2 + ∫ s in (0 : ℝ)..τ, f (q.1, sol q s) := by
    intro q hq τ hτ
    obtain ⟨h1, h2, h3⟩ := hprop q hq
    have hc : Continuous fun τ => f (πL (Φ.symm (ι q)) τ) :=
      continuous_comp_of_mapsTo hfc hq.2
    have := congrArg (fun γ : C(Icc a b, F) => γ ⟨τ, hτ⟩) h3
    simp only [ContinuousMap.sub_apply, constL_apply, ContinuousMap.zero_apply, intL_apply] at this
    rw [show sol q τ = (Φ.symm (ι q)).2.2 ⟨τ, hτ⟩ from ext_of_mem hab _ hτ]
    rw [sub_sub, sub_eq_zero] at this
    rw [this]
    congr 1
    refine integral_congr fun s _ => ?_
    show nem f (πL (Φ.symm (ι q))) (projIcc a b hab s) = _
    rw [nem_apply hc, hπL, pairL_apply, h1]
    rfl
  refine ⟨U, sol, hUo, ⟨by show ι (p₀, x₀) ∈ Φ.target; rw [hι0]; exact hΨt, by
      show ∀ τ, πL (Φ.symm (ι (p₀, x₀))) τ ∈ W
      rw [hι0, hsymm0]; exact hβ₀⟩, fun q hq => ⟨?_, fun τ _ => hsolW q hq τ, fun τ hτ => ?_⟩,
    fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have := hsolint q hq 0 h0
    simpa using this
  · have hc : Continuous fun s => f (q.1, sol q s) :=
      hfc.comp_continuous (continuous_const.prodMk (continuous_ext hab _)) (hsolW q hq)
    have hd := (integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add q.2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with s hs
    exact hsolint q hq s hs
  · have : (fun q => sol q τ) = fun q =>
        ContinuousMap.evalCLM ℝ (⟨τ, hτ⟩ : Icc a b) ((Φ.symm (ι q)).2.2) := by
      funext q; exact ext_of_mem hab _ hτ
    rw [this]
    have hι : ContDiffAt ℝ (⊤ : ℕ∞) ι (p₀, x₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) Φ.symm (ι (p₀, x₀)) := by rw [hι0]; exact hsmooth
    exact (ContinuousLinearMap.contDiff _).contDiffAt.comp _
      ((contDiffAt_snd.comp _ contDiffAt_snd).comp _ (h2.comp _ hι))
  · show ext hab (Φ.symm (ι (p₀, x₀))).2.2 τ = α₀ τ
    rw [hι0, hsymm0]
    exact ext_of_mem hab _ hτ

end Main

end SingularityLab.Analysis
