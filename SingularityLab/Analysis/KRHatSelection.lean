-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Analysis.KRHatFTC

/-! Production shifted-hat selection, 2026-11-26.
Module: SingularityLab.Analysis.KRHatSelection.
The finite FTC/Picone input is imported from KRHatFTC.
This is the ORIGINAL shifted-hat choice, not the naive fixed outer endpoints.
The sign neighborhoods are [t1-delta,t1+delta] and [t2-delta,t2+delta].
Only delta>0 and delta <= (t2-t1)/2 are used; equality is retained.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.Analysis.KRHat
open Set MeasureTheory intervalIntegral

/-- Non-changing sign includes the identically-zero possibility. -/
def ConstantSign (k : ℝ→ℝ) (a b : ℝ) : Prop :=
  (∀t∈Icc a b,0 ≤ k t) ∨ (∀t∈Icc a b,k t ≤ 0)

noncomputable def moment (k : ℝ→ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫t in 0..x,t^n*k t

theorem moment_continuous {k : ℝ→ℝ} (hk : Continuous k) (n : ℕ) :
    Continuous (moment k n) := by
  exact (differentiable_integral_of_continuous ((continuous_id.pow n).mul hk)).continuous

theorem moment_difference {k : ℝ→ℝ} (hk : Continuous k) (n : ℕ) (a b : ℝ) :
    (∫t in a..b,t^n*k t)=moment k n b-moment k n a := by
  have hc : Continuous (fun t:ℝ=>t^n*k t):=(continuous_id.pow n).mul hk
  have h:=integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 a) (hc.intervalIntegrable (μ:=volume) a b)
  dsimp [moment]
  linarith

noncomputable def leftError (k : ℝ→ℝ) (c δ A : ℝ) : ℝ :=
  (∫t in A..A+δ,((t-A)/δ)^2*k t)-(∫t in c..A+δ,k t)

/-- Polynomial moment expression proves parameter continuity without a hidden
variable-bound integral theorem or a differentiability assumption on k. -/
theorem leftError_formula {k : ℝ→ℝ} (hk : Continuous k) (c δ A : ℝ) :
    leftError k c δ A=
      (δ⁻¹)^2*((moment k 2 (A+δ)-moment k 2 A)-
        2*A*(moment k 1 (A+δ)-moment k 1 A)+
        A^2*(moment k 0 (A+δ)-moment k 0 A))-
      (moment k 0 (A+δ)-moment k 0 c) := by
  have h0 : Continuous (fun t:ℝ=>k t):=hk
  have h1 : Continuous (fun t:ℝ=>t*k t):=continuous_id.mul hk
  have h2 : Continuous (fun t:ℝ=>t^2*k t):=(continuous_id.pow 2).mul hk
  have hfun : (fun t:ℝ=>((t-A)/δ)^2*k t)=
      fun t=>(δ⁻¹)^2*((t^2*k t)-2*A*(t*k t)+A^2*k t) := by
    funext t
    simp only [div_eq_mul_inv]
    ring
  unfold leftError
  rw [hfun,intervalIntegral.integral_const_mul]
  rw [integral_add (f := fun t => t^2*k t-2*A*(t*k t))
    (g := fun t => A^2*k t)
    ((h2.sub (continuous_const.mul h1)).intervalIntegrable (μ:=volume) _ _)
    ((continuous_const.mul h0).intervalIntegrable (μ:=volume) _ _)]
  rw [integral_sub (f := fun t => t^2*k t) (g := fun t => 2*A*(t*k t))
    (h2.intervalIntegrable (μ:=volume) _ _)
    ((continuous_const.mul h1).intervalIntegrable (μ:=volume) _ _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hd1 (a b : ℝ) : (∫t in a..b,t*k t)=moment k 1 b-moment k 1 a := by
    simpa only [pow_one] using moment_difference hk 1 a b
  have hd0 (a b : ℝ) : (∫t in a..b,k t)=moment k 0 b-moment k 0 a := by
    simpa only [pow_zero,one_mul] using moment_difference hk 0 a b
  rw [moment_difference hk 2,hd1,hd0,hd0]

theorem leftError_continuous {k : ℝ→ℝ} (hk : Continuous k) (c δ : ℝ) :
    Continuous (leftError k c δ) := by
  have h0:=moment_continuous hk 0
  have h1:=moment_continuous hk 1
  have h2:=moment_continuous hk 2
  have he : leftError k c δ=fun A=>
      (δ⁻¹)^2*((moment k 2 (A+δ)-moment k 2 A)-
        2*A*(moment k 1 (A+δ)-moment k 1 A)+
        A^2*(moment k 0 (A+δ)-moment k 0 A))-
      (moment k 0 (A+δ)-moment k 0 c) := by
    funext A
    exact leftError_formula hk c δ A
  rw [he]
  fun_prop

/-- Original Lemma3.1 left-end choice; this proof itself does not need any
separation from a second endpoint and hence handles the final delta equality. -/
theorem choose_left_nonneg {k : ℝ→ℝ} (hk : Continuous k) {c δ : ℝ} (hδ : 0<δ)
    (hsign : ∀t∈Icc (c-δ) (c+δ),0 ≤ k t) :
    ∃A∈Icc (c-δ) c,(∫t in A..A+δ,((t-A)/δ)^2*k t)=∫t in c..A+δ,k t := by
  have hab : c-δ ≤ c:=by linarith
  have hleft : 0 ≤ leftError k c δ (c-δ) := by
    have hI : 0 ≤ ∫t in c-δ..c,((t-(c-δ))/δ)^2*k t :=
      integral_nonneg hab (fun t ht => mul_nonneg (sq_nonneg _) (hsign t ⟨ht.1,by linarith [ht.2]⟩))
    simpa [leftError] using hI
  have hright : leftError k c δ c ≤ 0 := by
    have hc : Continuous (fun t:ℝ=>((t-c)/δ)^2*k t):=by fun_prop
    have hi:=integral_mono_on (show c ≤ c+δ by linarith) (hc.intervalIntegrable (μ:=volume) _ _)
      (hk.intervalIntegrable (μ:=volume) _ _) (fun t ht => by
        have hz : 0 ≤ (t-c)/δ:=div_nonneg (by linarith [ht.1]) hδ.le
        have ho : (t-c)/δ ≤ 1:=(div_le_iff₀ hδ).mpr (by linarith [ht.2])
        have hs : ((t-c)/δ)^2 ≤ 1:=by nlinarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (hsign t ⟨by linarith [ht.1],ht.2⟩))
    dsimp [leftError]
    linarith
  obtain ⟨A,hA,hzero⟩:=intermediate_value_Icc' hab (leftError_continuous hk c δ).continuousOn ⟨hright,hleft⟩
  exact ⟨A,hA,sub_eq_zero.mp hzero⟩

theorem choose_left {k : ℝ→ℝ} (hk : Continuous k) {c δ : ℝ} (hδ : 0<δ)
    (hsign : ConstantSign k (c-δ) (c+δ)) :
    ∃A∈Icc (c-δ) c,(∫t in A..A+δ,((t-A)/δ)^2*k t)=∫t in c..A+δ,k t := by
  rcases hsign with hpos | hneg
  · exact choose_left_nonneg hk hδ hpos
  · obtain ⟨A,hA,he⟩:=choose_left_nonneg hk.neg hδ (fun t ht=>neg_nonneg.mpr (hneg t ht))
    refine ⟨A,hA,?_⟩
    simpa only [Pi.neg_apply,mul_neg,intervalIntegral.integral_neg,neg_inj] using he

/-- Right-end choice is the actual reflected left-end argument. -/
theorem choose_right {k : ℝ→ℝ} (hk : Continuous k) {c δ : ℝ} (hδ : 0<δ)
    (hsign : ConstantSign k (c-δ) (c+δ)) :
    ∃D∈Icc c (c+δ),(∫t in D-δ..D,((D-t)/δ)^2*k t)=∫t in D-δ..c,k t := by
  let kr : ℝ→ℝ:=fun t=>k (-t)
  have hkr : Continuous kr:=hk.comp continuous_neg
  have hsr : ConstantSign kr (-c-δ) (-c+δ) := by
    rcases hsign with hpos | hneg
    · exact Or.inl (fun t ht=>hpos (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    · exact Or.inr (fun t ht=>hneg (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  obtain ⟨A,hA,he⟩:=choose_left hkr hδ hsr
  let D : ℝ:=-A
  refine ⟨D,⟨by dsimp [D];linarith [hA.2],by dsimp [D];linarith [hA.1]⟩,?_⟩
  have hfirst:=integral_comp_neg (f:=fun t:ℝ=>((D-t)/δ)^2*k t) (a:=A) (b:=A+δ)
  have hlast:=integral_comp_neg (f:=k) (a:=-c) (b:=A+δ)
  have hn : -(A+δ)=D-δ:=by dsimp [D];ring
  have hf : (fun t:ℝ=>((D-(-t))/δ)^2*k (-t))=(fun t=>((t-A)/δ)^2*kr t) := by
    funext t;dsimp [D,kr];ring
  rw [hf,hn] at hfirst
  change _=∫t in D-δ..D,((D-t)/δ)^2*k t at hfirst
  rw [hn,neg_neg] at hlast
  exact hfirst.symm.trans (he.trans hlast)

/-- Explicit energy equality for the linear ramps, including zero middle cell. -/
theorem hatIndex_eq_energy_sub_curvature {k : ℝ→ℝ} (hk : Continuous k)
    (A D : ℝ) {δ : ℝ} (hδ : δ≠0) :
    hatIndex k A D δ=2/δ-
      ((∫t in A..A+δ,((t-A)/δ)^2*k t)+
       (∫t in A+δ..D-δ,k t)+(∫t in D-δ..D,((D-t)/δ)^2*k t)) := by
  have hL : Continuous (fun t:ℝ=>k t*((t-A)/δ)^2):=by fun_prop
  have hR : Continuous (fun t:ℝ=>k t*((D-t)/δ)^2):=by fun_prop
  change (∫t in A..A+δ,(δ⁻¹)^2-k t*((t-A)/δ)^2)+
      (∫t in A+δ..D-δ,(0:ℝ)^2-k t*1^2)+
      (∫t in D-δ..D,(-δ⁻¹)^2-k t*((D-t)/δ)^2)=_
  norm_num only [neg_sq,one_pow,mul_one]
  simp only [zero_sub]
  rw [integral_sub (continuous_const.intervalIntegrable (μ:=volume) _ _) (hL.intervalIntegrable (μ:=volume) _ _),
    integral_sub (continuous_const.intervalIntegrable (μ:=volume) _ _) (hR.intervalIntegrable (μ:=volume) _ _)]
  have hmid : (∫t in A+δ..D-δ,-k t) = -(∫t in A+δ..D-δ,k t) :=
    intervalIntegral.integral_neg
  rw [hmid]
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  have hmulL : (fun t:ℝ=>k t*((t-A)/δ)^2)=(fun t=>((t-A)/δ)^2*k t):=by funext t;ring
  have hmulR : (fun t:ℝ=>k t*((D-t)/δ)^2)=(fun t=>((D-t)/δ)^2*k t):=by funext t;ring
  rw [hmulL,hmulR]
  field_simp [hδ]
  ring

/-- Exact selected-hat version of the original proof. Endpoints are chosen,
not supplied; their positions in the original expanded segment are preserved. -/
theorem kr_selected_hat {k : ℝ→ℝ} (hk : Continuous k) {t1 t2 δ : ℝ}
    (hδ : 0<δ) (hsep : δ ≤ (t2-t1)/2)
    (hs1 : ConstantSign k (t1-δ) (t1+δ)) (hs2 : ConstantSign k (t2-δ) (t2+δ)) :
    ∃A∈Icc (t1-δ) t1,∃D∈Icc t2 (t2+δ),
      A+δ ≤ D-δ ∧ hatIndex k A D δ=2/δ-(∫t in t1..t2,k t) := by
  obtain ⟨A,hA,hL⟩:=choose_left hk hδ hs1
  obtain ⟨D,hD,hR⟩:=choose_right hk hδ hs2
  have hgap : A+δ ≤ D-δ:=by linarith [hA.2,hD.1]
  refine ⟨A,hA,D,hD,hgap,?_⟩
  rw [hatIndex_eq_energy_sub_curvature hk A D hδ.ne',hL,hR]
  have h1:=integral_add_adjacent_intervals (hk.intervalIntegrable (μ:=volume) t1 (A+δ))
    (hk.intervalIntegrable (μ:=volume) (A+δ) (D-δ))
  have h2:=integral_add_adjacent_intervals (hk.intervalIntegrable (μ:=volume) t1 (D-δ))
    (hk.intervalIntegrable (μ:=volume) (D-δ) t2)
  linarith

/-- Original Prop3.3 data on a finite ACTUAL affine segment. -/
def KR33Trigger (k : ℝ→ℝ) (a b t1 t2 δ : ℝ) : Prop :=
  a<t1 ∧ t1<t2 ∧ t2<b ∧ 0<δ ∧ δ ≤ (t2-t1)/2 ∧
    a ≤ t1-δ ∧ t2+δ ≤ b ∧ ConstantSign k (t1-δ) (t1+δ) ∧
      ConstantSign k (t2-δ) (t2+δ) ∧ 2/δ ≤ ∫t in t1..t2,k t

theorem trigger_has_nonpositive_original_hat {k : ℝ→ℝ} (hk : Continuous k)
    {a b t1 t2 δ : ℝ} (h : KR33Trigger k a b t1 t2 δ) :
    ∃A D,A∈Icc (t1-δ) t1 ∧ D∈Icc t2 (t2+δ) ∧
      Icc A D⊆Icc a b ∧ A+δ ≤ D-δ ∧ hatIndex k A D δ ≤ 0 := by
  rcases h with ⟨hat1,ht12,ht2b,hδ,hsep,hale,hdb,hs1,hs2,hthreshold⟩
  obtain ⟨A,hA,D,hD,hgap,hI⟩:=kr_selected_hat hk hδ hsep hs1 hs2
  refine ⟨A,D,hA,hD,?_,hgap,?_⟩
  · intro t ht
    exact ⟨hale.trans (hA.1.trans ht.1),ht.2.trans (hD.2.trans hdb)⟩
  · rw [hI]
    linarith

/-- No KR33 trigger for the explicit pulse-minus-positive-residual potential.
The positive-hat premise is NOT supplied: it is the proven preceding draft. -/
theorem not_KR33Trigger_pulseScalar (L φ : ℝ) {r : ℝ→ℝ}
    (hr : Continuous r) (hrpos : ∀t,0<r t)
    (a b t1 t2 δ : ℝ) : ¬KR33Trigger (pulseScalar L φ r) a b t1 t2 δ := by
  have hA1 : ContDiff ℝ 1 (SingularityLab.MatrixODE.rotatingPulseA L):=
    (SingularityLab.MatrixODE.rotatingPulseA_contDiff L).of_le (by simp)
  have hB1 : ContDiff ℝ 1 (SingularityLab.MatrixODE.rotatingPulseB L):=
    (SingularityLab.MatrixODE.rotatingPulseB_contDiff L).of_le (by simp)
  have hk : Continuous (pulseScalar L φ r):=by
    unfold pulseScalar SingularityLab.MatrixODE.rotatingFixedPotential
    have hAd:=hA1.continuous_deriv_one
    have hBd:=hB1.continuous_deriv_one
    have hAc:=hA1.continuous
    fun_prop
  intro h
  have hδ : 0<δ:=h.2.2.2.1
  obtain ⟨A,D,hA,hD,hsegment,hgap,hQ⟩:=trigger_has_nonpositive_original_hat hk h
  exact (not_le_of_gt (pulseScalar_hat_positive L φ hr hrpos hδ hgap)) hQ

end SingularityLab.Analysis.KRHat
