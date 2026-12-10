import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual reciprocal-speed and logarithmic comparison with genuine finite integrability and two-sided clock coverage. -/

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Analysis.PositiveClockQuadratic
open Set MeasureTheory

noncomputable def logBarrier (d C s : ℝ) : ℝ := Real.log (d+C*s) / C

theorem logBarrier_hasDerivAt {d C s : ℝ} (hd : 0 < d) (hC : 0 < C) (hs : 0 ≤ s) :
    HasDerivAt (logBarrier d C) (1/(d+C*s)) s := by
  have hden : 0 < d+C*s := add_pos_of_pos_of_nonneg hd (mul_nonneg hC.le hs)
  have hlin : HasDerivAt (fun r : ℝ => d+C*r) C s := by
    exact (hasDerivAt_const_mul C).const_add d
  unfold logBarrier
  apply ((hlin.log hden.ne').div_const C).congr_deriv
  field_simp [hC.ne', hden.ne'] <;> ring

/-- The finite reciprocal affine integral is genuinely integrable before FTC is used. -/
theorem reciprocal_affine_intervalIntegral {d C s : ℝ}
    (hd : 0 < d) (hC : 0 < C) (hs : 0 ≤ s) :
    IntervalIntegrable (fun r : ℝ => 1/(d+C*r)) volume 0 s ∧
      (∫ r in (0 : ℝ)..s, 1/(d+C*r)) = (Real.log (d+C*s)-Real.log d)/C := by
  have hc : ContinuousOn (fun r : ℝ => 1/(d+C*r)) (Icc 0 s) :=
    continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun r hr => ne_of_gt (add_pos_of_pos_of_nonneg hd (mul_nonneg hC.le hr.1)))
  have hi : IntervalIntegrable (fun r : ℝ => 1/(d+C*r)) volume 0 s :=
    hc.intervalIntegrable_of_Icc hs
  refine ⟨hi, ?_⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := logBarrier d C) (fun r hr => logBarrier_hasDerivAt hd hC
      (by rw [uIcc_of_le hs] at hr; exact hr.1)) hi
  simpa only [logBarrier, mul_zero, add_zero, sub_div] using hh

theorem reciprocal_speed_hasDerivAt {v : ℝ → ℝ} {a s : ℝ}
    (hv : HasDerivAt v a s) (hp : 0 < v s) :
    HasDerivAt (fun r => (v r)⁻¹) (-a/(v s)^2) s := by
  change HasDerivAt v⁻¹ (-a/(v s)^2) s
  apply (hv.inv hp.ne').congr_deriv
  ring

/-- The actual reciprocal speed w=1/v obeys w(s)≤w(0)+Cs. -/
theorem reciprocal_speed_bound {v a : ℝ → ℝ} {C : ℝ}
    (hp : ∀ s ∈ Ici (0 : ℝ), 0 < v s)
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Ici (0 : ℝ), -C*(v s)^2 ≤ a s) :
    ∀ s ∈ Ici (0 : ℝ), (v s)⁻¹ ≤ (v 0)⁻¹+C*s := by
  let w : ℝ → ℝ := fun s => (v s)⁻¹
  have hw : ∀ s ∈ Ici (0 : ℝ), HasDerivAt w (-a s/(v s)^2) s :=
    fun s hs => reciprocal_speed_hasDerivAt (hv s hs) (hp s hs)
  have hc : ContinuousOn w (Ici (0 : ℝ)) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ w (interior (Ici (0 : ℝ))) :=
    fun s hs => (hw s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hb : ∀ s ∈ interior (Ici (0 : ℝ)), deriv w s ≤ C := by
    intro s hs
    have hs0 := interior_subset hs
    rw [(hw s hs0).deriv]
    apply (div_le_iff₀ (sq_pos_of_pos (hp s hs0))).mpr
    nlinarith [ha s hs0]
  intro s hs
  have hh := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    hc hd hb 0 (by simp) s hs hs
  dsimp [w] at hh
  linarith

theorem speed_lower_bound {v a : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hp : ∀ s ∈ Ici (0 : ℝ), 0 < v s)
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Ici (0 : ℝ), -C*(v s)^2 ≤ a s) :
    ∀ s ∈ Ici (0 : ℝ), 1/((v 0)⁻¹+C*s) ≤ v s := by
  intro s hs
  have hd : 0 < (v 0)⁻¹ := inv_pos.mpr (hp 0 (by simp))
  have hden : 0 < (v 0)⁻¹+C*s := add_pos_of_pos_of_nonneg hd (mul_nonneg hC.le hs)
  have hh := reciprocal_speed_bound hp hv ha s hs
  have hm := mul_le_mul_of_nonneg_right hh (hp s hs).le
  rw [inv_mul_cancel₀ (hp s hs).ne'] at hm
  apply (div_le_iff₀ hden).mpr
  nlinarith

/-- Actual logarithmic growth, using the explicit finite primitive of 1/(w0+Cs).
The comparison uses true derivatives and the mean value theorem, not a total integral default. -/
theorem clock_log_lower {f v a : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (v s) s)
    (hp : ∀ s ∈ Ici (0 : ℝ), 0 < v s)
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Ici (0 : ℝ), -C*(v s)^2 ≤ a s) :
    ∀ s ∈ Ici (0 : ℝ), f 0+
      (Real.log ((v 0)⁻¹+C*s)-Real.log ((v 0)⁻¹))/C ≤ f s := by
  let d : ℝ := (v 0)⁻¹
  have hd : 0 < d := inv_pos.mpr (hp 0 (by simp))
  let F : ℝ → ℝ := fun s => f s-logBarrier d C s
  have hF : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt F (v s-1/(d+C*s)) s :=
    fun s hs => (hf s hs).sub (logBarrier_hasDerivAt hd hC hs)
  have hmono : MonotoneOn F (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hF s (interior_subset hs)).deriv]
    exact sub_nonneg.mpr (speed_lower_bound hC hp hv ha s (interior_subset hs))
  intro s hs
  have hh := hmono (by simp : (0 : ℝ) ∈ Ici 0) hs hs
  dsimp [F, logBarrier, d] at hh
  simp only [mul_zero, add_zero] at hh
  rw [sub_div]
  linarith

/-- Finite upper clock bounds contradict the actual reciprocal/log lower estimate. -/
theorem clock_not_bddAbove_half {f v a : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivAt f (v s) s)
    (hp : ∀ s ∈ Ici (0 : ℝ), 0 < v s)
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Ici (0 : ℝ), -C*(v s)^2 ≤ a s) :
    ¬ BddAbove (f '' Ici (0 : ℝ)) := by
  rintro ⟨M, hM⟩
  have hbound : ∀ s ∈ Ici (0 : ℝ), f s ≤ M := fun s hs => hM ⟨s, hs, rfl⟩
  have hM0 := hbound 0 (by simp)
  let d : ℝ := (v 0)⁻¹
  have hd : 0 < d := inv_pos.mpr (hp 0 (by simp))
  let E : ℝ := Real.exp (Real.log d+C*(M-f 0+1))
  have hdE : d < E := by
    have hg : Real.log d < Real.log d+C*(M-f 0+1) := by
      have hm : 0 < M-f 0+1 := by linarith
      linarith [mul_pos hC hm]
    have hh := Real.exp_lt_exp.mpr hg
    rw [Real.exp_log hd] at hh
    exact hh
  let s : ℝ := (E-d)/C
  have hs : 0 < s := div_pos (sub_pos.mpr hdE) hC
  have hden : d+C*s = E := by dsimp [s]; field_simp [hC.ne']; ring
  have hh := clock_log_lower hC hf hp hv ha s hs.le
  change f 0+(Real.log (d+C*s)-Real.log d)/C ≤ f s at hh
  rw [hden] at hh
  dsimp [E] at hh
  rw [Real.log_exp] at hh
  have hrat : (Real.log d+C*(M-f 0+1)-Real.log d)/C = M-f 0+1 := by
    field_simp [hC.ne']
    ring
  rw [hrat] at hh
  linarith [hbound s hs.le]

/-- Pure analysis wrapper; the actual metric consumer below PROVES this annular bound.
The result covers both affine directions; it does not normalize an arbitrary maximal domain. -/
theorem clock_surjective_of_annular_acceleration {f v a : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (v s) s) (hp : ∀ s, 0 < v s)
    (hv : ∀ s, HasDerivAt v (a s) s)
    (hb : ∀ l u : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ s, f s ∈ Icc l u → |a s| ≤ C*(v s)^2) :
    StrictMono f ∧ Function.Surjective f := by
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hf hp
  have hu : ¬ BddAbove (f '' Ici (0 : ℝ)) := by
    rintro ⟨M, hM⟩
    obtain ⟨C, hC, hCbound⟩ := hb (f 0) M
    apply clock_not_bddAbove_half hC (fun s _ => hf s) (fun s _ => hp s)
      (fun s _ => hv s) (fun s hs => by
        have hh := (abs_le.mp (hCbound s
          ⟨hmono.monotone hs, hM ⟨s, hs, rfl⟩⟩)).1
        nlinarith)
    exact ⟨M, hM⟩
  have hl : ¬ BddBelow (f '' Iic (0 : ℝ)) := by
    rintro ⟨M, hM⟩
    obtain ⟨C, hC, hCbound⟩ := hb M (f 0)
    have hfr : ∀ s, HasDerivAt (fun r => -f (-r)) (v (-s)) s := by
      intro s
      have hh : HasDerivAt (fun r => f (-r)) (-v (-s)) s := by
        simpa only [Function.comp_def, mul_neg_one] using
          (hf (-s)).comp s ((hasDerivAt_id s).neg)
      simpa only [neg_neg] using hh.fun_neg
    have hvr : ∀ s, HasDerivAt (fun r => v (-r)) (-a (-s)) s := by
      intro s
      simpa only [Function.comp_def, mul_neg_one] using
        (hv (-s)).comp s ((hasDerivAt_id s).neg)
    have hbad := clock_not_bddAbove_half hC (fun s _ => hfr s)
      (fun s _ => hp (-s)) (fun s _ => hvr s)
      (fun s hs => by
        have hs0 : 0 ≤ s := hs
        have hh := (abs_le.mp (hCbound (-s)
          ⟨hM ⟨-s, neg_nonpos.mpr hs0, rfl⟩, hmono.monotone (by linarith : -s ≤ 0)⟩)).2
        linarith)
    apply hbad
    refine ⟨-M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hs
    exact neg_le_neg (hM ⟨-s, neg_nonpos.mpr hs0, rfl⟩)
  refine ⟨hmono, fun y => ?_⟩
  obtain ⟨_, ⟨l, hl0, rfl⟩, hly⟩ := not_bddBelow_iff.mp hl y
  obtain ⟨_, ⟨u, hu0, rfl⟩, hyu⟩ := not_bddAbove_iff.mp hu y
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (hl0.trans hu0)
    (fun r _ => (hf r).continuousAt.continuousWithinAt) ⟨hly.le, hyu.le⟩
  exact ⟨s, hfs⟩

end SingularityLab.Analysis.PositiveClockQuadratic
