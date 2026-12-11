import SingularityLab.Geometry.C2OrientedTrappedFocal
import SingularityLab.Geometry.SG32Ctl

/-!
# Nonempty selected future trapped-point premises in actual Minkowski space

The bowl is an embedded local graph, not a compact closed trapped surface.  Both different
future null normals have expansion -2 at its origin.  Thus the repaired local assumptions
are jointly satisfiable without implying a false singularity statement about Minkowski space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry.C2OrientedControl

open Set Filter Topology SG32Spec LorentzSpacetimeC2
open Minkowski (E4 ev)

@[simp] theorem vec4_zero (a b c d : ℝ) : (![a, b, c, d] : E4) 0 = a := rfl
@[simp] theorem vec4_one (a b c d : ℝ) : (![a, b, c, d] : E4) 1 = b := rfl
@[simp] theorem vec4_two (a b c d : ℝ) : (![a, b, c, d] : E4) 2 = c := rfl
@[simp] theorem vec4_three (a b c d : ℝ) : (![a, b, c, d] : E4) 3 = d := rfl

noncomputable def bowl (u : Fin 2 → ℝ) : E4 :=
  ![-(u 0 ^ 2 + u 1 ^ 2) / 2, u 0, u 1, 0]

noncomputable def bowlEll (ε : ℝ) (u : Fin 2 → ℝ) : E4 :=
  ![1, -u 0, -u 1, ε * Real.sqrt (rr u)]

theorem bowl_contDiff : ContDiff ℝ 2 bowl := by
  apply contDiff_pi.2
  intro k
  fin_cases k <;> simp [bowl] <;> fun_prop

theorem bowl_fderiv (u w : Fin 2 → ℝ) :
    fderiv ℝ bowl u w = ![-(u 0 * w 0 + u 1 * w 1), w 0, w 1, 0] := by
  apply fderiv_apply_of_line (bowl_contDiff.contDiffAt.differentiableAt (by norm_num))
  have h0 : HasDerivAt (fun s : ℝ => (u + s • w) 0) (w 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (u 0)
  have h1 : HasDerivAt (fun s : ℝ => (u + s • w) 1) (w 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (u 1)
  apply hasDerivAt_pi.2
  intro k
  fin_cases k
  · convert ((h0.pow 2).add (h1.pow 2)).neg.div_const 2 using 1 <;>
      norm_num [bowl] <;> first | rfl | ring
  · exact h0
  · exact h1
  · exact hasDerivAt_const _ _

theorem bowlEll_contDiffAt (ε : ℝ) : ContDiffAt ℝ 1 (bowlEll ε) 0 := by
  have hs : ContDiffAt ℝ 1 sphS 0 := (sphS_contDiffAt rr_zero_pos).of_le (by norm_num)
  apply contDiffAt_pi.2
  intro k
  fin_cases k
  · exact contDiffAt_const
  · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt.neg
  · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt.neg
  · simpa [bowlEll, sphS, rr] using (contDiffAt_pi.1 hs (3 : Fin 4)).const_smul ε

theorem bowlEll_fderiv_zero (ε : ℝ) (w : Fin 2 → ℝ) :
    fderiv ℝ (bowlEll ε) 0 w = ![0, -w 0, -w 1, 0] := by
  apply fderiv_apply_of_line ((bowlEll_contDiffAt ε).differentiableAt (by norm_num))
  have hS := hasDerivAt_line ((sphS_contDiffAt rr_zero_pos).differentiableAt (by norm_num)) w
  rw [sphS_fderiv_zero] at hS
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (rr (0 + s • w))) 0 0 := by
    simpa [sphS, rr] using hasDerivAt_pi.1 hS (3 : Fin 4)
  apply hasDerivAt_pi.2
  intro k
  fin_cases k
  · exact hasDerivAt_const _ _
  · convert ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).neg using 1 <;>
      first | rfl | (simp [bowlEll] <;> funext s <;> rfl)
  · convert ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).neg using 1 <;>
      first | rfl | (simp [bowlEll] <;> funext s <;> rfl)
  · simpa [bowlEll] using hsqrt.const_mul ε

theorem bowl_normal {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsNullNormalSurfaceAt Smink bowl (bowlEll ε) 0 := by
  refine ⟨Eventually.of_forall fun _ => by rw [chartAt_E4]; exact mem_univ _, ?_,
    bowlEll_contDiffAt ε, ?_, ?_, ?_⟩
  · rw [surfRead_E4]
    exact bowl_contDiff.contDiffAt
  · intro w hw
    rw [gBase_E4, surfTan_E4, bowl_fderiv, Minkowski.eta_apply]
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [Pi.zero_apply, zero_mul, add_zero, neg_zero, vec4_zero, vec4_one,
      vec4_two, vec4_three, mul_zero]
    rcases hw' with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 0)]
  · filter_upwards [eventually_rr_pos] with u hu
    rw [surfRead_E4]
    refine ⟨?_, fun w => ?_⟩
    · change Minkowski.eta (bowlEll ε u) (bowlEll ε u) = 0
      rw [Minkowski.eta_apply]
      have hs := Real.sq_sqrt hu.le
      simp only [bowlEll, vec4_zero, vec4_one, vec4_two, vec4_three, neg_mul_neg]
      rw [show (ε * Real.sqrt (rr u)) * (ε * Real.sqrt (rr u)) = ε ^ 2 * rr u by
        calc
          _ = ε ^ 2 * Real.sqrt (rr u) ^ 2 := by ring
          _ = _ := by rw [hs]]
      rw [hε]
      dsimp [rr]
      ring
    · change Minkowski.eta (bowlEll ε u) (fderiv ℝ bowl u w) = 0
      rw [bowl_fderiv, Minkowski.eta_apply]
      simp [bowlEll]
  · intro h
    have := congrFun h 0
    norm_num [bowlEll] at this

theorem bowl_orthonormal : IsOrthonormalTangent Smink bowl 0 uStd := by
  intro a b
  rw [gBase_E4, surfTan_E4, surfTan_E4, bowl_fderiv, bowl_fderiv, Minkowski.eta_apply]
  fin_cases a <;> fin_cases b <;> norm_num [uStd, Pi.single_apply, Fin.ext_iff]

theorem bowl_expansion (ε : ℝ) : nullExpansion Smink bowl (bowlEll ε) 0 uStd = -2 := by
  have hchi : chiMat Smink bowl (bowlEll ε) 0 uStd = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    simp only [chiMat, chiForm, gBase_E4, surfTan_E4, nullWeingarten_E4,
      bowl_fderiv, bowlEll_fderiv_zero, Minkowski.eta_apply]
    fin_cases a <;> fin_cases b <;> norm_num [uStd, Pi.single_apply, Fin.ext_iff]
  rw [nullExpansion, hchi]
  norm_num [Matrix.trace]

theorem bowl_future (ε : ℝ) : Smink.IsFutureVecC2 (bowl 0) (bowlEll ε 0) := by
  change Minkowski.eta (ev 0) (bowlEll ε 0) < 0
  norm_num [Minkowski.eta_apply, ev, bowlEll, Pi.single_apply, Fin.ext_iff]

/-- A concrete nonempty instance of all repaired local trapped-point premises. -/
noncomputable def bowlTrappedPoint : C2SelectedFutureTrappedPoint Smink where
  σ := bowl
  ellPlus := bowlEll 1
  ellMinus := bowlEll (-1)
  u₀ := 0
  frame := uStd
  plus_normal := bowl_normal (by norm_num)
  minus_normal := bowl_normal (by norm_num)
  orthonormal := bowl_orthonormal
  plus_future := bowl_future 1
  minus_future := bowl_future (-1)
  different_rays := by
    intro a _ ha
    have h0 := congrFun ha 0
    have h3 := congrFun ha 3
    norm_num [bowlEll, rr] at h0 h3
    linarith
  plus_contracting := by rw [bowl_expansion]; norm_num
  minus_contracting := by rw [bowl_expansion]; norm_num

theorem selected_future_trapped_point_nonempty :
    Nonempty (C2SelectedFutureTrappedPoint Smink) := ⟨bowlTrappedPoint⟩

/-- The chosen normal has its actual maximal affine domain equal to ℝ.  Its local trapping
therefore produces a focal point, rather than incompleteness of Minkowski space. -/
theorem bowl_normal_domain (ε : ℝ) : normalDom Smink bowl (bowlEll ε) 0 = univ := by
  let G : ℝ → E4 := fun t => bowl 0 + t • bowlEll ε 0
  have hg := line_geod (bowl 0) (bowlEll ε 0)
  have hv : vel (E := E4) G 0 = bowlEll ε 0 := by
    rw [vel_E4]
    have hd : HasDerivAt G (bowlEll ε 0) 0 := by
      simpa [G] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (bowlEll ε 0)).const_add (bowl 0))
    exact hd.deriv
  obtain ⟨hsub, _⟩ := (Smink.maxGeo_spec (bowl 0) (bowlEll ε 0) 0).2.2.2.2 G univ hg
    (mem_univ 0) (by simp [G]) hv
  exact eq_univ_of_univ_subset hsub

theorem bowl_focal_certificate :
    ∃ J : Fin 2 → ℝ → E4, IsSurfaceJacobi Smink bowl (bowlEll 1) 0 uStd J ∧
      Nonempty (C2FocalTimeCertificate (S := Smink) 2 bowl (bowlEll 1) 0 uStd J) := by
  have hRic : Smink.C2RicciConvergence := by
    intro x v _
    change 0 ≤ Minkowski.minkowski.toC2.ricci x v v
    have hz : Minkowski.minkowski.toC2.ricci x v v = 0 := Minkowski.minkowski_ricci x v v
    exact hz.symm.le
  have hdim : Module.finrank ℝ E4 = 4 := by simp [Minkowski.E4]
  rcases bowlTrappedPoint.finite_end_or_focal hdim hRic with ⟨T, _, hlt⟩ | hf
  · have hD := bowl_normal_domain 1
    have hT : T ∈ normalDom Smink bowl (bowlEll 1) 0 := by rw [hD]; exact mem_univ _
    exact ((lt_irrefl T) (hlt T hT)).elim
  · exact hf

/-- A further legacy regression: the old compact-carrier predicate even admits a singleton
whose local surface is unrelated to the carrier away from its base point.  The faithful
`C2EmbeddedCarrierChart.image_eq` added in this round is deliberately absent from that predicate.
-/
noncomputable def legacyBowlSingleton : C2TrappedSurfaceData Smink where
  carrier := {bowl 0}
  nonempty := singleton_nonempty _
  closed := isClosed_singleton
  compact := isCompact_singleton
  local_trapped := by
    intro x hx
    have hx' : x = bowl 0 := mem_singleton_iff.mp hx
    subst x
    exact ⟨bowl, bowlEll 1, bowlEll (-1), 0, uStd, rfl,
      bowlTrappedPoint.plus_normal, bowlTrappedPoint.minus_normal,
      bowl_orthonormal, bowlTrappedPoint.plus_contracting, bowlTrappedPoint.minus_contracting⟩

end SingularityLab.Geometry.C2OrientedControl
