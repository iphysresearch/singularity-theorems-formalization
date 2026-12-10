import SingularityLab.Geometry.SG30Spec
import SingularityLab.Geometry.SG29Reparam
import SingularityLab.Geometry.C2Along

/-!
# SG-30 §6: the positive-multiple parameter bridge of actual Jacobi fields and conjugacy

For `γ̂(s) = γ(l s)` and `Ĵ(s) = J(l s)`: the representative of `Ĵ` in a fixed chart is the
representative of `J` composed with `s ↦ l s`, so the actual covariant derivative along the curve
scales by `l` (`D_sĴ = l · (D_tJ)(l s)`, chain rule for `deriv` and linearity of the Christoffel map
in the velocity slot), the curvature term `R(Ĵ, γ̂′)γ̂′` scales by `l²` (bilinearity in the two
velocity slots), hence the Jacobi equation, its fixed-chart regularity and point-point conjugacy are
transported (`(a, b) ↦ (a/l, b/l)`, the start covariant derivative stays nonzero).  The existing
`C²` affine bridges (`vel_comp_affine_local`, `IsSpacetimeGeodesic.comp_affine'`) only cover the curve
and its velocity; the Jacobi/covariant/conjugacy part is proved here.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG30Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- the actual covariant derivative along `γ̂(s) = γ(l s)` of `Ĵ(s) = J(l s)`. -/
theorem covDA_comp_mul (γ : ℝ → X) (J : ℝ → E) (l s : ℝ) :
    S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s) := by
  set e := chartAt E (γ (l * s)) with he
  have h1 : deriv (rep e (fun r => γ (l * r)) (fun r => J (l * r))) s
      = l • deriv (rep e γ J) (l * s) := by
    show deriv (fun r => rep e γ J (l * r)) s = _
    exact deriv_comp_mul_left l (rep e γ J) s
  have h2 : deriv (fun r => e (γ (l * r))) s = l • deriv (fun r => e (γ r)) (l * s) := by
    show deriv (fun r => (fun u => e (γ u)) (l * r)) s = _
    exact deriv_comp_mul_left l (fun u => e (γ u)) s
  show (S.met (γ (l * s))).covD (fun r => e (γ (l * r)))
      (rep e (fun r => γ (l * r)) (fun r => J (l * r))) s
    = l • (S.met (γ (l * s))).covD (fun r => e (γ r)) (rep e γ J) (l * s)
  simp only [LorentzMetricC2.covD]
  rw [h1, h2, map_smul, smul_apply, smul_add]
  rfl

/-- the actual curvature term scales by `l²` in the two velocity slots. -/
theorem riem_smul_smul (M : LorentzMetricC2 E) (x u v w : E) (l : ℝ) :
    M.riem x u (l • v) (l • w) = (l * l) • M.riem x u v w := by
  simp only [LorentzMetricC2.riem, map_smul, smul_apply, smul_sub, smul_add, smul_smul]

/-- §6 **positive-multiple parameter bridge**. -/
theorem conjugateScaleProps : ConjugateScaleProps S := by
  intro γ I l hl hγ
  have hl0 : l ≠ 0 := hl.ne'
  -- the geodesic
  have hgeo : S.IsSpacetimeGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) := by
    have h := hγ.comp_affine' (S := S) hl0 0
    simpa using h
  -- velocity of the rescaled curve
  have hvel : ∀ s, vel (E := E) (fun r => γ (l * r)) s = l • vel (E := E) γ (l * s) := by
    intro s
    have h := vel_comp_affine_local (E := E) (X := X) γ l 0 s
    simpa using h
  have hcov : ∀ (J : ℝ → E) (s : ℝ),
      S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s) :=
    fun J s => S.covDA_comp_mul γ J l s
  -- fixed-chart regularity transports
  have hdiff : ∀ (W : ℝ → E) (s : ℝ), AlongDiffAt γ W (l * s) →
      AlongDiffAt (fun r => γ (l * r)) (fun r => W (l * r)) s := by
    intro W s hW
    unfold AlongDiffAt at hW ⊢
    show DifferentiableAt ℝ (fun r => rep (chartAt E (γ (l * s))) γ W (l * r)) s
    exact hW.comp s ((differentiableAt_id.const_mul l))
  have hjac : ∀ J : ℝ → E, S.IsJacobiAlong γ J I →
      S.IsJacobiAlong (fun r => γ (l * r)) (fun r => J (l * r)) ((fun s => l * s) ⁻¹' I) := by
    intro J hJ s hs
    obtain ⟨⟨hd1, hd2⟩, heq⟩ := hJ (l * s) hs
    have hcovfun : S.covDA (fun r => γ (l * r)) (fun r => J (l * r))
        = fun r => l • S.covDA γ J (l * r) := by
      funext r; exact hcov J r
    have hd2' : AlongDiffAt γ (fun t => l • S.covDA γ J t) (l * s) := by
      unfold AlongDiffAt at hd2 ⊢
      have : rep (chartAt E (γ (l * s))) γ (fun t => l • S.covDA γ J t)
          = fun t => l • rep (chartAt E (γ (l * s))) γ (S.covDA γ J) t := by
        funext t; exact rep_smul _ γ l (S.covDA γ J) t
      rw [this]; exact hd2.const_smul l
    refine ⟨⟨hdiff J s hd1, ?_⟩, ?_⟩
    · rw [hcovfun]; exact hdiff (fun t => l • S.covDA γ J t) s hd2'
    · rw [hcovfun, hcov (fun t => l • S.covDA γ J t) s]
      have hsm : S.covDA γ (fun t => l • S.covDA γ J t) (l * s)
          = l • S.covDA γ (S.covDA γ J) (l * s) := S.covDA_smul l hd2
      rw [hsm]
      show l • l • S.covDA γ (S.covDA γ J) (l * s)
          + (S.met (γ (l * s))).riem (chartAt E (γ (l * s)) (γ (l * s))) (J (l * s))
            (vel (fun r => γ (l * r)) s) (vel (fun r => γ (l * r)) s) = 0
      rw [hvel s, riem_smul_smul, smul_smul, ← smul_add]
      have : S.covDA γ (S.covDA γ J) (l * s) + S.riemA γ J (vel γ) (vel γ) (l * s) = 0 := heq
      show (l * l) • (S.covDA γ (S.covDA γ J) (l * s) + S.riemA γ J (vel γ) (vel γ) (l * s)) = 0
      rw [this, smul_zero]
  refine ⟨hgeo, hcov, hjac, ?_⟩
  intro a b hconj
  obtain ⟨-, haI, hbI, hab, J, hJ, hJa, hJda, hJb⟩ := hconj
  have hla : l * (a / l) = a := by field_simp
  have hlb : l * (b / l) = b := by field_simp
  refine ⟨hgeo, ?_, ?_, ?_, fun r => J (l * r), hjac J hJ, ?_, ?_, ?_⟩
  · show l * (a / l) ∈ I; rw [hla]; exact haI
  · show l * (b / l) ∈ I; rw [hlb]; exact hbI
  · exact div_lt_div_of_pos_right hab hl
  · show J (l * (a / l)) = 0; rw [hla]; exact hJa
  · rw [hcov, hla]; exact smul_ne_zero hl0 hJda
  · show J (l * (b / l)) = 0; rw [hlb]; exact hJb

end LorentzSpacetimeC2

end SingularityLab.Geometry
