import SingularityLab

/-!
# SG-17: the fixed expected types

Each `example` states the **complete** expected type of an SG-17 target and closes it by an
application of the production theorem (exact-type check, not a name check).

Checkpoint discipline: the statements were elaborated as `example … : Prop := …` in
`scratch/sg17_expected_types.lean` (checkpoint C1, commit `d7c2e1c`, 47 entries) before any
SG-17 proof module existed; no revision (R0).  This file is the mechanical conversion
(`scratch/sg17/gen/gen_expected.py`).  Groups: A connection (contract §4.1), B curvature (§4.2),
C geodesic IVP (§4.3), D one-way smooth ⇒ C² bridge (§4.4), E strict C² control (§5).
Core statements (A–C) quantify over an arbitrary finite-dimensional `E` and arbitrary
`M : LorentzMetricC2 E`; some hypotheses (e.g. `hx` in `Γ_unique`) are part of the stated
interface even where Lean could infer them, hence `linter.unusedVariables` is off.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedVariables false

open Set Filter Topology

namespace SingularityLab

namespace SG17Expected

open _root_.SingularityLab.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### A: the constructed Levi-Civita connection (contract §4.1) -/

-- ⟶ LorentzMetricC2.g_Γ
example (M : LorentzMetricC2 E) {x : E} (hx : x ∈ M.U) (u v w : E) :
    M.g x (M.Γ x u v) w =
      (1 / 2) * (fderiv ℝ M.g x u v w + fderiv ℝ M.g x v u w - fderiv ℝ M.g x w u v) :=
  Geometry.LorentzMetricC2.g_Γ M hx u v w

-- ⟶ LorentzMetricC2.Γ_symm
example (M : LorentzMetricC2 E) {x : E} (hx : x ∈ M.U) (u v : E) :
    M.Γ x u v = M.Γ x v u :=
  Geometry.LorentzMetricC2.Γ_symm M hx u v

-- ⟶ LorentzMetricC2.compat
example (M : LorentzMetricC2 E) {x : E} (hx : x ∈ M.U) (z v w : E) :
    fderiv ℝ M.g x z v w = M.g x (M.Γ x z v) w + M.g x v (M.Γ x z w) :=
  Geometry.LorentzMetricC2.compat M hx z v w

-- ⟶ LorentzMetricC2.Γ_unique
example (M : LorentzMetricC2 E) {x : E} (hx : x ∈ M.U) (C : E →L[ℝ] E →L[ℝ] E)
    (hCs : ∀ u v, C u v = C v u)
    (hCc : ∀ z v w, fderiv ℝ M.g x z v w = M.g x (C z v) w + M.g x v (C z w)) :
    C = M.Γ x :=
  Geometry.LorentzMetricC2.Γ_unique M hx C hCs hCc

-- ⟶ LorentzMetricC2.contDiffOn_inverse_g
example (M : LorentzMetricC2 E) :
    ContDiffOn ℝ 2 (fun y => (M.g y).inverse) M.U :=
  Geometry.LorentzMetricC2.contDiffOn_inverse_g M

-- ⟶ LorentzMetricC2.contDiffOn_fderiv_g
example (M : LorentzMetricC2 E) :
    ContDiffOn ℝ 1 (fderiv ℝ M.g) M.U :=
  Geometry.LorentzMetricC2.contDiffOn_fderiv_g M

-- ⟶ LorentzMetricC2.contDiffOn_Γ
example (M : LorentzMetricC2 E) :
    ContDiffOn ℝ 1 M.Γ M.U :=
  Geometry.LorentzMetricC2.contDiffOn_Γ M

/-! ### B: curvature of the same connection (contract §4.2) -/

-- ⟶ LorentzMetricC2.riem_eq_nabla
example (M : LorentzMetricC2 E) {x : E} {X Y Z : E → E} (hx : x ∈ M.U)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x) :
    M.nabla X (M.nabla Y Z) x - M.nabla Y (M.nabla X Z) x -
        M.nabla (VectorField.lieBracket ℝ X Y) Z x =
      M.riem x (X x) (Y x) (Z x) :=
  Geometry.LorentzMetricC2.riem_eq_nabla M hx hX hY hZ

-- ⟶ LorentzMetricC2.ricci_eq_trace
example (M : LorentzMetricC2 E) (x v w : E) :
    M.ricci x v w = LinearMap.trace ℝ E (M.riemOp x v w) :=
  Geometry.LorentzMetricC2.ricci_eq_trace M x v w

-- ⟶ LorentzMetricC2.continuousOn_fderiv_Γ
example (M : LorentzMetricC2 E) :
    ContinuousOn (fderiv ℝ M.Γ) M.U :=
  Geometry.LorentzMetricC2.continuousOn_fderiv_Γ M

-- ⟶ LorentzMetricC2.continuousOn_riem
example (M : LorentzMetricC2 E) :
    ContinuousOn (fun p : E × E × E × E => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ univ) :=
  Geometry.LorentzMetricC2.continuousOn_riem M

-- ⟶ LorentzMetricC2.continuousOn_ricci
example (M : LorentzMetricC2 E) :
    ContinuousOn (fun p : E × E × E => M.ricci p.1 p.2.1 p.2.2) (M.U ×ˢ univ) :=
  Geometry.LorentzMetricC2.continuousOn_ricci M

/-! ### C: the actual geodesic initial value problem (contract §4.3) -/

-- ⟶ LorentzMetricC2.contDiffOn_geodesicField
example (M : LorentzMetricC2 E) :
    ContDiffOn ℝ 1 M.geodesicField (M.U ×ˢ univ) :=
  Geometry.LorentzMetricC2.contDiffOn_geodesicField M

-- ⟶ LorentzMetricC2.exists_lipschitzOnWith_geodesicField
example (M : LorentzMetricC2 E) {q : E × E} (hq : q ∈ M.U ×ˢ (univ : Set E)) :
    ∃ K : NNReal, ∃ s ∈ 𝓝 q, LipschitzOnWith K M.geodesicField s :=
  Geometry.LorentzMetricC2.exists_lipschitzOnWith_geodesicField M hq

-- ⟶ LorentzMetricC2.IsGeodesic.hasDerivAt_prod
example (M : LorentzMetricC2 E) {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (M.geodesicField (γ t, deriv γ t)) t :=
  Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_prod h ht

-- ⟶ LorentzMetricC2.exists_geodesic
example (M : LorentzMetricC2 E) {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → E, γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) :=
  Geometry.LorentzMetricC2.exists_geodesic M hx v₀ t₀

-- ⟶ LorentzMetricC2.IsGeodesic.eqOn
example (M : LorentzMetricC2 E) {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ} (h₁ : M.IsGeodesic γ₁ I₁)
    (h₂ : M.IsGeodesic γ₂ I₂) {t₀ : ℝ} (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂)
    (hx : γ₁ t₀ = γ₂ t₀) (hv : deriv γ₁ t₀ = deriv γ₂ t₀) :
    EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (deriv γ₁) (deriv γ₂) (I₁ ∩ I₂) :=
  Geometry.LorentzMetricC2.IsGeodesic.eqOn h₁ h₂ ht₁ ht₂ hx hv

-- ⟶ LorentzMetricC2.IsGeodesic.g_velocity_const
example (M : LorentzMetricC2 E) {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) :
    M.g (γ s) (deriv γ s) (deriv γ s) = M.g (γ t) (deriv γ t) (deriv γ t) :=
  Geometry.LorentzMetricC2.IsGeodesic.g_velocity_const h hs ht

/-! ### D: the one-way smooth ⇒ `C²` bridge (contract §4.4) -/

-- ⟶ LorentzMetric.toC2_U
example (M : LorentzMetric E) :
    M.toC2.U = M.U :=
  Geometry.LorentzMetric.toC2_U M

-- ⟶ LorentzMetric.toC2_g
example (M : LorentzMetric E) :
    M.toC2.g = M.g :=
  Geometry.LorentzMetric.toC2_g M

-- ⟶ LorentzMetric.toC2_Γ
example (M : LorentzMetric E) :
    M.toC2.Γ = M.Γ :=
  Geometry.LorentzMetric.toC2_Γ M

-- ⟶ LorentzMetric.toC2_nabla
example (M : LorentzMetric E) :
    M.toC2.nabla = M.nabla :=
  Geometry.LorentzMetric.toC2_nabla M

-- ⟶ LorentzMetric.toC2_riem
example (M : LorentzMetric E) :
    M.toC2.riem = M.riem :=
  Geometry.LorentzMetric.toC2_riem M

-- ⟶ LorentzMetric.toC2_ricci
example (M : LorentzMetric E) :
    M.toC2.ricci = M.ricci :=
  Geometry.LorentzMetric.toC2_ricci M

-- ⟶ LorentzMetric.toC2_covD
example (M : LorentzMetric E) :
    M.toC2.covD = M.covD :=
  Geometry.LorentzMetric.toC2_covD M

-- ⟶ LorentzMetric.toC2_geodesicField
example (M : LorentzMetric E) :
    M.toC2.geodesicField = M.geodesicField :=
  Geometry.LorentzMetric.toC2_geodesicField M

-- ⟶ LorentzMetric.isGeodesic_toC2_iff
example (M : LorentzMetric E) (γ : ℝ → E) (I : Set ℝ) :
    M.toC2.IsGeodesic γ I ↔ M.IsGeodesic γ I :=
  Geometry.LorentzMetric.isGeodesic_toC2_iff M γ I

-- ⟶ LorentzMetric.minkowski_toC2_control
example :
    (∀ x : Minkowski.E4, Minkowski.minkowski.toC2.Γ x = 0) ∧
      (∀ x v w : Minkowski.E4, Minkowski.minkowski.toC2.ricci x v w = 0) ∧
      Minkowski.minkowski.toC2.IsGeodesic Minkowski.timeline univ :=
  Geometry.LorentzMetric.minkowski_toC2_control

/-! ### E: the strict `C²` four-dimensional control (contract §5) -/

-- ⟶ StrictC2.metric_g
example :
    StrictC2.metric.g = StrictC2.g ∧ StrictC2.metric.U = univ :=
  Geometry.StrictC2.metric_g

-- ⟶ StrictC2.contDiff_g
example :
    ContDiff ℝ 2 StrictC2.g :=
  Geometry.StrictC2.contDiff_g

-- ⟶ StrictC2.isLorentzian_g
example (x : StrictC2.E4) :
    IsLorentzian (StrictC2.g x) :=
  Geometry.StrictC2.isLorentzian_g x

-- ⟶ StrictC2.a_pos
example (t : ℝ) :
    0 < StrictC2.a t :=
  Geometry.StrictC2.a_pos t

-- ⟶ StrictC2.not_contDiffAt_three_g
example :
    ¬ ContDiffAt ℝ 3 StrictC2.g 0 :=
  Geometry.StrictC2.not_contDiffAt_three_g

-- ⟶ StrictC2.not_contDiffOn_three_g
example :
    ∀ V ∈ 𝓝 (0 : StrictC2.E4), ¬ ContDiffOn ℝ 3 StrictC2.g V :=
  Geometry.StrictC2.not_contDiffOn_three_g

-- ⟶ StrictC2.hasDerivAt_a
example (t : ℝ) :
    HasDerivAt StrictC2.a (3 * t * |t|) t :=
  Geometry.StrictC2.hasDerivAt_a t

-- ⟶ StrictC2.hasDerivAt_da
example (t : ℝ) :
    HasDerivAt StrictC2.da (6 * |t|) t :=
  Geometry.StrictC2.hasDerivAt_da t

-- ⟶ StrictC2.Γ_eq
example (x u v : StrictC2.E4) :
    StrictC2.metric.Γ x u v =
      ![StrictC2.a (x 0) * StrictC2.da (x 0) * (u 1 * v 1),
        StrictC2.da (x 0) / StrictC2.a (x 0) * (u 0 * v 1 + u 1 * v 0), 0, 0] :=
  Geometry.StrictC2.Γ_eq x u v

-- ⟶ StrictC2.Γ_coord
example (x : StrictC2.E4) :
    StrictC2.metric.Γ x (StrictC2.ev 1) (StrictC2.ev 1) =
        (StrictC2.a (x 0) * StrictC2.da (x 0)) • StrictC2.ev 0 ∧
      StrictC2.metric.Γ x (StrictC2.ev 0) (StrictC2.ev 1) =
        (StrictC2.da (x 0) / StrictC2.a (x 0)) • StrictC2.ev 1 ∧
      StrictC2.metric.Γ x (StrictC2.ev 1) (StrictC2.ev 0) =
        (StrictC2.da (x 0) / StrictC2.a (x 0)) • StrictC2.ev 1 ∧
      ∀ i j : Fin 4, ¬(i = 1 ∧ j = 1) → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) →
        StrictC2.metric.Γ x (StrictC2.ev i) (StrictC2.ev j) = 0 :=
  Geometry.StrictC2.Γ_coord x

-- ⟶ StrictC2.Γ_nontrivial
example :
    StrictC2.metric.Γ (StrictC2.ev 0) (StrictC2.ev 1) (StrictC2.ev 1) = (6 : ℝ) • StrictC2.ev 0 ∧
      StrictC2.metric.Γ (StrictC2.ev 0) ≠ 0 :=
  Geometry.StrictC2.Γ_nontrivial

-- ⟶ StrictC2.fderiv_Γ_apply
example (x d u v : StrictC2.E4) :
    fderiv ℝ StrictC2.metric.Γ x d u v = StrictC2.DGam x d u v :=
  Geometry.StrictC2.fderiv_Γ_apply x d u v

-- ⟶ StrictC2.gam_isGeodesic
example :
    StrictC2.metric.IsGeodesic StrictC2.gam (Ioo (-1) 1) ∧ (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
      StrictC2.gam 0 = 0 ∧ (∀ s, deriv StrictC2.gam s = StrictC2.ev 0) ∧
      ∀ s, StrictC2.metric.g (StrictC2.gam s) (deriv StrictC2.gam s) (deriv StrictC2.gam s) = -1 :=
  Geometry.StrictC2.gam_isGeodesic

-- ⟶ StrictC2.gam_isGeodesic_univ
example :
    StrictC2.metric.IsGeodesic StrictC2.gam univ :=
  Geometry.StrictC2.gam_isGeodesic_univ

-- ⟶ StrictC2.eqOn_gam
example (γ : ℝ → StrictC2.E4) (I : Set ℝ) (h : StrictC2.metric.IsGeodesic γ I) (h0 : (0 : ℝ) ∈ I)
    (hx : γ 0 = 0) (hv : deriv γ 0 = StrictC2.ev 0) :
    EqOn γ StrictC2.gam I :=
  Geometry.StrictC2.eqOn_gam γ I h h0 hx hv

-- ⟶ StrictC2.ricci_e0
example (x : StrictC2.E4) :
    StrictC2.metric.ricci x (StrictC2.ev 0) (StrictC2.ev 0) =
      -(StrictC2.dda (x 0) / StrictC2.a (x 0)) :=
  Geometry.StrictC2.ricci_e0 x

-- ⟶ StrictC2.ricci_line
example (t : ℝ) :
    StrictC2.metric.ricci (t • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) =
      -(6 * |t|) / (1 + |t| ^ 3) :=
  Geometry.StrictC2.ricci_line t

-- ⟶ StrictC2.continuous_ricci_line
example :
    Continuous fun t : ℝ => StrictC2.metric.ricci (t • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0) :=
  Geometry.StrictC2.continuous_ricci_line

-- ⟶ StrictC2.not_differentiableAt_ricci_line
example :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ => StrictC2.metric.ricci (t • StrictC2.ev 0) (StrictC2.ev 0) (StrictC2.ev 0)) 0 :=
  Geometry.StrictC2.not_differentiableAt_ricci_line

end SG17Expected

end SingularityLab
