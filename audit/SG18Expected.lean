import SingularityLab

/-!
# SG-18: the fixed expected types (contract §4–§6)

Each `example` states the **complete** expected type of an SG-18 target and closes it by an
application of the production theorem (exact-type check by application, not a name check).

Checkpoint discipline and a **disclosed ordering deviation**: the statements below were fixed in
`scratch/sg18/sg18_expected_types.lean` and elaborated (51 entries, rc=0) on 2026-11-03 +08; the
core proof modules `C2ChartDefs`/`C2Chart` had already been compiled at that point (they were
developed first because the public API had to exist to state the types).  Every entry was then
checked line by line against the production statement with no weakening; the only syntactic
difference is writing `fun s => φ (c s)` where the contract writes `φ ∘ c`, which is
definitionally equal.  This deviation is recorded in the SG-18 handoff and is **not** inherited by
later rounds.

Groups: A pulled-back metric and connection (§4.1–4.2), B covariant derivative and geodesics
(§4.3), C Riemann/Ricci (§4.4), D old smooth one-way bridge (§4.5), E the strict `C³` shear
(§5.1), F flat control (§5.2), G strict `C²` control (§5.3).
-/

set_option linter.unusedVariables false

open Set Filter Topology


namespace SingularityLab

namespace SG18Expected

open _root_.SingularityLab.Geometry

set_option maxSynthPendingDepth 2
set_option linter.unusedVariables false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### A: pulled-back metric and connection (contract §4.1–4.2) -/

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) :
    ContDiffOn ℝ 2 (fun z => LorentzMetricC2.ChartMapC3.pullForm (M.g (C.φ z))
      (fderiv ℝ C.φ z)) C.V := by
  exact C.contDiffOn_pullForm

noncomputable example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) :
    LorentzMetricC2 E := by
  exact C.pullback

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) (y u v : E) :
    C.pullback.g y u v = M.g (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  exact C.pullback_g y u v

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {y : E} (hy : y ∈ C.V) :
    C.pullback.Γ y = C.chris y := by
  exact C.Γ_pullback hy

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {y : E} (hy : y ∈ C.V)
    (u v : E) :
    fderiv ℝ C.φ y (C.pullback.Γ y u v) =
      fderiv ℝ (fderiv ℝ C.φ) y u v +
        M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) := by
  exact C.Γ_pullback_apply hy u v

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) (y u v : E) :
    C.chris y u v = (fderiv ℝ C.φ y).inverse
      (fderiv ℝ (fderiv ℝ C.φ) y u v +
        M.Γ (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v)) := by
  exact C.chris_apply y u v

/-! ### B: covariant derivative and geodesics (contract §4.3) -/

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {c Vf : ℝ → E} {t : ℝ}
    (hc : c t ∈ C.V) (hcd : DifferentiableAt ℝ c t) (hVd : DifferentiableAt ℝ Vf t) :
    M.covD (fun s => C.φ (c s)) (fun s => fderiv ℝ C.φ (c s) (Vf s)) t =
      fderiv ℝ C.φ (c t) (C.pullback.covD c Vf t) := by
  exact C.covD_pullback hc hcd hVd

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {c : ℝ → E} {I : Set ℝ}
    (h : C.pullback.IsGeodesic c I) :
    M.IsGeodesic (fun s => C.φ (c s)) I := by
  exact C.isGeodesic_comp h

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {c : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (hne : I.Nonempty)
    (hcV : ∀ t ∈ I, c t ∈ C.V) (hc2 : ContDiffOn ℝ 2 c I)
    (h : M.IsGeodesic (fun s => C.φ (c s)) I) :
    C.pullback.IsGeodesic c I := by
  exact C.isGeodesic_of_comp hI hIc hne hcV hc2 h

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {c : ℝ → E} {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) (hne : I.Nonempty)
    (hcV : ∀ t ∈ I, c t ∈ C.V) (hc2 : ContDiffOn ℝ 2 c I) :
    C.pullback.IsGeodesic c I ↔ M.IsGeodesic (fun s => C.φ (c s)) I := by
  exact C.isGeodesic_iff hI hIc hne hcV hc2

/-! ### C: Riemann and Ricci (contract §4.4) -/

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {y : E} (hy : y ∈ C.V)
    (u v w : E) :
    fderiv ℝ C.φ y (C.pullback.riem y u v w) =
      M.riem (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  exact C.riem_pullback hy u v w

example (M : LorentzMetricC2 E) (C : LorentzMetricC2.ChartMapC3 M) {y : E} (hy : y ∈ C.V)
    (v w : E) :
    C.pullback.ricci y v w = M.ricci (C.φ y) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by
  exact C.ricci_pullback hy v w

/-! ### D: old smooth one-way bridge (contract §4.5) -/

noncomputable example (M : LorentzMetric E) (C : M.ChartMap) : M.toC2.ChartMapC3 := by
  exact C.toC3

example (M : LorentzMetric E) (C : M.ChartMap) :
    C.toC3.pullback.U = C.pullback.toC2.U := by
  exact C.bridge_U M

example (M : LorentzMetric E) (C : M.ChartMap) (y u v : E) :
    C.toC3.pullback.g y u v = C.pullback.toC2.g y u v := by
  exact C.bridge_g M y u v

example (M : LorentzMetric E) (C : M.ChartMap) (y : E) :
    C.toC3.pullback.Γ y = C.pullback.toC2.Γ y := by
  exact C.bridge_Γ M y

example (M : LorentzMetric E) (C : M.ChartMap) (y u v w : E) :
    C.toC3.pullback.riem y u v w = C.pullback.toC2.riem y u v w := by
  exact C.bridge_riem M y u v w

example (M : LorentzMetric E) (C : M.ChartMap) (y v w : E) :
    C.toC3.pullback.ricci y v w = C.pullback.toC2.ricci y v w := by
  exact C.bridge_ricci M y v w

example (M : LorentzMetric E) (C : M.ChartMap) (c Vf : ℝ → E) (t : ℝ) :
    C.toC3.pullback.covD c Vf t = C.pullback.toC2.covD c Vf t := by
  exact C.bridge_covD M c Vf t

example (M : LorentzMetric E) (C : M.ChartMap) (γ : ℝ → E) (I : Set ℝ) :
    C.toC3.pullback.IsGeodesic γ I ↔ C.pullback.toC2.IsGeodesic γ I := by
  exact C.bridge_isGeodesic_iff M γ I

/-! ### E: the strict `C³` shear (contract §5.1) -/

example (t : ℝ) : HasDerivAt Shear.h (Shear.dh t) t := by
  exact Shear.hasDerivAt_h t

example (t : ℝ) : HasDerivAt Shear.dh (Shear.ddh t) t := by
  exact Shear.hasDerivAt_dh t

example (t : ℝ) : HasDerivAt Shear.ddh (Shear.dddh t) t := by
  exact Shear.hasDerivAt_ddh t

example : ContDiff ℝ 3 Shear.h := by
  exact Shear.contDiff_h

example : ¬ ContDiffAt ℝ 4 Shear.h 0 := by
  exact Shear.not_contDiffAt_four_h

example : ContDiff ℝ 3 Shear.Phi := by
  exact Shear.contDiff_Phi

example : ¬ ContDiffAt ℝ 4 Shear.Phi 0 := by
  exact Shear.not_contDiffAt_four_Phi

example (y : Shear.E4) : (Shear.L y).IsInvertible := by
  exact Shear.invertible_L y

example (y : Shear.E4) : fderiv ℝ Shear.Phi y = Shear.L y := by
  exact Shear.fderiv_Phi y

example (y u v : Shear.E4) :
    fderiv ℝ (fderiv ℝ Shear.Phi) y u v = (Shear.ddh (y 0) * u 0 * v 0) • Shear.ev 1 := by
  exact Shear.fderiv_fderiv_Phi_apply y u v

example (y u v : Shear.E4) :
    fderiv ℝ (fderiv ℝ Shear.Phi) y u v = fderiv ℝ (fderiv ℝ Shear.Phi) y v u := by
  exact Shear.D2Phi_symm y u v

example (s : ℝ) : HasDerivAt Shear.c (Shear.ev 0 - (Shear.dh s) • Shear.ev 1) s := by
  exact Shear.hasDerivAt_c s

example (s : ℝ) : Shear.Phi (Shear.c s) = s • Shear.ev 0 := by
  exact Shear.Phi_c s

example (s : ℝ) : fderiv ℝ Shear.Phi (Shear.c s) (deriv Shear.c s) = Shear.ev 0 := by
  exact Shear.deriv_Phi_at_c s

example : ContDiff ℝ 3 Shear.c := by
  exact Shear.contDiff_c

/-! ### F: flat control (contract §5.2) -/

example (y u v : ShearFlat.E4) :
    ShearFlat.chart.pullback.g y u v =
      -(u 0 * v 0) + (u 1 + Shear.dh (y 0) * u 0) * (v 1 + Shear.dh (y 0) * v 0)
        + u 2 * v 2 + u 3 * v 3 := by
  exact ShearFlat.pullback_g_apply y u v

example (t : ℝ) :
    ShearFlat.chart.pullback.g (t • (Shear.ev 0 : ShearFlat.E4)) (Shear.ev 0) (Shear.ev 1) =
      4 * |t| ^ 3 := by
  exact ShearFlat.pullback_first t

example : ¬ ContDiffAt ℝ 3 ShearFlat.chart.pullback.g 0 := by
  exact ShearFlat.not_contDiffAt_three_pullback

example (y u v : ShearFlat.E4) :
    ShearFlat.chart.pullback.Γ y u v =
      (12 * (y 0 * |y 0|) * (u 0 * v 0)) • Shear.ev 1 := by
  exact ShearFlat.Γ_pullback_apply_flat y u v

example : ShearFlat.chart.pullback.Γ (Shear.ev 0) (Shear.ev 0) (Shear.ev 0) =
    12 • Shear.ev 1 := by
  exact ShearFlat.Γ_pullback_e0

example (y u v w : ShearFlat.E4) : ShearFlat.chart.pullback.riem y u v w = 0 := by
  exact ShearFlat.riem_pullback_zero y u v w

example (y v w : ShearFlat.E4) : ShearFlat.chart.pullback.ricci y v w = 0 := by
  exact ShearFlat.ricci_pullback_zero y v w

example : ShearFlat.chart.pullback.IsGeodesic Shear.c (Ioo (-1) 1) := by
  exact ShearFlat.c_isGeodesic

example (s : ℝ) : ShearFlat.chart.pullback.g (Shear.c s) (deriv Shear.c s) (deriv Shear.c s)
    = -1 := by
  exact ShearFlat.g_velocity s

/-! ### G: strict `C²` control (contract §5.3) -/

example (y u v : ShearStrict.E4) :
    ShearStrict.chart.pullback.g y u v =
      -(u 0 * v 0) + StrictC2.a (y 0) ^ 2 * ((u 1 + Shear.dh (y 0) * u 0) *
        (v 1 + Shear.dh (y 0) * v 0)) + u 2 * v 2 + u 3 * v 3 := by
  exact ShearStrict.pullback_g_apply y u v

example (t : ℝ) :
    ShearStrict.chart.pullback.g (t • (Shear.ev 0 : ShearStrict.E4)) (Shear.ev 1) (Shear.ev 1)
      = (1 + |t| ^ 3) ^ 2 := by
  exact ShearStrict.pullback_e1e1 t

example : ¬ ContDiffAt ℝ 3 ShearStrict.chart.pullback.g 0 := by
  exact ShearStrict.not_contDiffAt_three_pullback

example : ShearStrict.chart.pullback.IsGeodesic Shear.c (Ioo (-1) 1) := by
  exact ShearStrict.c_isGeodesic

example (s : ℝ) :
    ShearStrict.chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s)
      = -(6 * |s|) / (1 + |s| ^ 3) := by
  exact ShearStrict.ricci_curve s

example : Continuous fun s : ℝ =>
    ShearStrict.chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s) := by
  exact ShearStrict.continuous_ricci_curve

example : ¬ DifferentiableAt ℝ (fun s : ℝ =>
    ShearStrict.chart.pullback.ricci (Shear.c s) (deriv Shear.c s) (deriv Shear.c s)) 0 := by
  exact ShearStrict.not_differentiableAt_ricci_curve

end SG18Expected

end SingularityLab
