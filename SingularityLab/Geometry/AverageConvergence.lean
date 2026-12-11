import SingularityLab.Geometry.Completeness
import SingularityLab.Geometry.NullNormalPair
import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-05 B: null convergence and the timelike plateau-average condition on actual geodesics

Conventions are those of SG-02/SG-04 (signature `(−,+,+,+)`, `Ric(v,w) = tr(u ↦ R(u,v)w)`, read
in the preferred chart at each point; `ricA γ t = Ric(γ'(t), γ'(t))`).

* `NullRicciConvergence` (NCC): `Ric(v,v) ≥ 0` for every non-zero future **null** `v`
  (`CCone x v` and `g(v,v) = 0`).  Nothing is required of timelike vectors.
* `TimelikePlateauAverage`: for every **actual future-timelike affinely parametrised space-time
  geodesic defined on all of `ℝ`** (`IsSpacetimeGeodesic G univ`, `TCone (G t) (G'(t))` for all
  `t`), the function `r(t) = Ric(G'(t), G'(t))` satisfies `MatrixODE.PlateauAverageNonneg`
  (for all `t₀`, `ε > 0` there is `R₀ ≥ 1` with
  `∫_{t₀−2R}^{t₀+2R} plateau((t−t₀)/R)² r(t) dt ≥ −ε` for all `R ≥ R₀`).
  It constrains only complete timelike geodesics: in a space-time without any such geodesic it
  holds vacuously, so it can never by itself witness strictness of a full space-time package.
  It contains no structural field about conjugate points or solutions; it is a curvature integral
  condition only.

Bridges:
* `ricA_eq_chart`: the integrand is the Ricci form of the velocity read in **any** atlas chart.
* `ricA_comp_affine`, `plateauAverage_ricA_comp_affine_iff`: under `s ↦ a s + b` (`a ≠ 0`) the
  integrand scales by `a²` (quadratic Ricci) and the condition is unchanged (the integral variable
  scales linearly; `PlateauAverageNonneg` transports centre and width).
* `timelikePlateauAverage_iff_unit`: equivalently, it may be imposed on unit-speed complete
  future-timelike geodesics only.
* `NullRicciConvergence.rev`, `TimelikePlateauAverage.rev`: both are invariant under time
  reversal of the space-time.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Filter Topology Set MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

/-- The Ricci form is quadratic: `Ric(cv, cv) = c² Ric(v, v)`. -/
theorem ricci_smul_smul (M : LorentzMetric E) (x v : E) (c : ℝ) :
    M.ricci x (c • v) (c • v) = c ^ 2 * M.ricci x v v := by
  have h : M.riemOp x (c • v) (c • v) = (c * c) • M.riemOp x v v := by
    ext u
    simp only [LorentzMetric.riemOp_apply, LinearMap.smul_apply]
    exact M.riem_smul_smul x u v v c
  simp only [LorentzMetric.ricci, h, map_smul, smul_eq_mul]
  ring

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Null convergence condition (NCC)**: `Ric(v,v) ≥ 0` for every non-zero future null vector
(read in the preferred chart). -/
def NullRicciConvergence : Prop :=
  ∀ (x : X) (v : E), S.CCone x v → (S.met x).g (chartAt E x x) v v = 0 →
    0 ≤ (S.met x).ricci (chartAt E x x) v v

/-- **Timelike plateau-average condition**: along every future-timelike affinely parametrised
space-time geodesic defined on all of `ℝ`, `t ↦ Ric(G'(t), G'(t))` has non-negative
plateau-weighted asymptotic integral (`PlateauAverageNonneg`).  Vacuous when the space-time has
no complete timelike geodesic. -/
def TimelikePlateauAverage : Prop :=
  ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
    PlateauAverageNonneg (S.ricA G)

variable {S}

/-! ### Chart and parameter independence -/

/-- **Chart independence of the integrand**: `Ric(G', G')` read in the preferred chart equals
the Ricci form of the chart velocity in any atlas chart containing `G t`. -/
theorem ricA_eq_chart {G : ℝ → X} {t : ℝ} (hG : CurveDiffAt (E := E) G t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : G t ∈ e.source) :
    S.ricA G t = (S.metric e he).ricci (e (G t)) (deriv (fun s => e (G s)) t)
      (deriv (fun s => e (G s)) t) := by
  rw [← trD_vel hG he ht]
  have h := S.ricci_transition (chart_mem_atlas E (G t)) he
    (mem_transition_source (mem_chart_source E (G t)) ht) (vel G t) (vel G t)
  rwa [transition_apply_chart (mem_chart_source E (G t))] at h

/-- The averaged condition does not depend on the charts used to read `Ric(G',G')`: for any
choice of atlas charts `c t ∋ G t` the read-off function is the same. -/
theorem plateauAverage_ricA_iff_chart {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ)
    (c : ℝ → OpenPartialHomeomorph X E) (hc : ∀ t, c t ∈ atlas E X)
    (hcs : ∀ t, G t ∈ (c t).source) :
    PlateauAverageNonneg (S.ricA G) ↔ PlateauAverageNonneg fun t =>
      (S.metric (c t) (hc t)).ricci (c t (G t)) (deriv (fun s => c t (G s)) t)
        (deriv (fun s => c t (G s)) t) := by
  have : S.ricA G = fun t => (S.metric (c t) (hc t)).ricci (c t (G t))
      (deriv (fun s => c t (G s)) t) (deriv (fun s => c t (G s)) t) :=
    funext fun t => ricA_eq_chart (hG.curveDiffAt S (mem_univ t)) (hc t) (hcs t)
  rw [this]

/-- **Affine reparametrisation of the integrand**: `Ric` is quadratic in the velocity. -/
theorem ricA_comp_affine (G : ℝ → X) (a b s : ℝ) :
    S.ricA (fun u => G (a * u + b)) s = a ^ 2 * S.ricA G (a * s + b) := by
  simp only [ricA]
  rw [vel_comp_affine, LorentzMetric.ricci_smul_smul]

/-- **Parameter independence**: the averaged condition along `G` and along `s ↦ G(a s + b)`
(`a ≠ 0`; translations, positive rescalings and reversal) are equivalent. -/
theorem plateauAverage_ricA_comp_affine_iff (G : ℝ → X) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    PlateauAverageNonneg (S.ricA fun u => G (a * u + b)) ↔ PlateauAverageNonneg (S.ricA G) := by
  have : S.ricA (fun u => G (a * u + b)) = fun s => a ^ 2 * S.ricA G (a * s + b) :=
    funext fun s => ricA_comp_affine G a b s
  rw [this]
  exact plateauAverageNonneg_comp_affine_iff _ ha b

/-- A future-timelike complete geodesic, reparametrised by `s ↦ G(c s + b)` with `c > 0`, is again
a future-timelike complete geodesic. -/
theorem timelike_comp_affine {G : ℝ → X} (hG : S.IsSpacetimeGeodesic G univ)
    (hT : ∀ t, S.TCone (G t) (vel G t)) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    S.IsSpacetimeGeodesic (fun s => G (c * s + b)) univ ∧
      ∀ s, S.TCone (G (c * s + b)) (vel (fun u => G (c * u + b)) s) := by
  refine ⟨by simpa using hG.comp_affine S hc.ne' b, fun s => ?_⟩
  rw [vel_comp_affine]
  exact (hT _).smul S hc

/-- **Unit-speed form**: it suffices to impose the averaged condition on complete future-timelike
geodesics with `g(G', G') = −1`; every complete future-timelike geodesic is an affine
reparametrisation of one of them. -/
theorem timelikePlateauAverage_iff_unit : S.TimelikePlateauAverage ↔
    ∀ G : ℝ → X, S.IsSpacetimeGeodesic G univ → (∀ t, S.TCone (G t) (vel G t)) →
      (∀ t, S.gA G (vel G) (vel G) t = -1) → PlateauAverageNonneg (S.ricA G) := by
  refine ⟨fun h G hG hT _ => h G hG hT, fun h G hG hT => ?_⟩
  set q := S.gA G (vel G) (vel G) 0
  have hq : q < 0 := (hT 0).1
  set μ := Real.sqrt (-q)
  have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
  have hμ2 : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
  obtain ⟨hG', hT'⟩ := timelike_comp_affine hG hT (inv_pos.2 hμ) 0
  have hunit : ∀ s, S.gA (fun u => G (μ⁻¹ * u + 0)) (vel fun u => G (μ⁻¹ * u + 0))
      (vel fun u => G (μ⁻¹ * u + 0)) s = -1 := by
    intro s
    have hc := hG.gA_vel_const S (mem_univ (μ⁻¹ * s + 0)) (mem_univ 0)
    simp only [gA] at hc ⊢
    rw [vel_comp_affine, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hc]
    change μ⁻¹ * (μ⁻¹ * q) = -1
    field_simp
    linarith
  have := h _ hG' hT' hunit
  rwa [plateauAverage_ricA_comp_affine_iff G (inv_ne_zero hμ.ne') 0] at this

/-! ### Time reversal -/

theorem NullRicciConvergence.rev (h : S.NullRicciConvergence) : S.rev.NullRicciConvergence := by
  intro x v hv hnull
  rw [rev_met] at hnull ⊢
  have hnull' : (S.met x).g (chartAt E x x) (-v) (-v) = 0 := by
    simp only [map_neg, _root_.neg_apply, neg_neg]; exact hnull
  have := h x (-v) (S.rev_cCone.1 hv) hnull'
  rwa [show -v = (-1 : ℝ) • v by simp, LorentzMetric.ricci_smul_smul, neg_one_sq, one_mul] at this

theorem TimelikePlateauAverage.rev (h : S.TimelikePlateauAverage) :
    S.rev.TimelikePlateauAverage := by
  intro G hG hT
  have hG' : S.IsSpacetimeGeodesic (fun s => G ((-1) * s + 0)) univ := by
    simpa using (show S.IsSpacetimeGeodesic G univ from hG).comp_affine S
      (by norm_num : (-1 : ℝ) ≠ 0) 0
  have hT' : ∀ s, S.TCone (G ((-1) * s + 0)) (vel (fun u => G ((-1) * u + 0)) s) := by
    intro s
    rw [vel_comp_affine, neg_one_smul]
    exact S.rev_tCone.1 (hT _)
  have := h _ hG' hT'
  rw [plateauAverage_ricA_comp_affine_iff G (by norm_num : (-1 : ℝ) ≠ 0) 0] at this
  exact this

end LorentzSpacetime

end SingularityLab.Geometry
