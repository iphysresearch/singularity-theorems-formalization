import SingularityLab.Geometry.PlaneWaveCurvature
import SingularityLab.Geometry.AlongODE
import SingularityLab.Geometry.CausalCurve

/-!
# SG-07 C (geometry): space-time bridges and the affine `u` along every complete geodesic

For the actual space-time `S_q = spacetime q hq` (single global chart):

* every atlas reading of the metric is the constructed `metric q hq` (`spacetime_metric`), the
  preferred chart is the identity (`chartAt_eq`), `vel G = deriv G` (`vel_eq`), the time
  orientation is `τ` (`timeAt_eq`), and the actual curvature integrand along any curve is
  `S_q.ricA G t = q(Gᵘ(t)) (Gᵘ′(t))²` (`ricA_eq`, from `ricci_eq`);
* a curve is a space-time geodesic iff it is a geodesic of the constructed Levi-Civita
  connection (`isGeodesic_of_spacetime`, `isSpacetimeGeodesic_of_isGeodesic`);
* **`u_affine`**: for every `G` with `S_q.IsSpacetimeGeodesic G univ` there are `c, b` with
  `Gᵘ(s) = c s + b` and `(vel G s)ᵘ = c` for all `s` — from the actual geodesic equation and
  `Γᵘ = 0` (`Γ_apply_zero`), nothing assumed about `G` beyond being a geodesic on `ℝ`;
* `ricA_affine`: hence `S_q.ricA G = fun s => c² q(c s + b)`;
* straight lines on the axis `x = y = 0` are geodesics (`isGeodesic_axisLine`), since `Γ = 0`
  there (`Γ_axis`).
-/

-- nested continuous-multilinear-map types need one extra level of pending instance synthesis
set_option maxSynthPendingDepth 2

namespace SingularityLab.Geometry

namespace PlaneWave

open Set
open Minkowski (E4 ev)

variable {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)

/-! ### Single-chart bridges -/

theorem chartAt_eq (x : E4) : chartAt E4 x = OpenPartialHomeomorph.refl E4 := chartAt_self_eq

theorem refl_mem_atlas : OpenPartialHomeomorph.refl E4 ∈ atlas E4 E4 :=
  chartedSpaceSelf_atlas.2 rfl

/-- Every atlas reading of the space-time metric is the constructed plane-wave metric. -/
theorem spacetime_metric (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) :
    (spacetime q hq).metric e he = metric q hq := rfl

theorem spacetime_met (x : E4) : (spacetime q hq).met x = metric q hq := rfl

theorem chartAt_apply (x y : E4) : chartAt E4 x y = y := by rw [chartAt_eq]; rfl

theorem timeAt_eq (x : E4) : (spacetime q hq).timeAt x = tau q x := by
  show tau q (chartAt E4 x x) = tau q x
  rw [chartAt_apply]

theorem vel_eq (G : ℝ → E4) (t : ℝ) : vel (E := E4) G t = deriv G t := by
  simp only [vel, chartAt_apply]

/-- The actual preferred-chart pairing is `g_q`. -/
theorem met_g_apply (x V W : E4) :
    ((spacetime q hq).met x).g (chartAt E4 x x) V W = g q x V W := by
  rw [chartAt_apply]; rfl

/-- The actual preferred-chart Ricci form is `Ric(V, W) = q(xᵘ) Vᵘ Wᵘ`. -/
theorem met_ricci (x V W : E4) :
    ((spacetime q hq).met x).ricci (chartAt E4 x x) V W = q (x 0) * V 0 * W 0 := by
  rw [chartAt_apply, spacetime_met, ricci_eq hq]

/-- Ricci form read in **any** atlas chart. -/
theorem spacetime_ricci (e : OpenPartialHomeomorph E4 E4) (he : e ∈ atlas E4 E4) (y V W : E4) :
    ((spacetime q hq).metric e he).ricci y V W = q (y 0) * V 0 * W 0 := by
  rw [spacetime_metric, ricci_eq hq]

/-- **The actual curvature integrand** along any curve: `ricA G t = q(Gᵘ(t)) (Gᵘ′(t))²`. -/
theorem ricA_eq (G : ℝ → E4) (t : ℝ) :
    (spacetime q hq).ricA G t = q (G t 0) * (deriv G t 0) ^ 2 := by
  simp only [LorentzSpacetime.ricA]
  rw [met_ricci hq, vel_eq]; ring

theorem gA_eq (G : ℝ → E4) (V W : ℝ → E4) (t : ℝ) :
    (spacetime q hq).gA G V W t = g q (G t) (V t) (W t) :=
  met_g_apply hq (G t) (V t) (W t)

/-! ### Geodesics -/

theorem isGeodesic_of_spacetime {G : ℝ → E4} {I : Set ℝ}
    (h : (spacetime q hq).IsSpacetimeGeodesic G I) : (metric q hq).IsGeodesic G I :=
  LorentzSpacetime.IsSpacetimeGeodesic.chart (spacetime q hq) h refl_mem_atlas h.1 h.2.1 h.2.2.1 subset_rfl fun _ _ => mem_univ _

theorem isSpacetimeGeodesic_of_isGeodesic {G : ℝ → E4} {I : Set ℝ}
    (h : (metric q hq).IsGeodesic G I) : (spacetime q hq).IsSpacetimeGeodesic G I :=
  ⟨h.isOpen, h.isPreconnected, h.nonempty, fun _ ht =>
    ⟨OpenPartialHomeomorph.refl E4, refl_mem_atlas, I, ht, subset_rfl, fun _ _ => mem_univ _, h⟩⟩

theorem isSpacetimeGeodesic_iff {G : ℝ → E4} {I : Set ℝ} :
    (spacetime q hq).IsSpacetimeGeodesic G I ↔ (metric q hq).IsGeodesic G I :=
  ⟨isGeodesic_of_spacetime hq, isSpacetimeGeodesic_of_isGeodesic hq⟩

/-- `uᵘ″ = 0` along a geodesic (from `Γᵘ = 0`). -/
theorem hasDerivAt_deriv_u {G : ℝ → E4} {I : Set ℝ} (h : (metric q hq).IsGeodesic G I) {t : ℝ}
    (ht : t ∈ I) : HasDerivAt (fun s => deriv G s 0) 0 t := by
  have h1 := hasDerivAt_pi.1 (h.hasDerivAt_deriv t ht) 0
  rwa [Pi.neg_apply, Γ_apply_zero hq, neg_zero] at h1

theorem hasDerivAt_u {G : ℝ → E4} {I : Set ℝ} (h : (metric q hq).IsGeodesic G I) {t : ℝ}
    (ht : t ∈ I) : HasDerivAt (fun s => G s 0) (deriv G t 0) t :=
  hasDerivAt_pi.1 (h.hasDerivAt t ht) 0

/-- **The coordinate `u` is an affine parameter along every complete geodesic.** -/
theorem u_affine {G : ℝ → E4} (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    ∃ c b : ℝ, (∀ s, G s 0 = c * s + b) ∧ ∀ s, vel (E := E4) G s 0 = c := by
  have hg := isGeodesic_of_spacetime hq hG
  have h1 : ∀ s, deriv G s 0 = deriv G 0 0 := fun s =>
    is_const_of_deriv_eq_zero (f := fun s => deriv G s 0)
      (fun t => (hasDerivAt_deriv_u hq hg (mem_univ t)).differentiableAt)
      (fun t => (hasDerivAt_deriv_u hq hg (mem_univ t)).deriv) s 0
  set c := deriv G 0 0
  have h2 : ∀ t, HasDerivAt (fun s => G s 0 - c * s) 0 t := fun t => by
    have := (hasDerivAt_u hq hg (mem_univ t)).sub ((hasDerivAt_id t).const_mul c)
    rwa [h1 t, mul_one, sub_self] at this
  refine ⟨c, G 0 0, fun s => ?_, fun s => by rw [vel_eq, h1 s]⟩
  have := is_const_of_deriv_eq_zero (f := fun s => G s 0 - c * s)
    (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) s 0
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **The actual curvature integrand along every complete geodesic** is `c² q(c s + b)`. -/
theorem ricA_affine {G : ℝ → E4} (hG : (spacetime q hq).IsSpacetimeGeodesic G univ) :
    ∃ c b : ℝ, (∀ s, G s 0 = c * s + b) ∧ (∀ s, vel (E := E4) G s 0 = c) ∧
      (spacetime q hq).ricA G = fun s => c ^ 2 * q (c * s + b) := by
  obtain ⟨c, b, hu, hv⟩ := u_affine hq hG
  refine ⟨c, b, hu, hv, funext fun s => ?_⟩
  rw [ricA_eq hq, hu, ← vel_eq, hv]; ring

/-! ### Straight lines on the axis -/

/-- A straight line `s ↦ p + s V` inside the axis `x = y = 0` is a geodesic on `ℝ`. -/
theorem isGeodesic_axisLine {p V : E4} (hp2 : p 2 = 0) (hp3 : p 3 = 0) (hV2 : V 2 = 0)
    (hV3 : V 3 = 0) : (metric q hq).IsGeodesic (fun s => p + s • V) univ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • V) V t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const V).const_add p
  have hderiv : deriv (fun s : ℝ => p + s • V) = fun _ => V := funext fun t => (hd t).deriv
  refine ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, fun _ _ => mem_univ _,
    fun t _ => by rw [hderiv]; exact hd t, fun t _ => ?_⟩
  rw [hderiv, Γ_axis hq (by simp [hp2, hV2]) (by simp [hp3, hV3])]
  simpa using hasDerivAt_const t V

end PlaneWave

end SingularityLab.Geometry
