import SingularityLab.Geometry.SG39Spec
import SingularityLab.Geometry.SG38Main
import SingularityLab.Geometry.SG35Bridge
import SingularityLab.Geometry.SG35Chart
import SingularityLab.Geometry.C2RadialEnergy

/-!
# SG-39 general results (P-03 main line, Q2 geometric bridge, bounded)

* `radialDensityCoeff` (G32): the SG-23 radial family's actual density coefficients are
  `(2 g(D_tV, γ′), 2 q_V)` (from the SG-23 energy block).
* `correctionCoefficient` (G33): for an actual family `c` (fixed-`t` `C²` readings in `s`) and an
  actual family `c′` with `e(c′) = e(c) + s² N`, `N(0,·) = ν L`, over an actual geodesic, the second
  coefficient changes by `4 (ν λ)′`, `λ = g(L, γ′)`; for `λ ≡ −1`, by `−4ν′`.  The proof is the
  fixed-`t` chain rule (`chartQ`), its linearity in the second-order data, the chart geodesic
  equation `T′ = −Γ(T,T)` and metric compatibility.
* `surfaceDensityIndex` (G34) and `surfaceCorrectionDichotomy` (G35); `sg39MainRoot`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG39Spec

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral
open SG31Spec SG32Spec SG33Spec SG34Spec SG35Spec SG36Spec SG38Spec LorentzSpacetimeC2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-! ### Coefficients: basic facts -/

theorem coeffs_unique {S : LorentzSpacetimeC2 E X} {c : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ}
    (h : HasFamCoeffs S c t Q₁ Q₂) : famFirst S c t = Q₁ ∧ famSecond S c t = Q₂ := by
  obtain ⟨D₁, h1, h2, h3⟩ := h
  have hev : deriv (fun s => famDensity S c s t) =ᶠ[𝓝 0] D₁ := h1.mono fun s hs => hs.deriv
  exact ⟨by rw [famFirst, hev.eq_of_nhds, h2], by rw [famSecond, hev.deriv_eq, h3.deriv]⟩

theorem coeffs_congr {S : LorentzSpacetimeC2 E X} {c c' : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ}
    (h : HasFamCoeffs S c t Q₁ Q₂)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c' s t = famDensity S c s t) :
    HasFamCoeffs S c' t Q₁ Q₂ := by
  obtain ⟨D₁, h1, h2, h3⟩ := h
  refine ⟨D₁, ?_, h2, h3⟩
  filter_upwards [h1, hc.eventually_nhds] with s hs hcs
  exact hs.congr_of_eventuallyEq hcs

theorem coeffs_of_expr {S : LorentzSpacetimeC2 E X} {c : ℝ → ℝ → X} {t Q₁ Q₂ : ℝ} {F D₁ : ℝ → ℝ}
    (h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt F (D₁ s) s) (h2 : D₁ 0 = Q₁) (h3 : HasDerivAt D₁ Q₂ 0)
    (hc : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c s t = F s) : HasFamCoeffs S c t Q₁ Q₂ := by
  refine ⟨D₁, ?_, h2, h3⟩
  filter_upwards [h1, hc.eventually_nhds] with s hs hcs
  exact hs.congr_of_eventuallyEq hcs

/-- The second-order chart expression of `s ↦ g(p(s))(u(s), u(s))` at `s = 0`. -/
noncomputable def chartQ (M : LorentzMetricC2 E) (x p1 p2 u0 u1 u2 : E) : ℝ :=
  fderiv ℝ (fderiv ℝ M.g) x p1 p1 u0 u0 + fderiv ℝ M.g x p2 u0 u0 +
    2 * fderiv ℝ M.g x p1 u1 u0 + 2 * (fderiv ℝ M.g x p1 u1 u0 + M.g x u2 u0 + M.g x u1 u1)

theorem chart_coeffs (M : LorentzMetricC2 E) {p u p1 u1 : ℝ → E} {p2 u2 : E}
    (hx : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ M.U)
    (hp : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt p (p1 s) s)
    (hu : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt u (u1 s) s)
    (hp1 : HasDerivAt p1 p2 0) (hu1 : HasDerivAt u1 u2 0) :
    ∃ D₁ : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => M.g (p r) (u r) (u r)) (D₁ s) s) ∧
      D₁ 0 = fderiv ℝ M.g (p 0) (p1 0) (u 0) (u 0) + 2 * M.g (p 0) (u1 0) (u 0) ∧
      HasDerivAt D₁ (chartQ M (p 0) (p1 0) p2 (u 0) (u1 0) u2) 0 := by
  refine ⟨fun s => fderiv ℝ M.g (p s) (p1 s) (u s) (u s) + 2 * M.g (p s) (u1 s) (u s), ?_, rfl, ?_⟩
  · filter_upwards [hx, hp, hu] with s hxs hps hus
    exact M.sg35_hasDerivAt_gUU hxs hps hus
  · exact M.sg35_hasDerivAt_e1 hx.self_of_nhds hp.self_of_nhds hp1 hu.self_of_nhds hu1

/-- First- and second-derivative data of a function `C²` at `0`. -/
theorem c2_data {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (deriv f s) s) ∧ HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
  refine ⟨(hf.eventually (by simp)).mono fun s hs => (hs.differentiableAt (by norm_num)).hasDerivAt,
    ?_⟩
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s => fderiv ℝ f s 1) 0 := h1.clm_apply contDiffAt_const
  exact (h2.differentiableAt (by norm_num)).hasDerivAt

/-- `s ↦ s² • f(s)`: derivative near `0` and second-order value `2 f(0)`. -/
theorem hasDerivAt_sq_smul {f f' : ℝ → E} {f2 : E}
    (hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f2 0) :
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => r ^ 2 • f r) ((2 * s) • f s + s ^ 2 • f' s) s) ∧
    HasDerivAt (fun s : ℝ => (2 * s) • f s + s ^ 2 • f' s) ((2 : ℝ) • f 0) 0 := by
  refine ⟨hf.mono fun s hs => ?_, ?_⟩
  · have h := (hasDerivAt_pow 2 s).smul hs
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    abel
  · have h1 : HasDerivAt (fun s : ℝ => (2 * s) • f s) ((2 : ℝ) • f 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).smul hf.self_of_nhds
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 • f' s) 0 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ)).smul hf'
      refine this.congr_deriv ?_
      simp
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3

/-- In a chart containing the family near `(0,t)`, the actual density at `(s,t)` is the chart
expression (for `s` near `0`). -/
theorem famDensity_chart_ev (S : LorentzSpacetimeC2 E X) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {c : ℝ → ℝ → X} {t : ℝ}
    (hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source)
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t) :
    ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c s t =
      (S.metric e he).g (e (c s t)) (famVelRead e c (s, t)) (famVelRead e c (s, t)) := by
  have hsrc' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t, c s r ∈ e.source := by
    have h := hsrc
    rw [nhds_prod_eq] at h
    exact h.curry
  filter_upwards [hsrc', hd] with s hs hds
  have hst : c s t ∈ e.source := hs.self_of_nhds
  have hcont : ContinuousAt (c s) t := by
    have hc : ContinuousAt (fun r => e (c s r)) t := hds.continuousAt
    have hsymm : ContinuousAt (fun r => e.symm (e (c s r))) t :=
      ContinuousAt.comp (g := e.symm) (f := fun r => e (c s r)) (x := t)
        (e.continuousAt_symm (e.map_source hst)) hc
    exact hsymm.congr_of_eventuallyEq (hs.mono fun r hr => (e.left_inv hr).symm)
  have hcd : CurveDiffAt (E := E) (c s) t := curveDiffAt_of_chart hcont he hst hds
  rw [famDensity, S.gA_vel_chart hcd he hst]
  rfl

/-! ### G32 -/

theorem radialDensityCoeff (S : LorentzSpacetimeC2 E X) : RadialDensityCoeff S := by
  intro γ I V hγ hV t ht
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ I := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hγ.1 t ht
    refine ⟨ε / 2, by linarith, fun r hr => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨η, L, R, hη, hLa, hbR, -, -, -, hE, -⟩ :=
    radialSecondVariation S γ I V (t - ε) (t + ε) hγ (by linarith) hsub hV
  have htLR : t ∈ Ioo L R := ⟨by linarith, by linarith⟩
  obtain ⟨hd, hv, -⟩ := hE
  obtain ⟨hv1, hv2, hv3⟩ := hv t htLR
  refine ⟨hv1, fun s => 2 * SG23Spec.gPU S γ V s t, ?_, hv2, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : -η < 0) hη] with s hs
    exact (hd t htLR s hs).1
  · have h := (hd t htLR 0 ⟨by linarith, hη⟩).2
    rw [hv3] at h
    exact h

/-! ### G33 -/

/-- Linearity of `chartQ` in the second-order data. -/
theorem chartQ_shift (M : LorentzMetricC2 E) (x p1 p2 u0 u1 u2 a b : E) :
    chartQ M x p1 (p2 + a) u0 u1 (u2 + b) =
      chartQ M x p1 p2 u0 u1 u2 + fderiv ℝ M.g x a u0 u0 + 2 * M.g x b u0 := by
  simp only [chartQ, map_add, _root_.add_apply]
  ring

/-- **The geometric identity**: for a chart geodesic `G` (`T = G′`, `T′ = −Γ(T,T)`) the correction
terms combine into the derivative of `ν g(L, T)`. -/
theorem correction_algebra (M : LorentzMetricC2 E) {x T L L' : E} (hx : x ∈ M.U) (ν ν' : ℝ) :
    fderiv ℝ M.g x ((2 : ℝ) • (ν • L)) T T + 2 * M.g x ((2 : ℝ) • (ν' • L + ν • L')) T =
      4 * (ν' * M.g x L T + ν * (fderiv ℝ M.g x T L T + M.g x L' T + M.g x L (-M.Γ x T T))) := by
  simp only [map_smul, map_add, map_neg, _root_.smul_apply,
    _root_.add_apply, smul_eq_mul]
  have c1 := M.compat hx L T T
  have c2 := M.compat hx T L T
  rw [M.Γ_symm hx T L] at c2
  have s1 := M.symm hx T (M.Γ x L T)
  linear_combination (2 * ν) * c1 - (4 * ν) * c2 + (2 * ν) * s1

theorem correction_general (S : LorentzSpacetimeC2 E X) {c c' : ℝ → ℝ → X} {γ : ℝ → X}
    {I : Set ℝ} {t : ℝ} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {N : ℝ → ℝ → E}
    {ν : ℝ → ℝ} {L : ℝ → E} {μ : ℝ} (hγ : S.IsSpacetimeGeodesic γ I) (ht : t ∈ I)
    (hbase : ∀ᶠ r in 𝓝 t, c 0 r = γ r)
    (hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), t), c p.1 p.2 ∈ e.source ∧ c' p.1 p.2 ∈ e.source ∧
      e (c' p.1 p.2) = e (c p.1 p.2) + p.1 ^ 2 • N p.1 p.2)
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c s r)) t ∧
      DifferentiableAt ℝ (fun r => N s r) t)
    (hp : ContDiffAt ℝ 2 (fun s => e (c s t)) 0)
    (hu : ContDiffAt ℝ 2 (fun s => famVelRead e c (s, t)) 0)
    (hN : ContDiffAt ℝ 2 (fun s => N s t) 0)
    (hM : ContDiffAt ℝ 2 (fun s => deriv (fun r => N s r) t) 0)
    (hNν : ∀ᶠ r in 𝓝 t, N 0 r = ν r • L r) (hν : DifferentiableAt ℝ ν t)
    (hL : DifferentiableAt ℝ L t)
    (hμ : HasDerivAt (fun r => ν r *
      (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r)) μ t) :
    ∃ Q₁ Q₂ : ℝ, HasFamCoeffs S c t Q₁ Q₂ ∧ HasFamCoeffs S c' t Q₁ (Q₂ + 4 * μ) := by
  set M := S.metric e he with hMdef
  have hsrc2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t, c s r ∈ e.source ∧ c' s r ∈ e.source ∧
      e (c' s r) = e (c s r) + s ^ 2 • N s r := by
    have h := hsrc
    rw [nhds_prod_eq] at h
    exact h.curry
  have hd' : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun r => e (c' s r)) t ∧
      famVelRead e c' (s, t) = famVelRead e c (s, t) + s ^ 2 • deriv (fun r => N s r) t := by
    filter_upwards [hsrc2, hd] with s hs hds
    have heq : (fun r => e (c' s r)) =ᶠ[𝓝 t] fun r => e (c s r) + s ^ 2 • N s r :=
      hs.mono fun r hr => hr.2.2
    have hD : HasDerivAt (fun r => e (c s r) + s ^ 2 • N s r)
        (deriv (fun r => e (c s r)) t + s ^ 2 • deriv (fun r => N s r) t) t :=
      hds.1.hasDerivAt.add (hds.2.hasDerivAt.const_smul (s ^ 2))
    exact ⟨(hD.congr_of_eventuallyEq heq).differentiableAt, (hD.congr_of_eventuallyEq heq).deriv⟩
  have hE := famDensity_chart_ev S he (hsrc.mono fun p hp => hp.1) (hd.mono fun s hs => hs.1)
  have hE' := famDensity_chart_ev S he (hsrc.mono fun p hp => hp.2.1) (hd'.mono fun s hs => hs.1)
  set p : ℝ → E := fun s => e (c s t) with hpdef
  set u : ℝ → E := fun s => famVelRead e c (s, t) with hudef
  set n : ℝ → E := fun s => N s t with hndef
  set m : ℝ → E := fun s => deriv (fun r => N s r) t with hmdef
  obtain ⟨hp1, hp2⟩ := c2_data hp
  obtain ⟨hu1, hu2⟩ := c2_data hu
  obtain ⟨hn1, hn2⟩ := c2_data hN
  obtain ⟨hm1, hm2⟩ := c2_data hM
  obtain ⟨hn1', hn2'⟩ := hasDerivAt_sq_smul hn1 hn2
  obtain ⟨hm1', hm2'⟩ := hasDerivAt_sq_smul hm1 hm2
  -- the base point lies in the chart domain
  have hp0 : p 0 ∈ M.U := by
    rw [S.domain e he]; exact e.map_source (hsrc.self_of_nhds.1)
  have hpU : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ M.U :=
    hp.continuousAt.preimage_mem_nhds (M.isOpen_U.mem_nhds hp0)
  have hpU' : ∀ᶠ s in 𝓝 (0 : ℝ), p s + s ^ 2 • n s ∈ M.U := by
    have hc : ContinuousAt (fun s : ℝ => p s + s ^ 2 • n s) 0 :=
      hp.continuousAt.add ((continuousAt_id.pow 2).smul hN.continuousAt)
    have h0 : p 0 + (0 : ℝ) ^ 2 • n 0 = p 0 := by simp
    exact hc.preimage_mem_nhds (M.isOpen_U.mem_nhds (by rw [h0]; exact hp0))
  -- coefficients of `c`
  obtain ⟨D₁, hD1, hD10, hD11⟩ := chart_coeffs M hpU hp1 hu1 hp2 hu2
  have hcC : HasFamCoeffs S c t _ _ := coeffs_of_expr hD1 hD10 hD11 hE
  -- coefficients of `c′`
  obtain ⟨D₁', hD1', hD10', hD11'⟩ := chart_coeffs M (p := fun s => p s + s ^ 2 • n s)
    (u := fun s => u s + s ^ 2 • m s)
    (p1 := fun s => deriv p s + ((2 * s) • n s + s ^ 2 • deriv n s))
    (u1 := fun s => deriv u s + ((2 * s) • m s + s ^ 2 • deriv m s))
    (p2 := deriv (deriv p) 0 + (2 : ℝ) • n 0) (u2 := deriv (deriv u) 0 + (2 : ℝ) • m 0) hpU'
    (by filter_upwards [hp1, hn1'] with s h1 h2 using h1.add h2)
    (by filter_upwards [hu1, hm1'] with s h1 h2 using h1.add h2) (hp2.add hn2') (hu2.add hm2')
  have hE'' : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S c' s t =
      M.g (p s + s ^ 2 • n s) (u s + s ^ 2 • m s) (u s + s ^ 2 • m s) := by
    filter_upwards [hE', hsrc2, hd'] with s h1 h2 h3
    rw [h1, h3.2, h2.self_of_nhds.2.2]
  have hc'C : HasFamCoeffs S c' t _ _ := coeffs_of_expr hD1' hD10' hD11' hE''
  refine ⟨_, _, hcC, ?_⟩
  -- identify the first coefficient and the second-order shift
  have hfirst : fderiv ℝ M.g (p 0 + (0 : ℝ) ^ 2 • n 0)
        (deriv p 0 + ((2 * (0 : ℝ)) • n 0 + (0 : ℝ) ^ 2 • deriv n 0))
        (u 0 + (0 : ℝ) ^ 2 • m 0) (u 0 + (0 : ℝ) ^ 2 • m 0) +
      2 * M.g (p 0 + (0 : ℝ) ^ 2 • n 0)
        (deriv u 0 + ((2 * (0 : ℝ)) • m 0 + (0 : ℝ) ^ 2 • deriv m 0)) (u 0 + (0 : ℝ) ^ 2 • m 0) =
      fderiv ℝ M.g (p 0) (deriv p 0) (u 0) (u 0) + 2 * M.g (p 0) (deriv u 0) (u 0) := by simp
  -- the geometric part
  have htc : c 0 t ∈ e.source := hsrc.self_of_nhds.1
  have hγt : γ t ∈ e.source := by rw [← hbase.self_of_nhds]; exact htc
  obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hγ.1 ht (hγ.continuousAt S ht) hγt
  have hgeo := hγ.chart_Ioo S he hε hsub hse
  have htε : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  set G : ℝ → E := fun r => e (γ r) with hGdef
  have hGev : (fun r => e (c 0 r)) =ᶠ[𝓝 t] G := hbase.mono fun r hr => by simp only [hGdef, hr]
  have hTev : deriv (fun r => e (c 0 r)) =ᶠ[𝓝 t] deriv G := hGev.deriv
  have hGt : G t ∈ M.U := hgeo.mem_U t htε
  have hG := hgeo.hasDerivAt t htε
  have hT := hgeo.hasDerivAt_deriv t htε
  have hlam : HasDerivAt (fun r => M.g (G r) (L r) (deriv G r))
      (fderiv ℝ M.g (G t) (deriv G t) (L t) (deriv G t) + M.g (G t) (deriv L t) (deriv G t) +
        M.g (G t) (L t) (-M.Γ (G t) (deriv G t) (deriv G t))) t := by
    have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (deriv G t)) t :=
      (M.differentiableAt_g hGt).hasFDerivAt.comp_hasDerivAt t hG
    have h := (hg.clm_apply hL.hasDerivAt).clm_apply hT
    refine h.congr_deriv ?_
    simp only [_root_.add_apply]
    ring
  have hνlam := hν.hasDerivAt.mul hlam
  have hμ' : HasDerivAt (fun r => ν r * M.g (G r) (L r) (deriv G r)) μ t := by
    refine hμ.congr_of_eventuallyEq ?_
    filter_upwards [hGev, hTev] with r h1 h2
    simp only [h1, h2]
  have hμeq := hμ'.unique hνlam
  -- `p 0 = G t`, `u 0 = T`, `n 0 = ν L`, `m 0 = ν′ L + ν L′`
  have hp0G : p 0 = G t := by simp only [hpdef, hGdef]; rw [hbase.self_of_nhds]
  have hu0T : u 0 = deriv G t := by
    simp only [hudef, famVelRead]
    exact hTev.self_of_nhds
  have hn0 : n 0 = ν t • L t := hNν.self_of_nhds
  have hm0 : m 0 = deriv ν t • L t + ν t • deriv L t := by
    simp only [hmdef]
    have h : HasDerivAt (fun r => ν r • L r) (ν t • deriv L t + deriv ν t • L t) t :=
      hν.hasDerivAt.smul hL.hasDerivAt
    rw [(h.congr_of_eventuallyEq hNν).deriv]
    abel
  have hshift := chartQ_shift M (p 0) (deriv p 0) (deriv (deriv p) 0) (u 0) (deriv u 0)
    (deriv (deriv u) 0) ((2 : ℝ) • n 0) ((2 : ℝ) • m 0)
  have halg := correction_algebra M (x := G t) (T := deriv G t) (L := L t) (L' := deriv L t) hGt
    (ν t) (deriv ν t)
  have hval : chartQ M (p 0 + (0 : ℝ) ^ 2 • n 0)
      (deriv p 0 + ((2 * (0 : ℝ)) • n 0 + (0 : ℝ) ^ 2 • deriv n 0))
      (deriv (deriv p) 0 + (2 : ℝ) • n 0) (u 0 + (0 : ℝ) ^ 2 • m 0)
      (deriv u 0 + ((2 * (0 : ℝ)) • m 0 + (0 : ℝ) ^ 2 • deriv m 0))
      (deriv (deriv u) 0 + (2 : ℝ) • m 0) =
      chartQ M (p 0) (deriv p 0) (deriv (deriv p) 0) (u 0) (deriv u 0) (deriv (deriv u) 0) +
        4 * μ := by
    simp only [zero_pow two_ne_zero, zero_smul, add_zero, mul_zero]
    rw [hshift, hμeq, hp0G, hu0T, hn0, hm0]
    linear_combination halg
  rw [hfirst, hval] at hc'C
  exact hc'C

theorem correctionCoefficient (S : LorentzSpacetimeC2 E X) : CorrectionCoefficient S := by
  refine ⟨fun c c' γ I t e he N ν L μ hγ ht hbase hsrc hd hp hu hN hM hNν hν hL hμ =>
    correction_general S he hγ ht hbase hsrc hd hp hu hN hM hNν hν hL hμ, ?_⟩
  intro c c' γ I t ν hγ ht hbase hcorr
  obtain ⟨e, he, N, L, hsrc, hd, hp, hu, hN, hM, hNν, hν, hL, hlam⟩ := hcorr
  have hμ : HasDerivAt (fun r => ν r *
      (S.metric e he).g (e (c 0 r)) (L r) (deriv (fun r' => e (c 0 r')) r)) (-deriv ν t) t := by
    have h := hν.hasDerivAt.neg
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hlam] with r hr
    rw [hr, Pi.neg_apply]
    ring
  obtain ⟨Q₁, Q₂, h1, h2⟩ := correction_general S he hγ ht hbase hsrc hd hp hu hN hM hNν hν hL hμ
  have h2' : HasFamCoeffs S c' t Q₁ (Q₂ - 4 * deriv ν t) := by
    have he : Q₂ + 4 * -deriv ν t = Q₂ - 4 * deriv ν t := by ring
    rwa [he] at h2
  refine ⟨Q₁, Q₂, h1, h2', ?_⟩
  rw [(coeffs_unique h2').2, (coeffs_unique h1).2]

/-! ### G34: helpers along an actual geodesic -/

theorem exists_Icc_nhds {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ I := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI t ht
  refine ⟨ε / 2, by linarith, fun r hr => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hr.1, hr.2]

/-- Continuity of `q_V` and of `g(D_tV, γ′)` along an actual geodesic (SG-23 boxes). -/
theorem radial_cont (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContinuousAt (S.indexDensity γ V) t₀ ∧
      ContinuousAt (fun t => S.gA γ (S.covDA γ V) (vel γ) t) t₀ := by
  obtain ⟨ε, hε, hsub⟩ := exists_Icc_nhds hγ.1 ht₀
  obtain ⟨η, L, R, hη, hLa, hbR, -, -, -, hE, -⟩ :=
    radialSecondVariation S γ I V (t₀ - ε) (t₀ + ε) hγ (by linarith) hsub hV
  obtain ⟨-, hv, -, hcP, hcS, -⟩ := hE
  have hnb : Ioo L R ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have h0 : MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Ioo L R) (Ioo (-η) η ×ˢ Ioo L R) :=
    fun t ht => ⟨⟨by linarith, hη⟩, ht⟩
  have hmap : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Ioo L R) :=
    continuousOn_const.prodMk continuousOn_id
  have hS : ContinuousOn (fun t => 2 * SG23Spec.gSecond S γ V 0 t) (Ioo L R) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => 2 * SG23Spec.gSecond S γ V p.1 p.2)
      (f := fun t : ℝ => ((0 : ℝ), t)) hcS hmap h0
  have hP : ContinuousOn (fun t => 2 * SG23Spec.gPU S γ V 0 t) (Ioo L R) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => 2 * SG23Spec.gPU S γ V p.1 p.2)
      (f := fun t : ℝ => ((0 : ℝ), t)) hcP hmap h0
  refine ⟨?_, ?_⟩
  · refine ((hS.continuousAt hnb).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnb] with t ht
    rw [(hv t ht).2.2]
    ring
  · refine ((hP.continuousAt hnb).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnb] with t ht
    rw [(hv t ht).2.1]
    ring

theorem hasDerivAt_gAV (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (S.gA γ V (vel γ)) (S.gA γ (S.covDA γ V) (vel γ) t) t := by
  have h := S.hasDerivAt_gA (hγ.curveDiffAt S ht) ((hV t ht).differentiableAt (by norm_num))
    ((hγ.parallel_vel S t ht).1)
  have hz := hγ.covDA_vel S ht
  have h0 : S.gA γ V (S.covDA γ (vel γ)) t = 0 := by
    show (S.met (γ t)).g _ (V t) (S.covDA γ (vel γ) t) = 0
    rw [hz, map_zero]
  rw [h0, add_zero] at h
  exact h

/-- A family agreeing near `t` with the radial family has the radial coefficients. -/
theorem coeffs_radial_piece (S : LorentzSpacetimeC2 E X) {F : ℝ → ℝ → X} {γ : ℝ → X} {I : Set ℝ}
    {V : ℝ → E} (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) {t : ℝ} (ht : t ∈ I)
    (hF : ∀ s, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V s r) :
    HasFamCoeffs S F t (2 * S.gA γ (S.covDA γ V) (vel γ) t) (2 * S.indexDensity γ V t) :=
  coeffs_congr (radialDensityCoeff S γ I V hγ hV t ht).2
    (Eventually.of_forall fun s => gA_vel_congr S (hF s))

/-! ### G34: the head piece, pointwise -/

set_option maxHeartbeats 2000000 in
theorem head_piece (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (hσ : IsNullNormalSurfaceAt S σ ℓ u₀)
    (V : ℝ → E) (τ : ℝ) (hV : C1Along (normalGeo S σ ℓ u₀) V (normalDom S σ ℓ u₀))
    (hV0 : V 0 = surfTan σ u₀ w) (hτ : 0 < τ) (hτD : τ ∈ normalDom S σ ℓ u₀)
    (hsrc : ∀ t ∈ Icc 0 τ, normalGeo S σ ℓ u₀ t ∈ (chartAt E (σ u₀)).source) :
    ∃ hd : ℝ → ℝ,
      (∀ t ∈ Icc 0 τ, HasDerivAt (headPair S σ ℓ u₀ w V τ) (hd t) t) ∧
      ContinuousOn hd (Icc 0 τ) ∧
      headPair S σ ℓ u₀ w V τ 0 = nullSecondFF S σ ℓ u₀ w w ∧
      headPair S σ ℓ u₀ w V τ τ = 0 ∧
      ∀ t ∈ Ioo 0 τ, HasFamCoeffs S (fun s r => headVar S σ ℓ u₀ w V τ s r) t
        (2 * S.gA (normalGeo S σ ℓ u₀) (S.covDA (normalGeo S σ ℓ u₀) V)
          (vel (normalGeo S σ ℓ u₀)) t)
        (2 * (S.indexDensity (normalGeo S σ ℓ u₀) V t + hd t)) := by
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  set c := chartAt E (σ u₀) with hcdef
  have hc : c ∈ atlas E X := chart_mem_atlas E (σ u₀)
  set M := S.metric c hc with hMdef
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ : S.IsSpacetimeGeodesic γ D := hmax.1
  have hIccD : Icc 0 τ ⊆ D := hγ.2.1.Icc_subset h0D hτD
  have hγc : ContinuousOn γ D := fun t ht => (hγ.continuousAt S ht).continuousWithinAt
  obtain ⟨η, hη, hηA⟩ := exists_Icc_sub (hγc.isOpen_inter_preimage hγ.1 c.open_source) hτ.le
    (fun t ht => ⟨hIccD ht, hsrc t ht⟩)
  set I := Ioo (-η) (τ + η) with hIdef
  have hIA : ∀ t ∈ I, t ∈ D ∧ γ t ∈ c.source := fun t ht => hηA (Ioo_subset_Icc_self ht)
  have hGgeo : M.IsGeodesic (fun t => c (γ t)) I :=
    hγ.chart S hc isOpen_Ioo isPreconnected_Ioo ⟨0, by constructor <;> linarith⟩
      (fun t ht => (hIA t ht).1) (fun t ht => (hIA t ht).2)
  have hVc : ∀ t ∈ I, ContDiffAt ℝ 1 (rep c γ V) t := fun t ht =>
    (S.contDiffAt_radialZeta hγ hV hc (hIA t ht).1 (hIA t ht).2).snd
  have hVcOn : ContDiffOn ℝ 1 (rep c γ V) I := fun t ht => (hVc t ht).contDiffWithinAt
  have hV'c : ContinuousOn (deriv (rep c γ V)) I :=
    hVcOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨ρ₀, hρ₀, hK0, -, hK00, hK01⟩ := startCorr_props S hσ w
  obtain ⟨ε₁, hε₁, hK1, hK1d0, hq0⟩ := joinCorr_props S (γ := γ) (τ := τ) hc
    (hsrc τ ⟨hτ.le, le_rfl⟩) V
  set qc : ℝ → E := fun r => c (S.radialVar γ V r τ) with hqcdef
  set ρ := min ρ₀ ε₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε₁
  have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hρ₀' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ρ₀) ρ₀ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hε₁' : ∀ s ∈ Ioo (-ρ) ρ, s ∈ Ioo (-ε₁) ε₁ := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
  set K₀ : ℝ → E := startCorr (E := E) σ u₀ w with hK₀def
  set K₁ : ℝ → E := joinCorr S σ ℓ u₀ V τ with hK₁def
  set K₀' : ℝ → E := fun s => fderiv ℝ (surfRead (E := E) σ u₀) (u₀ + s • w) w - surfTan σ u₀ w
    with hK₀'def
  set K₁' : ℝ → E := fun s => deriv qc s - rep c γ V τ with hK₁'def
  set k0 : E := fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + (0 : ℝ) • w) w w with hk0def
  set k1 : E := -M.Γ (qc 0) (deriv qc 0) (deriv qc 0) with hk1def
  have hK1' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s := fun s hs => by
    have h := ((hK1 s (hε₁' s hs)).2.2.1.sub_const (c (γ τ))).sub
      ((hasDerivAt_id s).smul_const (rep c γ V τ))
    exact h.congr_deriv (by simp [hK₁'def])
  have hK1'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (-M.Γ (qc s) (deriv qc s) (deriv qc s)) s :=
    fun s hs => (hK1 s (hε₁' s hs)).2.2.2.sub_const _
  have hK0' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s := fun s hs => (hK0 s (hρ₀' s hs)).2.1
  have hK0'' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀'
      (fderiv ℝ (fderiv ℝ (surfRead (E := E) σ u₀)) (u₀ + s • w) w w) s :=
    fun s hs => (hK0 s (hρ₀' s hs)).2.2
  have hK1z : K₁ 0 = 0 := by
    simp only [hK₁def, joinCorr, zero_smul, sub_zero]
    rw [hq0, sub_self]
  have hK1d0' : K₁' 0 = 0 := by simp only [hK₁'def]; rw [hK1d0, sub_self]
  have hρnb : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hρ
  have hdd0 : deriv (deriv K₀) 0 = k0 := by
    have hev : deriv K₀ =ᶠ[𝓝 0] K₀' :=
      Filter.mem_of_superset hρnb fun s hs => (hK0' s hs).deriv
    rw [hev.deriv_eq]
    exact (hK0'' 0 h0ρ).deriv
  have hdd1 : deriv (deriv K₁) 0 = k1 := by
    have hev : deriv K₁ =ᶠ[𝓝 0] K₁' :=
      Filter.mem_of_superset hρnb fun s hs => (hK1' s hs).deriv
    rw [hev.deriv_eq]
    exact (hK1'' 0 h0ρ).deriv
  -- the base data in the chart
  set G : ℝ → E := fun t => c (γ t) with hGdef
  set T : ℝ → E := deriv G with hTdef
  set Vc : ℝ → E := rep c γ V with hVcdef
  set V' : ℝ → E := deriv Vc with hV'def
  have hGU : ∀ t ∈ I, G t ∈ M.U := fun t ht => hGgeo.mem_U t ht
  have hG : ∀ t ∈ I, HasDerivAt G (T t) t := fun t ht => hGgeo.hasDerivAt t ht
  have hT : ∀ t ∈ I, HasDerivAt T (-M.Γ (G t) (T t) (T t)) t := fun t ht => hGgeo.hasDerivAt_deriv t ht
  have hVd : ∀ t ∈ I, HasDerivAt Vc (V' t) t := fun t ht =>
    ((hVc t ht).differentiableAt one_ne_zero).hasDerivAt
  have cG : ContinuousOn G I := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn T I := fun t ht => (hT t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn Vc I := fun t ht => (hVd t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn M.g M.U := M.c2.continuousOn
  have cDg : ContinuousOn (fderiv ℝ M.g) M.U := M.contDiffOn_fderiv_g.continuousOn
  have cgG : ContinuousOn (fun t => M.g (G t)) I := cg.comp cG hGU
  have cDgG : ContinuousOn (fun t => fderiv ℝ M.g (G t)) I := cDg.comp cG hGU
  have cΓG : ContinuousOn (fun t => M.Γ (G t)) I := M.contDiffOn_Γ.continuousOn.comp cG hGU
  have cDΓG : ContinuousOn (fun t => fderiv ℝ M.Γ (G t)) I := M.continuousOn_fderiv_Γ.comp cG hGU
  -- `A`, `A′`, `h′`
  set κ : ℝ → E := fun t => (1 - t / τ) • k0 + (t / τ) • k1 with hκdef
  set κ' : E := (1 / τ) • (k1 - k0) with hκ'def
  set A : ℝ → E := fun t => κ t + M.Γ (G t) (Vc t) (Vc t) with hAdef
  set A' : ℝ → E := fun t => κ' + fderiv ℝ M.Γ (G t) (T t) (Vc t) (Vc t) +
    M.Γ (G t) (V' t) (Vc t) + M.Γ (G t) (Vc t) (V' t) with hA'def
  set hd : ℝ → ℝ := fun t => fderiv ℝ M.g (G t) (T t) (A t) (T t) + M.g (G t) (A' t) (T t) +
    M.g (G t) (A t) (-M.Γ (G t) (T t) (T t)) with hhddef
  have hPair : headPair S σ ℓ u₀ w V τ = fun t => M.g (G t) (A t) (T t) := by
    funext t
    simp only [headPair, headAcc]
    rw [← hK₀def, ← hK₁def, hdd0, hdd1]
    rfl
  have dκ : ∀ t, HasDerivAt κ κ' t := fun t => by
    have h3 := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const k0
    have h4 := ((hasDerivAt_id t).div_const τ).smul_const k1
    refine (h3.add h4).congr_deriv ?_
    simp only [hκ'def, smul_sub, neg_smul]
    simp
    abel
  have dA : ∀ t ∈ I, HasDerivAt A (A' t) t := fun t ht => by
    have hΓ : HasDerivAt (fun r => M.Γ (G r)) (fderiv ℝ M.Γ (G t) (T t)) t :=
      (M.differentiableAt_Γ (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
    refine ((dκ t).add ((hΓ.clm_apply (hVd t ht)).clm_apply (hVd t ht))).congr_deriv ?_
    simp only [hA'def, _root_.add_apply]
    abel
  have dh : ∀ t ∈ I, HasDerivAt (fun t => M.g (G t) (A t) (T t)) (hd t) t := fun t ht => by
    have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
      (M.differentiableAt_g (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
    refine ((hg.clm_apply (dA t ht)).clm_apply (hT t ht)).congr_deriv ?_
    simp only [hhddef, _root_.add_apply]
  have cκ : ContinuousOn κ I := fun t _ => (dκ t).continuousAt.continuousWithinAt
  have cA : ContinuousOn A I := cκ.add ((cΓG.clm_apply cV).clm_apply cV)
  have cA' : ContinuousOn A' I :=
    (((continuousOn_const.add (((cDΓG.clm_apply cT).clm_apply cV).clm_apply cV)).add
      ((cΓG.clm_apply hV'c).clm_apply cV)).add ((cΓG.clm_apply cV).clm_apply hV'c))
  have chd : ContinuousOn hd I :=
    ((((cDgG.clm_apply cT).clm_apply cA).clm_apply cT).add ((cgG.clm_apply cA').clm_apply cT)).add
      ((cgG.clm_apply cA).clm_apply ((cΓG.clm_apply cT).clm_apply cT).neg)
  have hIcc : Icc 0 τ ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTc : ∀ t ∈ I, T t = rep c γ (vel γ) t := fun t ht =>
    deriv_chart (hγ.curveDiffAt S (hIA t ht).1) hc (hIA t ht).2
  refine ⟨hd, fun t ht => by rw [hPair]; exact dh t (hIcc ht), chd.mono hIcc, ?_, ?_, ?_⟩
  · -- start value
    have hγ0' : γ 0 = σ u₀ := hγ0
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hT0 : T 0 = ℓ u₀ := by
      rw [hTc 0 h0I, rep_zero_normal, hv0]
    have hA0 : A 0 = k0 + M.Γ (G 0) (Vc 0) (Vc 0) := by
      simp [hAdef, hκdef]
    rw [hPair]
    show M.g (G 0) (A 0) (T 0) = _
    rw [hA0, hT0]
    simp only [hGdef, hVcdef, hk0def]
    rw [rep_zero_normal, hV0, hγ0', zero_smul, add_zero]
    unfold nullSecondFF gBase
    exact M.symm (S.met_mem_U (σ u₀)) _ _
  · -- junction value
    have hqc0 : qc 0 = G τ := by simp only [hqcdef, hGdef]; rw [hq0]
    have hAτ : A τ = 0 := by
      simp only [hAdef, hκdef, hk1def, div_self hτ.ne', sub_self, zero_smul, one_smul, zero_add]
      rw [hqc0, hK1d0]
      simp [hVcdef]
    rw [hPair]
    show M.g (G τ) (A τ) (T τ) = 0
    rw [hAτ, map_zero, zero_apply]
  · -- pointwise coefficients on the open head piece
    intro t ht
    have htI : t ∈ I := hIcc (Ioo_subset_Icc_self ht)
    set Φ : ℝ → ℝ → E := fun s r => G r + s • Vc r + (1 - r / τ) • K₀ s + (r / τ) • K₁ s
      with hΦdef
    set Uv : ℝ → ℝ → E := fun s r => T r + s • V' r + (1 / τ) • (K₁ s - K₀ s) with hUvdef
    have hHV : ∀ s r, headVar S σ ℓ u₀ w V τ s r = c.symm (Φ s r) := fun s r => rfl
    have cK₀ : ContinuousAt K₀ 0 := (hK0' 0 h0ρ).continuousAt
    have cK₁ : ContinuousAt K₁ 0 := (hK1' 0 h0ρ).continuousAt
    have cΦ : ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) ((0 : ℝ), t) := by
      have cGt : ContinuousAt G t := (hG t htI).continuousAt
      have cVt : ContinuousAt Vc t := (hVd t htI).continuousAt
      have h1 : ContinuousAt (fun p : ℝ × ℝ => G p.2) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := G) (f := fun p : ℝ × ℝ => p.2) cGt continuousAt_snd
      have h2 : ContinuousAt (fun p : ℝ × ℝ => Vc p.2) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := Vc) (f := fun p : ℝ × ℝ => p.2) cVt continuousAt_snd
      have h3 : ContinuousAt (fun p : ℝ × ℝ => K₀ p.1) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := K₀) (f := fun p : ℝ × ℝ => p.1) cK₀ continuousAt_fst
      have h4 : ContinuousAt (fun p : ℝ × ℝ => K₁ p.1) ((0 : ℝ), t) :=
        ContinuousAt.comp (g := K₁) (f := fun p : ℝ × ℝ => p.1) cK₁ continuousAt_fst
      exact ((h1.add (continuousAt_fst.smul h2)).add
        ((continuousAt_const.sub (continuousAt_snd.div_const τ)).smul h3)).add
        ((continuousAt_snd.div_const τ).smul h4)
    have hΦ0 : ∀ r, Φ 0 r = G r := fun r => by
      simp only [hΦdef, hK00, hK1z, zero_smul, smul_zero, add_zero]
    have hT0 : Φ 0 t ∈ c.target := by rw [hΦ0]; exact c.map_source (hIA t htI).2
    have hevΦ : ∀ᶠ p in 𝓝 ((0 : ℝ), t), Φ p.1 p.2 ∈ c.target :=
      cΦ.preimage_mem_nhds (c.open_target.mem_nhds hT0)
    have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ r in 𝓝 t, Φ s r ∈ c.target := by
      have h := hevΦ
      rw [nhds_prod_eq] at h
      exact h.curry
    have hsrcF : ∀ᶠ p in 𝓝 ((0 : ℝ), t), headVar S σ ℓ u₀ w V τ p.1 p.2 ∈ c.source :=
      hevΦ.mono fun p hp => by rw [hHV]; exact c.map_target hp
    have hdΦ : ∀ s, HasDerivAt (Φ s) (Uv s t) t := fun s =>
      SG35Chart.hasDerivAt_phi_t (hG t htI) (hVd t htI)
    have hdF : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ
        (fun r => c (headVar S σ ℓ u₀ w V τ s r)) t ∧
        famVelRead c (fun s r => headVar S σ ℓ u₀ w V τ s r) (s, t) = Uv s t ∧
        c (headVar S σ ℓ u₀ w V τ s t) = Φ s t := by
      filter_upwards [hev2] with s hs
      have heq : (fun r => c (headVar S σ ℓ u₀ w V τ s r)) =ᶠ[𝓝 t] Φ s :=
        hs.mono fun r hr => by simp only [hHV]; exact c.right_inv hr
      exact ⟨((hdΦ s).congr_of_eventuallyEq heq).differentiableAt,
        ((hdΦ s).congr_of_eventuallyEq heq).deriv, heq.self_of_nhds⟩
    have hE := famDensity_chart_ev S hc hsrcF (hdF.mono fun s hs => hs.1)
    have hE' : ∀ᶠ s in 𝓝 (0 : ℝ), famDensity S (fun s r => headVar S σ ℓ u₀ w V τ s r) s t =
        M.g (Φ s t) (Uv s t) (Uv s t) := by
      filter_upwards [hE, hdF] with s h1 h2
      rw [h1, h2.2.1, h2.2.2]
    have hxU : ∀ᶠ s in 𝓝 (0 : ℝ), Φ s t ∈ M.U := by
      filter_upwards [hev2] with s hs
      rw [S.domain c hc]; exact hs.self_of_nhds
    have hp : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Φ s t)
        (Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s) s := by
      filter_upwards [hρnb] with s hs
      have h := ((((hasDerivAt_id s).smul_const (Vc t)).const_add (G t)).add
        ((hK0' s hs).const_smul (1 - t / τ))).add ((hK1' s hs).const_smul (t / τ))
      exact h.congr_deriv (by simp)
    have hu : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => Uv s t)
        (V' t + (1 / τ) • (K₁' s - K₀' s)) s := by
      filter_upwards [hρnb] with s hs
      have h := (((hasDerivAt_id s).smul_const (V' t)).const_add (T t)).add
        (((hK1' s hs).sub (hK0' s hs)).const_smul (1 / τ))
      exact h.congr_deriv (by simp)
    have hp1 : HasDerivAt (fun s => Vc t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s) (κ t) 0 := by
      have h := (((hK0'' 0 h0ρ).const_smul (1 - t / τ)).const_add (Vc t)).add
        ((hK1'' 0 h0ρ).const_smul (t / τ))
      exact h.congr_deriv (by simp [hκdef, hk0def, hk1def])
    have hu1 : HasDerivAt (fun s => V' t + (1 / τ) • (K₁' s - K₀' s)) κ' 0 := by
      have h := (((hK1'' 0 h0ρ).sub (hK0'' 0 h0ρ)).const_smul (1 / τ)).const_add (V' t)
      exact h.congr_deriv (by simp [hκ'def, hk0def, hk1def])
    obtain ⟨D₁, hD1, hD10, hD11⟩ := chart_coeffs M hxU hp hu hp1 hu1
    have hcoef := coeffs_of_expr hD1 hD10 hD11 hE'
    -- values at `s = 0`
    have v1 : Φ 0 t = G t := hΦ0 t
    have hK01' : K₀' 0 = 0 := hK01
    have v2 : Vc t + (1 - t / τ) • K₀' 0 + (t / τ) • K₁' 0 = Vc t := by
      rw [hK01', hK1d0']; simp
    have v3 : Uv 0 t = T t := by simp [hUvdef, hK00, hK1z]
    have v4 : V' t + (1 / τ) • (K₁' 0 - K₀' 0) = V' t := by rw [hK01', hK1d0']; simp
    rw [v1, v2, v3, v4] at hcoef
    have hx := hGU t htI
    -- first coefficient
    have hfirst : fderiv ℝ M.g (G t) (Vc t) (T t) (T t) + 2 * M.g (G t) (V' t) (T t) =
        2 * S.gA γ (S.covDA γ V) (vel γ) t := by
      rw [S.gA_chart hc (hIA t htI).2, S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1)
        (hV.alongDiffAt (hIA t htI).1) hc (hIA t htI).2, ← hTc t htI]
      simp only [LorentzMetricC2.covD]
      have c1 := M.compat hx (Vc t) (T t) (T t)
      rw [M.Γ_symm hx (Vc t) (T t)] at c1
      have s1 := M.symm hx (T t) (M.Γ (G t) (T t) (Vc t))
      show _ = 2 * M.g (G t) (deriv Vc t + M.Γ (G t) (deriv (fun s => c (γ s)) t) (Vc t))
        (deriv (fun s => c (γ s)) t)
      simp only [map_add, _root_.add_apply]
      linear_combination c1 + s1
    -- second coefficient
    have hsecond : chartQ M (G t) (Vc t) (κ t) (T t) (V' t) κ' =
        2 * (S.indexDensity γ V t + hd t) := by
      have alg := M.sg35_second_var_algebra hx (T t) (Vc t) (V' t) (κ t) κ'
      have hq : M.g (G t) (V' t + M.Γ (G t) (T t) (Vc t)) (V' t + M.Γ (G t) (T t) (Vc t)) -
          M.g (G t) (M.riem (G t) (Vc t) (T t) (T t)) (Vc t) = S.indexDensity γ V t := by
        simp only [LorentzSpacetimeC2.indexDensity]
        rw [S.gA_chart hc (hIA t htI).2, S.gA_chart hc (hIA t htI).2,
          S.rep_covDA (hγ.curveDiffAt S (hIA t htI).1) (hV.alongDiffAt (hIA t htI).1) hc
            (hIA t htI).2, S.riemA_chart hc (hIA t htI).2, ← hTc t htI]
        rfl
      rw [← hq]
      simp only [chartQ, hhddef, hAdef, hA'def, map_neg] at alg ⊢
      linear_combination 2 * alg
    rw [hfirst, hsecond] at hcoef
    exact hcoef

/-! ### G34: assembly -/

set_option maxHeartbeats 2000000 in
theorem surfaceDensityIndex (S : LorentzSpacetimeC2 E X) : SurfaceDensityIndex S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt₁ ht₁b hbD hV10 hV1t hV2b hsrc
  set γ := normalGeo S σ ℓ u₀ with hγdef
  set D := normalDom S σ ℓ u₀ with hDdef
  set F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ with hFdef
  obtain ⟨h0D, hγ0, hv0, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  have hγ : S.IsSpacetimeGeodesic γ D := hmax.1
  have hIccD : Icc 0 b ⊆ D := hγ.2.1.Icc_subset h0D hbD
  have hτD : τ ∈ D := hIccD ⟨hτ.le, by linarith⟩
  obtain ⟨hd, hdH, hdC, hP0, hPτ, hHead⟩ :=
    head_piece S σ ℓ u₀ w hσ V₁ τ hV₁ hV10 hτ hτD hsrc
  -- the pieces of the glued family
  have hFh : ∀ s, ∀ t ∈ Ioo 0 τ, F s =ᶠ[𝓝 t] fun r => headVar S σ ℓ u₀ w V₁ τ s r :=
    fun s t ht => by
      filter_upwards [Iio_mem_nhds ht.2] with r hr
      show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
      rw [surfStartVar, if_pos (Set.mem_Iio.1 hr).le]
  have hF1 : ∀ s, ∀ t ∈ Ioo τ t₁, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V₁ s r := fun s t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
    rw [surfStartVar, if_neg (not_le.2 hr.1), if_pos hr.2.le]
  have hF2 : ∀ s, ∀ t ∈ Ioo t₁ b, F s =ᶠ[𝓝 t] fun r => S.radialVar γ V₂ s r := fun s t ht => by
    filter_upwards [Ioi_mem_nhds ht.1] with r hr
    have hr' : t₁ < r := hr
    show surfStartVar S σ ℓ u₀ w V₁ V₂ τ t₁ s r = _
    rw [surfStartVar, if_neg (not_le.2 (lt_trans hτt₁ hr')), if_neg (not_le.2 hr')]
  have hDh : ∀ t ∈ Ioo 0 τ, t ∈ D := fun t ht => hIccD ⟨ht.1.le, by linarith [ht.2]⟩
  have hD1 : ∀ t ∈ Ioo τ t₁, t ∈ D := fun t ht => hIccD ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD2 : ∀ t ∈ Ioo t₁ b, t ∈ D := fun t ht => hIccD ⟨by linarith [ht.1], ht.2.le⟩
  have cH : ∀ t ∈ Ioo 0 τ, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (2 * (S.indexDensity γ V₁ t + hd t)) :=
    fun t ht => coeffs_congr (hHead t ht) (Eventually.of_forall fun s => gA_vel_congr S (hFh s t ht))
  have cR1 : ∀ t ∈ Ioo τ t₁, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (2 * S.indexDensity γ V₁ t) :=
    fun t ht => coeffs_radial_piece S hγ hV₁ (hD1 t ht) fun s => hF1 s t ht
  have cR2 : ∀ t ∈ Ioo t₁ b, HasFamCoeffs S F t
      (2 * S.gA γ (S.covDA γ V₂) (vel γ) t) (2 * S.indexDensity γ V₂ t) :=
    fun t ht => coeffs_radial_piece S hγ hV₂ (hD2 t ht) fun s => hF2 s t ht
  have hdd : ∀ t ∈ Ioo 0 τ, deriv (headPair S σ ℓ u₀ w V₁ τ) t = hd t :=
    fun t ht => (hdH t (Ioo_subset_Icc_self ht)).deriv
  -- continuity of the coefficient functions on closed pieces
  have cq1 : ∀ t ∈ D, ContinuousAt (S.indexDensity γ V₁) t := fun t ht => (radial_cont S hγ hV₁ ht).1
  have cq2 : ∀ t ∈ D, ContinuousAt (S.indexDensity γ V₂) t := fun t ht => (radial_cont S hγ hV₂ ht).1
  have cp1 : ∀ t ∈ D, ContinuousAt (fun t => S.gA γ (S.covDA γ V₁) (vel γ) t) t :=
    fun t ht => (radial_cont S hγ hV₁ ht).2
  have cp2 : ∀ t ∈ D, ContinuousAt (fun t => S.gA γ (S.covDA γ V₂) (vel γ) t) t :=
    fun t ht => (radial_cont S hγ hV₂ ht).2
  have hsub0 : Icc 0 τ ⊆ D := fun t ht => hIccD ⟨ht.1, by linarith [ht.2]⟩
  have hsub1 : Icc τ t₁ ⊆ D := fun t ht => hIccD ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub2 : Icc t₁ b ⊆ D := fun t ht => hIccD ⟨by linarith [ht.1], ht.2⟩
  have cOn : ∀ {f : ℝ → ℝ} {K : Set ℝ}, K ⊆ D → (∀ t ∈ D, ContinuousAt f t) → ContinuousOn f K :=
    fun hK hf t ht => (hf t (hK ht)).continuousWithinAt
  have gh : ContinuousOn (fun t => 2 * (S.indexDensity γ V₁ t + hd t)) (Icc 0 τ) :=
    continuousOn_const.mul ((cOn hsub0 cq1).add hdC)
  have g1 : ContinuousOn (fun t => 2 * S.indexDensity γ V₁ t) (Icc τ t₁) :=
    continuousOn_const.mul (cOn hsub1 cq1)
  have g2 : ContinuousOn (fun t => 2 * S.indexDensity γ V₂ t) (Icc t₁ b) :=
    continuousOn_const.mul (cOn hsub2 cq2)
  -- `famSecond` / `famFirst` on the pieces
  have qH : ∀ t ∈ Ioo 0 τ, famSecond S F t = 2 * (S.indexDensity γ V₁ t + hd t) :=
    fun t ht => (coeffs_unique (cH t ht)).2
  have q1 : ∀ t ∈ Ioo τ t₁, famSecond S F t = 2 * S.indexDensity γ V₁ t :=
    fun t ht => (coeffs_unique (cR1 t ht)).2
  have q2 : ∀ t ∈ Ioo t₁ b, famSecond S F t = 2 * S.indexDensity γ V₂ t :=
    fun t ht => (coeffs_unique (cR2 t ht)).2
  have pH : ∀ t ∈ Ioo 0 τ, famFirst S F t = 2 * S.gA γ (S.covDA γ V₁) (vel γ) t :=
    fun t ht => (coeffs_unique (cH t ht)).1
  have p1 : ∀ t ∈ Ioo τ t₁, famFirst S F t = 2 * S.gA γ (S.covDA γ V₁) (vel γ) t :=
    fun t ht => (coeffs_unique (cR1 t ht)).1
  have p2 : ∀ t ∈ Ioo t₁ b, famFirst S F t = 2 * S.gA γ (S.covDA γ V₂) (vel γ) t :=
    fun t ht => (coeffs_unique (cR2 t ht)).1
  -- integrals of `famSecond`
  obtain ⟨iH, eH⟩ := integral_congr_Ioo' hτ.le (gh.intervalIntegrable_of_Icc hτ.le) qH
  obtain ⟨i1, e1⟩ := integral_congr_Ioo' hτt₁.le (g1.intervalIntegrable_of_Icc hτt₁.le) q1
  obtain ⟨i2, e2⟩ := integral_congr_Ioo' ht₁b.le (g2.intervalIntegrable_of_Icc ht₁b.le) q2
  have iq0 : IntervalIntegrable (S.indexDensity γ V₁) volume 0 τ :=
    (cOn hsub0 cq1).intervalIntegrable_of_Icc hτ.le
  have iq1 : IntervalIntegrable (S.indexDensity γ V₁) volume τ t₁ :=
    (cOn hsub1 cq1).intervalIntegrable_of_Icc hτt₁.le
  have ihd : IntervalIntegrable hd volume 0 τ := hdC.intervalIntegrable_of_Icc hτ.le
  have hFTC : ∫ t in (0 : ℝ)..τ, hd t = headPair S σ ℓ u₀ w V₁ τ τ - headPair S σ ℓ u₀ w V₁ τ 0 :=
    integral_eq_sub_of_hasDerivAt (fun t ht => hdH t (by rwa [uIcc_of_le hτ.le] at ht)) ihd
  have hχ : chiForm S σ ℓ u₀ w w = -nullSecondFF S σ ℓ u₀ w w := chiForm_eq S hσ w w
  have hH : (∫ t in (0 : ℝ)..τ, famSecond S F t) =
      2 * (S.indexForm γ V₁ 0 τ + chiForm S σ ℓ u₀ w w) := by
    rw [eH, intervalIntegral.integral_const_mul, intervalIntegral.integral_add iq0 ihd, hFTC, hPτ,
      hP0, hχ]
    unfold LorentzSpacetimeC2.indexForm
    ring
  have hR1 : (∫ t in τ..t₁, famSecond S F t) = 2 * S.indexForm γ V₁ τ t₁ := by
    rw [e1, intervalIntegral.integral_const_mul]
    rfl
  have hR2 : (∫ t in t₁..b, famSecond S F t) = 2 * S.indexForm γ V₂ t₁ b := by
    rw [e2, intervalIntegral.integral_const_mul]
    rfl
  have hadd : S.indexForm γ V₁ 0 τ + S.indexForm γ V₁ τ t₁ = S.indexForm γ V₁ 0 t₁ := by
    unfold LorentzSpacetimeC2.indexForm
    exact intervalIntegral.integral_add_adjacent_intervals iq0 iq1
  have iAll : IntervalIntegrable (famSecond S F) volume 0 b := (iH.trans i1).trans i2
  have hAll : (∫ t in (0 : ℝ)..b, famSecond S F t) = 2 * surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iH.trans i1) i2,
      ← intervalIntegral.integral_add_adjacent_intervals iH i1, hH, hR1, hR2]
    simp only [surfaceIndex]
    rw [← hadd]
    ring
  -- integral of `famFirst`
  have gp0 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (Icc 0 τ) :=
    continuousOn_const.mul (cOn hsub0 cp1)
  have gp1 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₁) (vel γ) t) (Icc τ t₁) :=
    continuousOn_const.mul (cOn hsub1 cp1)
  have gp2 : ContinuousOn (fun t => 2 * S.gA γ (S.covDA γ V₂) (vel γ) t) (Icc t₁ b) :=
    continuousOn_const.mul (cOn hsub2 cp2)
  obtain ⟨-, fH⟩ := integral_congr_Ioo' hτ.le (gp0.intervalIntegrable_of_Icc hτ.le) pH
  obtain ⟨-, f1⟩ := integral_congr_Ioo' hτt₁.le (gp1.intervalIntegrable_of_Icc hτt₁.le) p1
  obtain ⟨-, f2⟩ := integral_congr_Ioo' ht₁b.le (gp2.intervalIntegrable_of_Icc ht₁b.le) p2
  have ftc : ∀ {V : ℝ → E} {a c : ℝ}, C1Along γ V D → a ≤ c → Icc a c ⊆ D →
      ContinuousOn (fun t => S.gA γ (S.covDA γ V) (vel γ) t) (Icc a c) →
      (∫ t in a..c, 2 * S.gA γ (S.covDA γ V) (vel γ) t) =
        2 * (S.gA γ V (vel γ) c - S.gA γ V (vel γ) a) := by
    intro V a c hV hac hsub hcont
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_gAV S hγ hV (hsub (by rwa [uIcc_of_le hac] at ht)))
      (hcont.intervalIntegrable_of_Icc hac)]
  have iF0 : IntervalIntegrable (famFirst S F) volume 0 τ :=
    (integral_congr_Ioo' hτ.le (gp0.intervalIntegrable_of_Icc hτ.le) pH).1
  have iF1 : IntervalIntegrable (famFirst S F) volume τ t₁ :=
    (integral_congr_Ioo' hτt₁.le (gp1.intervalIntegrable_of_Icc hτt₁.le) p1).1
  have iF2 : IntervalIntegrable (famFirst S F) volume t₁ b :=
    (integral_congr_Ioo' ht₁b.le (gp2.intervalIntegrable_of_Icc ht₁b.le) p2).1
  have hnorm : S.gA γ V₁ (vel γ) 0 = 0 := by
    have h := (hσ.2.2.2.2.1.self_of_nhds).2 w
    have hγ0' : γ 0 = σ u₀ := hγ0
    show (S.met (γ 0)).g (chartAt E (γ 0) (γ 0)) (V₁ 0) (vel γ 0) = 0
    rw [hv0, hV10, hγ0', (S.met (σ u₀)).symm (S.met_mem_U (σ u₀))]
    exact h
  have hend : S.gA γ V₂ (vel γ) b = 0 := by
    show (S.met (γ b)).g _ (V₂ b) (vel γ b) = 0
    rw [hV2b, map_zero, zero_apply]
  have hjoin : S.gA γ V₁ (vel γ) t₁ = S.gA γ V₂ (vel γ) t₁ := by
    show (S.met (γ t₁)).g _ (V₁ t₁) (vel γ t₁) = (S.met (γ t₁)).g _ (V₂ t₁) (vel γ t₁)
    rw [hV1t]
  have hFirst : (∫ t in (0 : ℝ)..b, famFirst S F t) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (iF0.trans iF1) iF2,
      ← intervalIntegral.integral_add_adjacent_intervals iF0 iF1, fH, f1, f2,
      ftc hV₁ hτ.le hsub0 (cOn hsub0 cp1), ftc hV₁ hτt₁.le hsub1 (cOn hsub1 cp1),
      ftc hV₂ ht₁b.le hsub2 (cOn hsub2 cp2), hnorm, hend, hjoin]
    ring
  refine ⟨fun t ht => ⟨?_, ?_⟩, cR1, cR2, hP0, hPτ, ?_, ?_, ?_, iAll, hH, hAll, hFirst⟩
  · rw [hdd t ht]; exact hdH t (Ioo_subset_Icc_self ht)
  · rw [hdd t ht]; exact cH t ht
  · exact (gh.mono Ioo_subset_Icc_self).congr fun t ht => qH t ht
  · exact (g1.mono Ioo_subset_Icc_self).congr fun t ht => q1 t ht
  · exact (g2.mono Ioo_subset_Icc_self).congr fun t ht => q2 t ht

/-! ### G35 -/

set_option maxHeartbeats 2000000 in
theorem surfaceCorrectionDichotomy (S : LorentzSpacetimeC2 E X) : SurfaceCorrectionDichotomy S := by
  intro d σ ℓ u₀ w hσ V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt₁ ht₁b hbD hV10 hV1t hV2b hsrc
  obtain ⟨-, -, -, -, -, hc1, hc2, hc3, hint, -, hI, -⟩ := surfaceDensityIndex S d σ ℓ u₀ w hσ
    V₁ V₂ τ t₁ b hV₁ hV₂ hτ hτt₁ ht₁b hbD hV10 hV1t hV2b hsrc
  set F := surfFam S σ ℓ u₀ w V₁ V₂ τ t₁ with hFdef
  set Q := famSecond S F with hQdef
  set SI := surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b with hSIdef
  have hb : 0 < b := by linarith
  set avg := 2 * SI / b with havg
  have hQc : ∀ t ∈ pieceSet τ t₁ b, ContinuousAt Q t := by
    rintro t ((ht | ht) | ht)
    · exact hc1.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · exact hc2.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · exact hc3.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hQm : ∀ t ∈ pieceSet τ t₁ b,
      StronglyMeasurableAtFilter (fun r => Q r - avg) (𝓝 t) volume := by
    rintro t ((ht | ht) | ht)
    · exact (hc1.sub continuousOn_const).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact (hc2.sub continuousOn_const).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact (hc3.sub continuousOn_const).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hpc : ∀ t ∈ pieceSet τ t₁ b, t ∈ Ioo 0 b := by
    rintro t ((ht | ht) | ht)
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  have hiQa : IntervalIntegrable (fun r => Q r - avg) volume 0 b := hint.sub intervalIntegrable_const
  refine ⟨?_, ?_⟩
  · -- (a) the averaging profile and every correction with it
    refine ⟨fun t => 1 / 4 * ∫ r in (0 : ℝ)..t, (Q r - avg), by simp, ?_, ?_, ?_, ?_⟩
    · show 1 / 4 * ∫ r in (0 : ℝ)..b, (Q r - avg) = 0
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hI,
        intervalIntegral.integral_const, smul_eq_mul, havg]
      field_simp
      ring
    · have h := intervalIntegral.continuousOn_primitive_interval' hiQa left_mem_uIcc
      rw [uIcc_of_le hb.le] at h
      exact continuousOn_const.mul h
    · intro t ht
      have hsub : IntervalIntegrable (fun r => Q r - avg) volume 0 t :=
        hiQa.mono_set (by
          rw [uIcc_of_le hb.le, uIcc_of_le (hpc t ht).1.le]
          exact Icc_subset_Icc le_rfl (hpc t ht).2.le)
      have h := intervalIntegral.integral_hasDerivAt_right hsub
        (hQm t ht) ((hQc t ht).sub continuousAt_const)
      have h2 := h.const_mul (1 / 4 : ℝ)
      refine h2.congr_deriv ?_
      ring
    · intro c' hcorr t ht
      have hcentral : ∀ r ∈ Icc 0 b, F 0 r = normalGeo S σ ℓ u₀ r := by
        obtain ⟨-, hall⟩ := surfaceStartBridge S d σ ℓ u₀ w hσ V₁ V₂ t₁ b hV₁ hV₂
          (by linarith) ht₁b hbD hV10 hV1t hV2b
        obtain ⟨δ, hSV⟩ := hall τ hτ hτt₁ hsrc
        exact hSV.2.2.2.2.2.1
      obtain ⟨h0D, -, -, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
      have hIccD : Icc 0 b ⊆ normalDom S σ ℓ u₀ := hmax.1.2.1.Icc_subset h0D hbD
      have htb := hpc t ht
      have hbase : ∀ᶠ r in 𝓝 t, F 0 r = normalGeo S σ ℓ u₀ r := by
        filter_upwards [Ioo_mem_nhds htb.1 htb.2] with r hr
        exact hcentral r (Ioo_subset_Icc_self hr)
      obtain ⟨-, -, -, -, hfin⟩ := (correctionCoefficient S).2 F c' (normalGeo S σ ℓ u₀)
        (normalDom S σ ℓ u₀) t _ hmax.1 (hIccD (Ioo_subset_Icc_self htb)) hbase (hcorr t ht)
      have hder : HasDerivAt (fun t => 1 / 4 * ∫ r in (0 : ℝ)..t, (Q r - avg)) ((Q t - avg) / 4) t := by
        have hsub : IntervalIntegrable (fun r => Q r - avg) volume 0 t :=
          hiQa.mono_set (by
            rw [uIcc_of_le hb.le, uIcc_of_le htb.1.le]
            exact Icc_subset_Icc le_rfl htb.2.le)
        have h := intervalIntegral.integral_hasDerivAt_right hsub
          (hQm t ht) ((hQc t ht).sub continuousAt_const)
        exact (h.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      rw [hfin, hder.deriv]
      show Q t - 4 * ((Q t - avg) / 4) = avg
      ring
  · -- (b) obstruction
    intro hSI ν ν' hνc h0 hbν hder hint'
    by_contra hcon
    push Not at hcon
    have hsub0 : Icc 0 τ ⊆ Icc 0 b := Icc_subset_Icc le_rfl (by linarith)
    have hsub1 : Icc τ t₁ ⊆ Icc 0 b := Icc_subset_Icc hτ.le (by linarith)
    have hsub2 : Icc t₁ b ⊆ Icc 0 b := Icc_subset_Icc (by linarith) le_rfl
    have hmono : ∀ {a c : ℝ}, Icc a c ⊆ Icc 0 b → a ≤ c →
        ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume 0 b → IntervalIntegrable f volume a c :=
      fun h hac f hf => hf.mono_set (by rw [uIcc_of_le hb.le, uIcc_of_le hac]; exact h)
    have hν0 := integral_eq_sub_of_hasDerivAt_of_le hτ.le (hνc.mono hsub0)
      (fun x hx => hder x (Or.inl (Or.inl hx))) (hmono hsub0 hτ.le hint')
    have hν1 := integral_eq_sub_of_hasDerivAt_of_le hτt₁.le (hνc.mono hsub1)
      (fun x hx => hder x (Or.inl (Or.inr hx))) (hmono hsub1 hτt₁.le hint')
    have hν2 := integral_eq_sub_of_hasDerivAt_of_le ht₁b.le (hνc.mono hsub2)
      (fun x hx => hder x (Or.inr hx)) (hmono hsub2 ht₁b.le hint')
    have hfi : IntervalIntegrable (fun t => -(Q t - 4 * ν' t)) volume 0 b :=
      (hint.sub (hint'.const_mul 4)).neg
    have hpos : ∀ {a c : ℝ}, a < c → Icc a c ⊆ Icc 0 b → (∀ x ∈ Ioo a c, x ∈ pieceSet τ t₁ b) →
        0 < ∫ t in a..c, -(Q t - 4 * ν' t) := fun hac hs hp =>
      intervalIntegral.intervalIntegral_pos_of_pos_on (hmono hs hac.le hfi)
        (fun x hx => by have := hcon x (hp x hx); linarith) hac
    have P0 := hpos hτ hsub0 fun x hx => Or.inl (Or.inl hx)
    have P1 := hpos hτt₁ hsub1 fun x hx => Or.inl (Or.inr hx)
    have P2 := hpos ht₁b hsub2 fun x hx => Or.inr hx
    have hsum : (∫ t in (0 : ℝ)..b, -(Q t - 4 * ν' t)) =
        (∫ t in (0 : ℝ)..τ, -(Q t - 4 * ν' t)) + (∫ t in τ..t₁, -(Q t - 4 * ν' t)) +
          ∫ t in t₁..b, -(Q t - 4 * ν' t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hmono hsub0 hτ.le hfi)
        (hmono hsub1 hτt₁.le hfi), intervalIntegral.integral_add_adjacent_intervals
        ((hmono hsub0 hτ.le hfi).trans (hmono hsub1 hτt₁.le hfi)) (hmono hsub2 ht₁b.le hfi)]
    have hν' : (∫ t in (0 : ℝ)..b, ν' t) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hmono hsub0 hτ.le hint').trans (hmono hsub1 hτt₁.le hint')) (hmono hsub2 ht₁b.le hint'),
        ← intervalIntegral.integral_add_adjacent_intervals (hmono hsub0 hτ.le hint')
        (hmono hsub1 hτt₁.le hint'), hν0, hν1, hν2, h0, hbν]
      ring
    have htot : (∫ t in (0 : ℝ)..b, -(Q t - 4 * ν' t)) = -(2 * SI) := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub hint (hint'.const_mul 4),
        intervalIntegral.integral_const_mul, hI, hν']
      ring
    have : 0 < -(2 * SI) := by rw [← htot, hsum]; linarith
    linarith

/-- **SG-39 main root.** -/
theorem sg39MainRoot (S : LorentzSpacetimeC2 E X) : SG39MainRoot S :=
  ⟨radialDensityCoeff S, correctionCoefficient S, surfaceDensityIndex S,
    surfaceCorrectionDichotomy S⟩

end General

end SG39Spec

end SingularityLab.Geometry
