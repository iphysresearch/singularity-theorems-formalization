import SingularityLab.Geometry.SG24Spec
import SingularityLab.Geometry.C2RadialTime

/-!
# SG-24 §4.1–§4.3: `C¹` regularity of actual Jacobi/parallel fields, tangential affinity,
automatic orthogonality of a conjugate witness, nonzero end covariant derivative and `α > 0`

(The smooth ↔ `C²` conjugacy bridge of §3 lives in the separate module `C2ConjBridge`, so that no
general SG-24 proof module imports the smooth→`C²` bridge modules.)

Everything is derived from the actual `C²` equations in fixed charts (SG-20 chart dictionary
`isJacobiAlong_iff_chart`/`parallelAt_iff_chart`, the first-order Jacobi system, the SG-20 product
rule `hasDerivAt_gA`, the SG-20 double-initial-value uniqueness `IsJacobiAlong.eqOn₂`) and the
algebraic Lorentz fact `pos_of_perp_timelike`.  No smooth `SmoothAlong`, no `C³` field, no
derivative of the curvature.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ}

/-- An open interval around `t ∈ I` inside `I`, mapped into the preferred chart at `γ t`. -/
theorem exists_chart_interval (hγ : S.IsSpacetimeGeodesic γ I) {t : ℝ} (ht : t ∈ I) :
    ∃ ρ > (0 : ℝ), Ioo (t - ρ) (t + ρ) ⊆ I ∧
      ∀ s ∈ Ioo (t - ρ) (t + ρ), γ s ∈ (chartAt E (γ t)).source := by
  have h1 : I ∈ 𝓝 t := hγ.1.mem_nhds ht
  have h2 : γ ⁻¹' (chartAt E (γ t)).source ∈ 𝓝 t :=
    (hγ.continuousAt S ht).preimage_mem_nhds
      ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E (γ t)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  refine ⟨ρ, hρ, fun s hs => (hball ?_).1, fun s hs => (hball ?_).2⟩ <;>
    rwa [Real.ball_eq_Ioo]

/-- `C¹` from a derivative formula with continuous right-hand side on an open interval. -/
theorem contDiffAt_of_hasDerivAt_on {f f' : ℝ → E} {K : Set ℝ} (hK : IsOpen K) {t : ℝ}
    (ht : t ∈ K) (hd : ∀ s ∈ K, HasDerivAt f (f' s) s) (hc : ContinuousOn f' K) :
    ContDiffAt ℝ 1 f t := by
  have hder : EqOn (deriv f) f' K := fun s hs => (hd s hs).deriv
  have hC : ContDiffOn ℝ 1 f K := by
    have := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (f := f) (n := 0) hK).2
      ⟨fun s hs => (hd s hs).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (hc.congr hder)⟩
    simpa using this
  exact hC.contDiffAt (hK.mem_nhds ht)

/-- **§4.1 (Jacobi)**: an actual Jacobi field along an actual geodesic is `C1Along` on `I`. -/
theorem c1Along_of_jacobi (hγ : S.IsSpacetimeGeodesic γ I) {J : ℝ → E}
    (hJ : S.IsJacobiAlong γ J I) : C1Along γ J I := by
  intro t ht
  obtain ⟨ρ, hρ, hKI, hKc⟩ := S.exists_chart_interval hγ ht
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have hK : IsOpen (Ioo (t - ρ) (t + ρ)) := isOpen_Ioo
  have htK : t ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  have hgeo := LorentzSpacetimeC2.IsSpacetimeGeodesic.chart S hγ hc hK isPreconnected_Ioo
    ⟨t, htK⟩ hKI hKc
  have hJc := (S.isJacobiAlong_iff_chart hγ hK hKI hc hKc).1 fun s hs => hJ s (hKI hs)
  refine contDiffAt_of_hasDerivAt_on hK htK (fun s hs => (hJc.hasDerivAt_sys hs).1) ?_
  intro s hs
  have h1 := (hJc s hs).2.1.continuousAt
  have h2 : ContinuousAt (fun r => (S.metric _ hc).Γ (chartAt E (γ t) (γ r))) s :=
    ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun r => chartAt E (γ t) (γ r))
      ((S.metric _ hc).continuousAt_Γ (hgeo.mem_U s hs)) (hgeo.hasDerivAt s hs).continuousAt
  have h3 := (hgeo.hasDerivAt_deriv s hs).continuousAt
  have h4 := ((hJc.hasDerivAt_sys hs).1).continuousAt
  exact (h1.sub ((h2.clm_apply h3).clm_apply h4)).continuousWithinAt

/-- **§4.1 (parallel)**: an actual parallel field along an actual geodesic is `C1Along` on `I`. -/
theorem c1Along_of_parallel (hγ : S.IsSpacetimeGeodesic γ I) {P : ℝ → E}
    (hP : S.IsParallelAlong γ P I) : C1Along γ P I := by
  intro t ht
  obtain ⟨ρ, hρ, hKI, hKc⟩ := S.exists_chart_interval hγ ht
  have hc : chartAt E (γ t) ∈ atlas E X := chart_mem_atlas E (γ t)
  have hK : IsOpen (Ioo (t - ρ) (t + ρ)) := isOpen_Ioo
  have htK : t ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
  have hgeo := LorentzSpacetimeC2.IsSpacetimeGeodesic.chart S hγ hc hK isPreconnected_Ioo
    ⟨t, htK⟩ hKI hKc
  have hd : ∀ s ∈ Ioo (t - ρ) (t + ρ), HasDerivAt (rep (chartAt E (γ t)) γ P)
      (-(S.metric _ hc).Γ (chartAt E (γ t) (γ s)) (deriv (fun r => chartAt E (γ t) (γ r)) s)
        (rep (chartAt E (γ t)) γ P s)) s := fun s hs =>
    (S.parallelAt_iff_chart (hγ.curveDiffAt S (hKI hs)) hc (hKc s hs)).1 (hP s (hKI hs))
  refine contDiffAt_of_hasDerivAt_on hK htK hd ?_
  intro s hs
  have h2 : ContinuousAt (fun r => (S.metric _ hc).Γ (chartAt E (γ t) (γ r))) s :=
    ContinuousAt.comp (g := (S.metric _ hc).Γ) (f := fun r => chartAt E (γ t) (γ r))
      ((S.metric _ hc).continuousAt_Γ (hgeo.mem_U s hs)) (hgeo.hasDerivAt s hs).continuousAt
  have h3 := (hgeo.hasDerivAt_deriv s hs).continuousAt
  have h4 := (hd s hs).continuousAt
  exact ((h2.clm_apply h3).clm_apply h4).neg.continuousWithinAt

/-- The zero field is an actual Jacobi field with zero covariant derivative. -/
theorem jacobi_zero (hγ : S.IsSpacetimeGeodesic γ I) :
    S.IsJacobiAlong γ (fun _ => (0 : E)) I ∧ ∀ t ∈ I, S.covDA γ (fun _ => (0 : E)) t = 0 := by
  have h := IsJacobiAlong.sum S hγ (∅ : Finset Unit) (fun _ => (0 : ℝ)) (J := fun _ _ => (0 : E))
    (by simp)
  simp only [Finset.sum_empty] at h
  exact h

/-- **§4.2**: `g(γ', D_tJ)` is constant and `g(γ', J)` is affine on `I`. -/
theorem jacobi_tangent_affine (hγ : S.IsSpacetimeGeodesic γ I) {J : ℝ → E}
    (hJ : S.IsJacobiAlong γ J I) :
    ∃ c d : ℝ, ∀ t ∈ I, S.gA γ (vel γ) (S.covDA γ J) t = c ∧ S.gA γ (vel γ) J t = c * t + d := by
  have hv := hγ.parallel_vel S
  have hdh : ∀ u ∈ I, HasDerivAt (S.gA γ (vel γ) (S.covDA γ J)) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1.2
    have hR : S.gA γ (vel γ) (S.covDA γ (S.covDA γ J)) u = 0 := by
      have heq := eq_neg_of_add_eq_zero_left (hJ u hu).2
      simp only [gA, heq, map_neg, riemA, (S.met (γ u)).g_riem_tangent (S.met_mem_U (γ u)),
        neg_zero]
    rwa [show S.gA γ (S.covDA γ (vel γ)) (S.covDA γ J) u = 0 by
      simp [gA, (hv u hu).2], hR, add_zero] at this
  obtain ⟨c, hc⟩ := hγ.1.exists_is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdh u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdh u hu).deriv)
  have hdf : ∀ u ∈ I, HasDerivAt (fun r => S.gA γ (vel γ) J r - c * r) 0 u := fun u hu => by
    have := S.hasDerivAt_gA (hγ.curveDiffAt S hu) (hv u hu).1 (hJ u hu).1.1
    rw [show S.gA γ (S.covDA γ (vel γ)) J u = 0 by simp [gA, (hv u hu).2], zero_add,
      hc u hu] at this
    have h2 := this.fun_sub ((hasDerivAt_id' u).const_mul c)
    simpa using h2
  obtain ⟨d, hd⟩ := hγ.1.exists_is_const_of_deriv_eq_zero hγ.2.1
    (fun u hu => (hdf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdf u hu).deriv)
  exact ⟨c, d, fun t ht => ⟨hc t ht, by have := hd t ht; linarith⟩⟩

/-- **§4.2–4.3**: a conjugate witness is orthogonal (with `D_tJ`) on the whole `I`, its end
covariant derivative is nonzero, and `α > 0` at a timelike end velocity. -/
theorem conjugate_orthogonal (hγ : S.IsSpacetimeGeodesic γ I) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ I)
    (ht₁ : t₁ ∈ I) (h01 : t₀ < t₁) {J : ℝ → E} (hJ : S.IsJacobiAlong γ J I) (hJ0 : J t₀ = 0)
    (hP0 : S.covDA γ J t₀ ≠ 0) (hJ1 : J t₁ = 0) :
    (∀ t ∈ I, S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0) ∧
    S.covDA γ J t₁ ≠ 0 ∧
    (S.gA γ (vel γ) (vel γ) t₁ < 0 → 0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁) := by
  obtain ⟨c, d, hcd⟩ := S.jacobi_tangent_affine hγ hJ
  have e0 : c * t₀ + d = 0 := by
    rw [← (hcd t₀ ht₀).2]; simp [gA, hJ0]
  have e1 : c * t₁ + d = 0 := by
    rw [← (hcd t₁ ht₁).2]; simp [gA, hJ1]
  have hc0 : c = 0 := by
    have : c * (t₁ - t₀) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by linarith)
  have hd0 : d = 0 := by rw [hc0] at e0; linarith
  have horth : ∀ t ∈ I, S.gA γ (vel γ) J t = 0 ∧ S.gA γ (vel γ) (S.covDA γ J) t = 0 :=
    fun t ht => ⟨by rw [(hcd t ht).2, hc0, hd0]; ring, by rw [(hcd t ht).1, hc0]⟩
  have hne : S.covDA γ J t₁ ≠ 0 := by
    intro h
    obtain ⟨hZ, hZ0⟩ := S.jacobi_zero hγ
    have hsub := IsJacobiAlong.eqOn₂ S hγ hγ.1 hγ.2.1 subset_rfl hJ hZ ht₁ hJ1
      (by rw [h, hZ0 t₁ ht₁])
    exact hP0 ((hsub ht₀).2.trans (hZ0 t₀ ht₀))
  refine ⟨horth, hne, fun hT => ?_⟩
  exact (S.met (γ t₁)).lorentz _ (S.met_mem_U (γ t₁)) |>.pos_of_perp_timelike hT
    (horth t₁ ht₁).2 hne

end LorentzSpacetimeC2

/-- **SG-24 §4.1 target.** -/
theorem jacobiParallelC1 : SG24Spec.JacobiParallelC1 (E := E) (X := X) :=
  fun S _ _ _ _ hγ => ⟨S.c1Along_of_jacobi hγ, S.c1Along_of_parallel hγ⟩

/-- **SG-24 §4.2 target.** -/
theorem jacobiTangentAffine : SG24Spec.JacobiTangentAffine (E := E) (X := X) :=
  fun S _ _ _ hγ hJ => S.jacobi_tangent_affine hγ hJ

/-- **SG-24 §4.2–4.3 target.** -/
theorem conjugateOrthogonal : SG24Spec.ConjugateOrthogonal (E := E) (X := X) :=
  fun S _ _ _ _ _ hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1 =>
    S.conjugate_orthogonal hγ ht₀ ht₁ h01 hJ hJ0 hP0 hJ1


end SingularityLab.Geometry
