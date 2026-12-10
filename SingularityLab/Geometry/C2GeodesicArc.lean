import SingularityLab.Geometry.C2StrongCausalBase
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
Actual normalized affine arcs of a given actual null geodesic,
and a genuine nearby distinct past point from nonzero future velocity. These support the
actual jbar propagation port, including closed-null-loop cases, without an alignment provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

theorem c2_geodesic_normalized_null_arc {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D)
    (hC : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t))
    (hnull : ∀ t ∈ D, S.gA G (vel G) (vel G) t = 0)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) :
    ∃ κ : ℝ, 0 < κ ∧
      S.IsSpacetimeGeodesic (fun r => G ((b - a) * r + a)) (Ioo (-κ) (1 + κ)) ∧
      S.CCPiece (fun r => G ((b - a) * r + a)) 0 1 ∧
      (∀ r ∈ Icc (0 : ℝ) 1, S.gA (fun u => G ((b - a) * u + a))
        (vel (fun u => G ((b - a) * u + a)))
        (vel (fun u => G ((b - a) * u + a))) r = 0) ∧
      (∀ r ∈ Ioo (-κ) (1 + κ), (b - a) * r + a ∈ D) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hA := hG.comp_affine' hL.ne' a
  let J : Set ℝ := (fun r => (b - a) * r + a) ⁻¹' D
  have h0 : (0 : ℝ) ∈ J := by simpa only [J, mem_preimage, mul_zero, zero_add] using ha
  have h1 : (1 : ℝ) ∈ J := by
    change (b - a) * 1 + a ∈ D
    simpa only [mul_one, sub_add_cancel] using hb
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.1 hA.1 0 h0
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hA.1 1 h1
  let κ : ℝ := min ε₀ ε₁ / 2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ₀ : κ < ε₀ := by dsimp only [κ]; linarith [min_le_left ε₀ ε₁]
  have hκ₁ : κ < ε₁ := by dsimp only [κ]; linarith [min_le_right ε₀ ε₁]
  have hleft : -κ ∈ J := hball₀ (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hκ] using hκ₀)
  have hright : 1 + κ ∈ J := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, (show 1 + κ - 1 = κ by ring), abs_of_pos hκ]
    exact hκ₁)
  have hsub : Ioo (-κ) (1 + κ) ⊆ J :=
    Ioo_subset_Icc_self.trans (hA.2.1.Icc_subset hleft hright)
  have hgeo := hA.congr_mono S isOpen_Ioo isPreconnected_Ioo
    ⟨0, ⟨by linarith, by linarith⟩⟩ hsub (fun _ _ => rfl)
  have hsubab : Icc a b ⊆ D := hG.2.1.Icc_subset ha hb
  have hcc := (c2_ccPiece_geodesic hG hab hsubab
    (fun t ht => hC t (hsubab ht))).comp_affine (l := b - a) (m := a) hL
  have hcc01 : S.CCPiece (fun r => G ((b - a) * r + a)) 0 1 := by
    simpa only [sub_self, zero_div, div_self hL.ne'] using hcc
  refine ⟨κ, hκ, hgeo, hcc01, ?_, hsub⟩
  intro r hr
  have hrJ : r ∈ J := hsub ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [gA_comp_affine, hnull _ hrJ, mul_zero]

/-- Future velocity is genuinely nonzero in a scalar chart clock. Hence any earlier real
parameter bound has a strictly intermediate point with a different physical image. -/
theorem c2_geodesic_exists_ne_before {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) {s t : ℝ} (ht : t ∈ D) (hst : s < t)
    (hfut : S.IsFutureVecC2 (G t) (vel G t)) :
    ∃ u ∈ Ioo s t, G u ≠ G t := by
  let e := chartAt E (G t)
  let L : E →L[ℝ] ℝ := (S.met (G t)).g (e (G t)) (S.timeVecC2 (G t))
  let f : ℝ → ℝ := fun u => L (e (G u))
  have hsrc : G t ∈ e.source := mem_chart_source E (G t)
  have hread : HasDerivAt (fun u => e (G u)) (vel (E := E) G t) t := by
    have h := hG.hasDerivAt_chart S ht (chart_mem_atlas E (G t)) (mem_chart_source E (G t))
    change HasDerivAt (fun u => e (G u))
      (trD e e (G t) (vel G t)) t at h
    simpa only [trD_self (e := e) hsrc, ContinuousLinearMap.id_apply] using h
  have hd : HasDerivAt f (L (vel G t)) t := L.hasFDerivAt.comp_hasDerivAt t hread
  have hdneg : L (vel G t) < 0 := hfut
  have hnNE : ∀ᶠ u in 𝓝[≠] t, f u ≠ f t := hd.eventually_ne hdneg.ne
  have hn : ∀ᶠ u in 𝓝[<] t, f u ≠ f t :=
    nhdsWithin_mono t (fun u (hu : u < t) => hu.ne) hnNE
  have hev : ∀ᶠ u in 𝓝[<] t, s < u ∧ u < t ∧ G u ≠ G t := by
    filter_upwards [hn, (eventually_gt_nhds hst).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hnu hsu hut
    refine ⟨hsu, hut, ?_⟩
    intro heq
    exact hnu (congrArg (fun x => L (e x)) heq)
  exact hev.exists.imp (fun u hu => ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)

end LorentzSpacetimeC2
end SingularityLab.Geometry
