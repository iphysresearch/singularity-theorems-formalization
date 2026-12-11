import SingularityLab.Geometry.SG40Q2
import SingularityLab.Geometry.C2ChartRepresentativeExtension

/-!
Actual radial correction profiles and a common negative density margin on atlas cells.

Cell-local SG39/40 correction data. Only the displayed closed cell must lie in the selected
chart. A C¹ profile is constructed from the genuine coefficient primitive and then the
checked cutoff extension. Its values match the ONE global primitive at all cell endpoints;
its derivatives may jump across the original SG35 branch junctions. The actual corrected
density has the SAME common coefficient avg and SAME common margin -avg/4 on every cell.
No affine transition, whole radial-branch chart cover, or conclusion provider is introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000

namespace SingularityLab.Geometry

open Set Filter Topology ContinuousLinearMap MeasureTheory
open SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Changing a profile by an actual germ equality preserves the actual corrected curve
density at that point, including a closed-cell endpoint. -/
theorem c2_chartCorr_density_eq_of_profile_germ (S : LorentzSpacetimeC2 E X)
    {e : OpenPartialHomeomorph X E} {F : ℝ → ℝ → X} {ν ν' : ℝ → ℝ}
    {L : ℝ → E} {s t : ℝ} (hν : ν =ᶠ[𝓝 t] ν') :
    famDensity S (chartCorr e F ν L) s t = famDensity S (chartCorr e F ν' L) s t := by
  apply gA_vel_congr S
  filter_upwards [hν] with r hr
  simp only [chartCorr, hr]

/-- The finite-cell primitive profile has a genuine global C¹ extension. The derivative at
the endpoints is the selected branch's extension derivative; only VALUES are glued. -/
theorem c2_nu_piece_global_c1 {Q Qi ν : ℝ → ℝ} {avg a c l r : ℝ}
    (hla : l < a) (hac : a ≤ c) (hcr : c < r)
    (hQi : ContinuousOn Qi (Ioo l r)) (hQQ : ∀ t ∈ Ioo a c, Q t = Qi t)
    (hν : ∀ t ∈ Icc a c, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)) :
    ∃ νe : ℝ → ℝ, ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc a c) ∧
      ∀ t ∈ Icc a c, HasDerivAt νe ((Qi t - avg) / 4) t := by
  obtain ⟨νi, hd, hc, heq⟩ := nu_piece hla hac hcr hQi hQQ hν
  have hC1 : ∀ t ∈ Icc a c, ContDiffAt ℝ 1 νi t := by
    intro t ht
    exact c1_of_hasDerivAt_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩ hd hc
  obtain ⟨νe, hνe, -, hνeq, hnear⟩ := c2_exists_global_c1_extension_on_cell hC1
  refine ⟨νe, hνe, fun t ht => (hνeq ht).trans (heq t ht), fun t ht => ?_⟩
  exact (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq (hnear t ht)

/-- Two independently constructed cell profiles equal one global primitive, so their
endpoint values coincide without requiring derivative matching. -/
theorem c2_cell_profile_endpoint_eq {ν νL νR : ℝ → ℝ} {a t b : ℝ}
    (hat : a ≤ t) (htb : t ≤ b)
    (hL : EqOn νL ν (Icc a t)) (hR : EqOn νR ν (Icc t b)) : νL t = νR t :=
  (hL ⟨hat, le_rfl⟩).trans (hR ⟨le_rfl, htb⟩).symm

/-- Uniform Peano error about the CONSTANT negative coefficient gives an explicit common
quadratic margin. It does not need a compactness maximum of varying coefficients. -/
theorem c2_constant_peano_negative_margin {D : ℝ → ℝ → ℝ} {K : Set ℝ} {avg : ℝ}
    (havg : avg < 0)
    (hP : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ K,
      |D s t - s ^ 2 / 2 * avg| ≤ ε * s ^ 2) :
    0 < -avg / 4 ∧ ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ K,
      D s t ≤ -(-avg / 4) * s ^ 2 := by
  have hκ : 0 < -avg / 4 := by linarith
  obtain ⟨δ, hδ, hbound⟩ := hP (-avg / 4) hκ
  refine ⟨hκ, δ, hδ, fun s hs t ht => ?_⟩
  have h := (abs_le.mp (hbound s hs t ht)).2
  nlinarith [sq_nonneg s]

/-- Actual radial corrections on an arbitrary strict atlas cell have a global C¹ profile,
uniform Peano expansion and the common explicit raw negative margin. Only THIS cell must
lie in e.source; all geometric coefficients are from the actual radial geodesic family. -/
theorem c2_radial_cell_profile_margin (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a c, γ t ∈ e.source)
    (hnull : ∀ t ∈ I, S.gA γ (vel γ) (vel γ) t = 0)
    (hscr : ∀ t ∈ I, S.gA γ V (vel γ) t = 0)
    {L : ℝ → E} (hL : ContDiff ℝ 1 L)
    (hn : ∀ t ∈ Icc a c, (S.metric e he).g (e (γ t)) (L t)
      (deriv (fun r => e (γ r)) t) = -1)
    {Q ν : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo a c, Q t = famSecond S (radialFam S γ V) t)
    (hν : ∀ t ∈ Icc a c, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)) :
    ∃ νe : ℝ → ℝ, ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc a c) ∧
      (∀ t ∈ Icc a c, HasDerivAt νe
        ((2 * SG23Spec.gSecond S γ V 0 t - avg) / 4) t) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a c,
        |famDensity S (chartCorr e (radialFam S γ V) νe L) s t - s ^ 2 / 2 * avg| ≤ ε * s ^ 2) ∧
      0 < -avg / 4 ∧ ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a c,
        famDensity S (chartCorr e (radialFam S γ V) νe L) s t ≤ -(-avg / 4) * s ^ 2 := by
  obtain ⟨η, l, r, hη, hl, hr, hsubI, hF0, hbox, hx, hu, hD2, hbase⟩ :=
    radial_box S hγ hV hac hsub he hsrc
  have hcoef : ∀ t ∈ Ioo a c, Q t = 2 * SG23Spec.gSecond S γ V 0 t := by
    intro t ht
    rw [hQ t ht]
    exact (coeffs_of_box S hη (D₁ := fun s t => 2 * SG23Spec.gPU S γ V s t)
      (D₂ := fun s t => 2 * SG23Spec.gSecond S γ V s t)
      (fun s hs => ⟨(hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.1,
        (hbox s hs t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2.2⟩)).2
  have hQc : ContinuousOn (fun t => 2 * SG23Spec.gSecond S γ V 0 t) (Ioo l r) := by
    have h := ContinuousOn.comp (g := fun p : ℝ × ℝ => 2 * SG23Spec.gSecond S γ V p.1 p.2)
      (f := fun t : ℝ => ((0 : ℝ), t)) (s := Ioo l r) hD2
      (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨by linarith, hη⟩, ht⟩
    simpa only [Function.comp_def] using h
  obtain ⟨νi, hνid, hνic, hνieq⟩ := nu_piece (avg := avg) hl hac.le hr hQc hcoef hν
  have hC1 : ∀ t ∈ Icc a c, ContDiffAt ℝ 1 νi t := by
    intro t ht
    exact c1_of_hasDerivAt_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩ hνid hνic
  obtain ⟨νe, hνe, -, hνeq, hnear⟩ := c2_exists_global_c1_extension_on_cell hC1
  have hdens : ∀ s : ℝ, ∀ t ∈ Icc a c,
      famDensity S (chartCorr e (radialFam S γ V) νe L) s t =
      famDensity S (chartCorr e (radialFam S γ V) νi L) s t :=
    fun s t ht => c2_chartCorr_density_eq_of_profile_germ S
      (e := e) (F := radialFam S γ V) (ν := νe) (ν' := νi) (L := L)
      (s := s) (t := t) (hnear t ht)
  have hP0 : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a c,
      |famDensity S (chartCorr e (radialFam S γ V) νi L) s t - s ^ 2 / 2 *
        (2 * SG23Spec.gSecond S γ V 0 t -
          4 * ((2 * SG23Spec.gSecond S γ V 0 t - avg) / 4))| ≤ ε * s ^ 2 :=
    (correctedPieceCriterion S (radialFam S γ V) γ I e he νi
    (fun t => (2 * SG23Spec.gSecond S γ V 0 t - avg) / 4) L (deriv L)
    (fun s t => 2 * SG23Spec.gPU S γ V s t) (fun s t => 2 * SG23Spec.gSecond S γ V s t)
    a c η l r hγ hsubI hl hac hr hη hF0 hbox hx hu hD2
    (fun t ht => ⟨hνid t ht, ((hL.differentiable one_ne_zero) t).hasDerivAt⟩) hνic
    (hL.continuous_deriv le_rfl).continuousOn hn
    (fun t ht => by
      have h : radialFam S γ V 0 =ᶠ[𝓝 t] γ := Filter.mem_of_superset
        (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) fun r' hr' => hF0 r' hr'
      show S.gA (radialFam S γ V 0) (vel (radialFam S γ V 0))
        (vel (radialFam S γ V 0)) t = 0
      rw [gA_vel_congr S h]
      exact hnull t (hsub ht))
    (fun t ht => by
      show 2 * SG23Spec.gPU S γ V 0 t = 0
      rw [(hbase t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
        screen_cov S hγ hV hscr (hsub ht), mul_zero])).1
  have hP : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ t ∈ Icc a c,
      |famDensity S (chartCorr e (radialFam S γ V) νe L) s t - s ^ 2 / 2 * avg| ≤ ε * s ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hP0 ε hε
    refine ⟨δ, hδ, fun s hs t ht => ?_⟩
    have hc : 2 * SG23Spec.gSecond S γ V 0 t -
        4 * ((2 * SG23Spec.gSecond S γ V 0 t - avg) / 4) = avg := by ring
    rw [hdens s t ht]
    simpa only [hc] using hbound s hs t ht
  obtain ⟨hκ, δ, hδ, hmargin⟩ := c2_constant_peano_negative_margin havg hP
  refine ⟨νe, hνe, fun t ht => (hνeq ht).trans (hνieq t ht), ?_, hP, hκ, δ, hδ, hmargin⟩
  intro t ht
  exact (hνid t ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr_of_eventuallyEq (hnear t ht)

end SingularityLab.Geometry
