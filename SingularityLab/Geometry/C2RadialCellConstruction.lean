import SingularityLab.Geometry.C2RadialCellMargin
import SingularityLab.Geometry.C2ChartCorrectionPhase

/-!
One radial cell's entire actual canonical family is constructed
from ONE physical null frame, the actual C¹ screen variation and actual primitive data.
The raw phase, global C¹ Le/νe, radius and common negative margin are CONCLUSIONS here.
No TLPiece or global Chron conclusion is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory SG32Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Actual canonical corrected radial cell, ready for the nonlinear repair theorem.
The only coefficient/profile inputs are the actual Q equality and primitive difference.
The parallel partner, profile, phase regularity, actual velocity, source radius and margin
are all constructed from checked theorems. -/
theorem c2_radial_cell_construction (S : LorentzSpacetimeC2 E X)
    {γ : ℝ → X} {I : Set ℝ} {n V : ℝ → E} {d : ℕ} {screen : Fin d → ℝ → E}
    (F : S.IsNullFrameAlong γ n screen I) (hV : C1Along γ V I)
    (hscr : ∀ t ∈ I, S.gA γ V (vel γ) t = 0)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source)
    {Q ν : ℝ → ℝ} {avg : ℝ} (havg : avg < 0)
    (hQ : ∀ t ∈ Ioo a b, Q t = famSecond S (radialFam S γ V) t)
    (hν : ∀ t ∈ Icc a b, ν t = ν a + 1 / 4 * ∫ x in a..t, (Q x - avg)) :
    ∃ (Le : ℝ → E) (νe : ℝ → ℝ) (ρ : ℝ),
      ContDiff ℝ 1 Le ∧ EqOn Le (rep e γ n) (Icc a b) ∧
      (∀ t ∈ Icc a b, (S.metric e he).g (e (γ t)) (Le t)
        (deriv (fun r => e (γ r)) t) = -1) ∧
      ContDiff ℝ 1 νe ∧ EqOn νe ν (Icc a b) ∧ 0 < ρ ∧ 0 < -avg / 4 ∧
      let C : ℝ → ℝ → X := chartCorr e (radialFam S γ V) νe Le
      let w : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity e (radialFam S γ V) νe Le (s, t)
      (∀ s : ℝ, |s| ≤ ρ → ∀ t ∈ Icc a b, C s t ∈ e.source) ∧
      ContinuousOn (fun p : ℝ × ℝ => e (C p.1 p.2)) (Icc (-ρ) ρ ×ˢ Icc a b) ∧
      ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc (-ρ) ρ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, C 0 t = γ t ∧
        ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => e (C p.1 p.2)) (0, t) ∧
        ContinuousAt (fun p : ℝ × ℝ => w p.1 p.2) (0, t)) ∧
      ∀ s : ℝ, |s| < ρ → ∀ t ∈ Icc a b,
        HasDerivAt (fun r => e (C s r)) (w s t) t ∧
        ContDiffAt ℝ 1 (fun r => e (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
        (S.metric e he).g (e (C s t)) (w s t) (w s t) ≤ -(-avg / 4) * s ^ 2 := by
  obtain ⟨Le, hLe, -, hLeq, -, hn⟩ :=
    c2_nullFrame_chart_partner_extension S F he hsub hsrc
  obtain ⟨νe, hνe, hνeq, -, -, hκ, δm, hδm, hmargin⟩ :=
    c2_radial_cell_profile_margin S F.geod hV hab hsub he hsrc F.null hscr hLe hn havg hQ hν
  obtain ⟨η, l, r, hη, hl, hr, -, -, hbox, hx, hu, -, -⟩ :=
    radial_box S F.geod hV hab hsub he hsrc
  obtain ⟨ρp, hρp, -, hsource, hread, hvel, hcentral, hkin⟩ :=
    c2_chartCorr_phase_box S he (F := radialFam S γ V) (ν := νe) (L := Le)
      (a := a) (b := b) (η := η) (l := l) (r := r) hη hl hr
      (fun s hs t ht => ⟨(hbox s hs t ht).1, (hbox s hs t ht).2.1⟩)
      hx hu hνe hLe
  let ρ : ℝ := min ρp δm
  have hρ : 0 < ρ := lt_min hρp hδm
  have hρp' : ρ ≤ ρp := min_le_left _ _
  have hρm : ρ ≤ δm := min_le_right _ _
  have hstrip : Icc (-ρ) ρ ×ˢ Icc a b ⊆ Icc (-ρp) ρp ×ˢ Icc a b := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans hρp'⟩, hp.2⟩
  refine ⟨Le, νe, ρ, hLe, hLeq, hn, hνe, hνeq, hρ, hκ,
    (fun s hs t ht => hsource s (hs.trans hρp') t ht), hread.mono hstrip,
    hvel.mono hstrip, ?_, ?_⟩
  · intro t ht
    have hc := hcentral t ht
    refine ⟨hc.2.2.2.trans ?_, hc.1, hc.2.1, hc.2.2.1⟩
    exact (S.maxGeo_spec (γ t) (V t) 0).2.1
  · intro s hs t ht
    have hk := hkin s (hs.trans_le hρp') t ht
    refine ⟨hk.1, hk.2.1, hk.2.2.1, ?_⟩
    rw [← hk.2.2.2]
    exact hmargin s (hs.trans_le hρm) t ht

end SingularityLab.Geometry
