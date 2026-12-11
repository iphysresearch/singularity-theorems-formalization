import SingularityLab.Geometry.C2PostFocalAssemblyHelpers
import SingularityLab.Geometry.C2RawJunctionContinuity

/-!
A conditional finite repair consumer for actual canonical families. Every input is an
actual phase/source/derivative/density/future/mismatch assertion about the displayed families.
No TLPiece or Chron assertion is an input. Intrinsic focal data still must instantiate these
ordinary mathematical hypotheses using the actual finite canonical construction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

namespace SingularityLab.Geometry

open Set Filter Topology Asymptotics SG35Spec SG38Spec SG39Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Construct and compose actual nonlinear repairs of a finite canonical list.
For i=0 the previous cell is C₀ and its mismatch is proved identically zero here. -/
theorem c2Chron_of_finite_canonical_repairs (S : LorentzSpacetimeC2 E X)
    {N : ℕ} (hN : 0 < N) {C : ℕ → ℝ → ℝ → X}
    {e : ℕ → OpenPartialHomeomorph X E} {T : ℕ → ℝ}
    {v : ℕ → ℝ → ℝ → E} {ρ : ℕ → ℝ} {γ : ℝ → X} {κ : ℝ}
    (hκ : 0 < κ) (hstep : ∀ i < N, T i < T (i + 1))
    (he : ∀ i < N, e i ∈ atlas E X) (hρ : ∀ i < N, 0 < ρ i)
    (hsrc : ∀ i < N, ∀ s : ℝ, |s| ≤ ρ i → ∀ t ∈ Icc (T i) (T (i + 1)), C i s t ∈ (e i).source)
    (hread : ∀ i < N, ContinuousOn (fun p : ℝ × ℝ => (e i) (C i p.1 p.2))
      (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))))
    (hvel : ∀ i < N, ContinuousOn (fun p : ℝ × ℝ => v i p.1 p.2)
      (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))))
    (hread0 : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun p : ℝ × ℝ => (e i) (C i p.1 p.2)) (0, t))
    (hvel0 : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun p : ℝ × ℝ => v i p.1 p.2) (0, t))
    (hcentral : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), C i 0 t = γ t)
    (hderiv : ∀ i < N, ∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
      HasDerivAt (fun r => (e i) (C i s r)) (v i s t) t)
    (hc1 : ∀ i < N, ∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
      ContDiffAt ℝ 1 (fun r => (e i) (C i s r)) t)
    (hcurve : ∀ i < N, ∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
      C1CurveAt (E := E) (C i s) t)
    (hnegative : ∀ i < N, ∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
      famDensity S (C i) s t ≤ -κ * s ^ 2)
    (hfuture : ∀ (i : ℕ) (hi : i < N),
      (S.metric (e i) (he i hi)).g ((e i) (C i 0 (T i)))
        (S.timeField (e i) (he i hi) ((e i) (C i 0 (T i)))) (v i 0 (T i)) < 0)
    (hΔ : ∀ i : ℕ, 0 < i → i < N →
      c2JunctionMismatch (e i) (C (i - 1)) (C i) (T i) =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2)) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (c2CanonicalCellNode C T s 0) (c2CanonicalCellNode C T s N) := by
  have hactual : ∀ i < N, ContinuousOn (fun p : ℝ × ℝ => C i p.1 p.2)
      (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) := by
    intro i hi
    apply c2_continuousOn_actual_of_chart_read
      (F := fun p : ℝ × ℝ => C i p.1 p.2) (e := e i)
    · intro p hp
      exact hsrc i hi p.1 (abs_le.mpr hp.1) p.2 hp.2
    · exact hread i hi
  apply S.c2Chron_of_finite_eventual_tlPieces hN
    (x := fun s i => c2CanonicalCellNode C T s i)
    (c := c2FiniteRepairedCell C e T) (a := T) (b := fun i => T (i + 1))
  intro i hi
  let j : ℕ := if i = 0 then 0 else i - 1
  have hj : j < N := by dsimp only [j]; split_ifs <;> omega
  have hprev : c2PreviousCanonicalCell C i = C j := by
    by_cases hi0 : i = 0 <;> simp [c2PreviousCanonicalCell, j, hi0]
  have ha : T i ∈ Icc (T i) (T (i + 1)) := ⟨le_rfl, (hstep i hi).le⟩
  have hja : T i ∈ Icc (T j) (T (j + 1)) := by
    by_cases hi0 : i = 0
    · simpa [j, hi0] using ha
    · have hjval : j = i - 1 := if_neg hi0
      have hpi : i - 1 + 1 = i := by omega
      rw [hjval, hpi]
      exact ⟨by simpa only [hpi] using (hstep (i - 1) (by omega)).le, le_rfl⟩
  have hjoin0 : C j 0 (T i) = C i 0 (T i) :=
    (hcentral j hj (T i) hja).trans (hcentral i hi (T i) ha).symm
  let R : ℝ := min (ρ i) (ρ j)
  have hR : 0 < R := lt_min (hρ i hi) (hρ j hj)
  have hRi : R ≤ ρ i := min_le_left _ _
  have hRj : R ≤ ρ j := min_le_right _ _
  have hsubi : Icc (-R) R ⊆ Icc (-(ρ i)) (ρ i) := Icc_subset_Icc (neg_le_neg hRi) hRi
  have hsubj : Icc (-R) R ⊆ Icc (-(ρ j)) (ρ j) := Icc_subset_Icc (neg_le_neg hRj) hRj
  have hleft : ContinuousOn (fun s => C j s (T i)) (Icc (-R) R) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => C j p.1 p.2)
      (f := fun s : ℝ => (s, T i)) (s := Icc (-R) R) (hactual j hj)
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hsubj hs, hja⟩)
  have hright : ContinuousOn (fun s => C i s (T i)) (Icc (-R) R) :=
    ContinuousOn.comp (g := fun p : ℝ × ℝ => C i p.1 p.2)
      (f := fun s : ℝ => (s, T i)) (s := Icc (-R) R) (hactual i hi)
      (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hsubi hs, ha⟩)
  have hsrc0 : C i 0 (T i) ∈ (e i).source :=
    hsrc i hi 0 (by simpa only [abs_zero] using (hρ i hi).le) (T i) ha
  obtain ⟨δJ, hδJ, hδJR, -, hΔcont⟩ :=
    c2_junctionMismatch_continuousOn_shrink (L := C j) (R := C i) (e := e i) (a := T i)
      hR hleft hright hjoin0 hsrc0
  have hδJi : δJ ≤ ρ i := hδJR.trans hRi
  have hstrip : Icc (-δJ) δJ ×ˢ Icc (T i) (T (i + 1)) ⊆
      Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1)) := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2.trans hδJi⟩, hp.2⟩
  have hΔsmall : c2JunctionMismatch (e i) (C j) (C i) (T i) =o[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 2) := by
    by_cases hi0 : i = 0
    · have hz : c2JunctionMismatch (e i) (C j) (C i) (T i) = (fun _ : ℝ => (0 : E)) := by
        funext s
        simp [c2JunctionMismatch, j, hi0]
      rw [hz]
      exact isLittleO_zero _ _
    · simpa only [j, if_neg hi0] using hΔ i (by omega) hi
  have hchartneg : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (T i) (T (i + 1)),
      (S.metric (e i) (he i hi)).g ((e i) (C i s t)) (v i s t) (v i s t) ≤ -κ * s ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδJ] with s hs
    have hsJ : |s| < δJ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    have hsi : |s| < ρ i := hsJ.trans_le hδJi
    intro t ht
    have hd := hderiv i hi s hsi t ht
    have hc := (hcurve i hi s hsi t ht).1
    have hst := hsrc i hi s hsi.le t ht
    have hdiff := curveDiffAt_of_chart hc (he i hi) hst hd.differentiableAt
    have hden : famDensity S (C i) s t =
        (S.metric (e i) (he i hi)).g ((e i) (C i s t)) (v i s t) (v i s t) := by
      show S.gA (C i s) (vel (C i s)) (vel (C i s)) t = _
      rw [S.gA_vel_chart hdiff (he i hi) hst, hd.deriv]
    rw [← hden]
    exact hnegative i hi s hsi t ht
  obtain ⟨δ, hδ, -, hpiece⟩ := c2LinearRepair_tlPiece_eventually S (he i hi)
    (L := C j) (R := C i) (v := v i)
    (Δ := c2JunctionMismatch (e i) (C j) (C i) (T i))
    (a := T i) (b := T (i + 1)) (ρ := δJ) (η := κ)
    (hstep i hi) hδJ hκ rfl hjoin0 (hleft.continuousAt (Icc_mem_nhds (by linarith) hR))
    (fun s hs t ht => hsrc i hi s (hs.trans_le hδJi).le t ht)
    ((hread i hi).mono hstrip) ((hvel i hi).mono hstrip) (hread0 i hi) (hvel0 i hi)
    hΔcont hΔsmall (fun s hs t ht => hderiv i hi s (hs.trans_le hδJi) t ht)
    (fun s hs t ht => hc1 i hi s (hs.trans_le hδJi) t ht) hchartneg (hfuture i hi)
  have hrepair : c2FiniteRepairedCell C e T i =
      c2LinearRepair (e i) (C i) (c2JunctionMismatch (e i) (C j) (C i) (T i))
        (T i) (T (i + 1)) := by
    unfold c2FiniteRepairedCell
    rw [hprev]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  intro hs0
  have hsδ : |s| < δ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
  have hp := hpiece s hs0 hsδ
  have hnodeL : C j s (T i) = c2CanonicalCellNode C T s i := by
    simpa only [hprev] using c2_previousCanonicalCell_node C T s i
  have hnodeR : c2CanonicalCellNode C T s (i + 1) = C i s (T (i + 1)) := by
    have hi1 : i + 1 ≠ 0 := by omega
    have hpred : i + 1 - 1 = i := by omega
    simp only [c2CanonicalCellNode, if_neg hi1, hpred]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hrepair] using hp.1
  · simpa only [hrepair] using hp.2.1.trans hnodeL
  · simpa only [hrepair] using hp.2.2.1.trans hnodeR.symm

end SingularityLab.Geometry
