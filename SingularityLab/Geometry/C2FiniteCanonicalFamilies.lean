import SingularityLab.Geometry.C2ThreeBlockProfileRestriction
import SingularityLab.Geometry.C2HeadCellConstruction
import SingularityLab.Geometry.C2RadialCellConstruction

/-!
Actual simultaneous finite canonical correction families. Simultaneous finite actual canonical families, constructed from ONE physical
null partner and the EXPLICIT actual SG39 global primitive. No source/phase/margin/TLPiece/
Chron provider is an input. Future pairing and nonlinear repair are the next consumers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec LorentzSpacetimeC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Convert the derived actual chart phase bound back to actual family density. -/
theorem c2_famDensity_le_of_actual_chart_phase (S : LorentzSpacetimeC2 E X)
    {C : ℝ → ℝ → X} {s t q : ℝ} {v : E} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (hsrc : C s t ∈ e.source)
    (hc : ContinuousAt (C s) t) (hd : HasDerivAt (fun r => e (C s r)) v t)
    (hq : (S.metric e he).g (e (C s t)) v v ≤ q) : famDensity S C s t ≤ q := by
  have hdiff := curveDiffAt_of_chart hc he hsrc hd.differentiableAt
  show S.gA (C s) (vel (C s)) (vel (C s)) t ≤ q
  rw [S.gA_vel_chart hdiff he hsrc, hd.deriv]
  exact hq

/-- ONE actual global primitive simultaneously constructs all canonical cell families.
The coefficient/profile facts for each cell are derived from SG39 and actual grid positions.
All quantitative source/C⁰/C¹/density facts are produced by the proved cell constructors. -/
theorem c2_finite_canonical_families (S : LorentzSpacetimeC2 E X)
    {d k N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (σ : (Fin d → ℝ) → X) (ell : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    {n : ℝ → E} {screen : Fin k → ℝ → E}
    (F : S.IsNullFrameAlong (normalGeo S σ ell u₀) n screen (normalDom S σ ell u₀))
    (V₁ V₂ : ℝ → E) (τ t₁ b : ℝ)
    (hV₁ : C1Along (normalGeo S σ ell u₀) V₁ (normalDom S σ ell u₀))
    (hV₂ : C1Along (normalGeo S σ ell u₀) V₂ (normalDom S σ ell u₀))
    (hs₁ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₁ (vel (normalGeo S σ ell u₀)) t = 0)
    (hs₂ : ∀ t ∈ normalDom S σ ell u₀, S.gA (normalGeo S σ ell u₀) V₂ (vel (normalGeo S σ ell u₀)) t = 0)
    (hτ : 0 < τ) (hτt : τ < t₁) (hbt : t₁ < b) (hbD : b ∈ normalDom S σ ell u₀)
    (hV0 : V₁ 0 = surfTan σ u₀ w) (hV12 : V₁ t₁ = V₂ t₁) (hV2b : V₂ b = 0)
    (hsrc₀ : ∀ t ∈ Icc 0 τ, normalGeo S σ ell u₀ t ∈ (chartAt E (σ u₀)).source)
    (hSI : surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b < 0)
    (u : Fin (N₁ + 1) → ℝ) (v : Fin (N₂ + 1) → ℝ) (hu : StrictMono u) (hv : StrictMono v)
    (hu0 : u 0 = τ) (hu1 : u (Fin.last N₁) = t₁) (hv0 : v 0 = t₁) (hv1 : v (Fin.last N₂) = b)
    (e₁ : Fin N₁ → OpenPartialHomeomorph X E) (e₂ : Fin N₂ → OpenPartialHomeomorph X E)
    (hsrc₁ : ∀ j : Fin N₁, e₁ j ∈ atlas E X ∧
      ∀ t ∈ Icc (u j.castSucc) (u j.succ), normalGeo S σ ell u₀ t ∈ (e₁ j).source)
    (hsrc₂ : ∀ j : Fin N₂, e₂ j ∈ atlas E X ∧
      ∀ t ∈ Icc (v j.castSucc) (v j.succ), normalGeo S σ ell u₀ t ∈ (e₂ j).source) :
    let γ := normalGeo S σ ell u₀
    let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
    let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
    let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
    let T := c2ThreeBlockTime u v
    let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
    let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁
    avg < 0 ∧ ν 0 = 0 ∧ ν b = 0 ∧ ContinuousOn ν (Icc 0 b) ∧
    ∃ (Le : ℕ → ℝ → E) (νe : ℕ → ℝ → ℝ) (ρ : ℕ → ℝ),
      ∀ i < N₁ + 1 + N₂,
        ContDiff ℝ 1 (Le i) ∧ EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))) ∧
        ContDiff ℝ 1 (νe i) ∧ EqOn (νe i) ν (Icc (T i) (T (i + 1))) ∧ 0 < ρ i ∧
        let C : ℝ → ℝ → X := chartCorr (e i) (R i) (νe i) (Le i)
        let velC : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
        (∀ s : ℝ, |s| ≤ ρ i → ∀ t ∈ Icc (T i) (T (i + 1)), C s t ∈ (e i).source) ∧
        ContinuousOn (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-(ρ i)) (ρ i) ×ˢ Icc (T i) (T (i + 1))) ∧
        (∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ ∧ C 0 t = γ t ∧
          ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => (e i) (C p.1 p.2)) (0, t) ∧
          ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
        (∀ s : ℝ, |s| < ρ i → ∀ t ∈ Icc (T i) (T (i + 1)),
          HasDerivAt (fun r => (e i) (C s r)) (velC s t) t ∧
          ContDiffAt ℝ 1 (fun r => (e i) (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
          famDensity S (fun s t => C s t) s t ≤ -(-avg / 4) * s ^ 2) ∧
        (i = 0 → ∀ s : ℝ, |s| < ρ i → C s 0 = σ (u₀ + s • w)) := by
  let γ := normalGeo S σ ell u₀
  let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ t₁)
  let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ t₁ b / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  let T := c2ThreeBlockTime u v
  let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
  let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S γ V₁) (radialFam S γ V₂) N₁
  let N := N₁ + 1 + N₂
  obtain ⟨ν', havg, hν0, hνb, hνc, hformula, hscalar⟩ :=
    c2_surface_three_block_primitive S σ ell u₀ w hσ V₁ V₂ τ t₁ b
      hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc₀ hSI u v hu hv hu0 hu1 hv0 hv1
  have hν' : ν' = ν := funext hformula
  subst ν'
  change ∀ i < N,
    (∀ t ∈ Ioo (T i) (T (i + 1)), Q t = famSecond S (R i) t) ∧
    (∀ t ∈ Icc (T i) (T (i + 1)),
      ν t = ν (T i) + 1 / 4 * ∫ x in (T i)..t, (Q x - avg)) at hscalar
  have hj : u (Fin.last N₁) = v 0 := hu1.trans hv0.symm
  have hend := c2ThreeBlockTime_endpoints u v hu0 hu1 hv0 hv1
  have hstep : ∀ i < N, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells u v hu hv hj (by rw [hu0]; exact hτ)
  have hcell := c2ThreeBlockChart_actual_sources (γ := γ) hN₁ hN₂ u v hj
    (chartAt E (σ u₀)) e₁ e₂ (chart_mem_atlas E (σ u₀))
    (by simpa only [hu0] using hsrc₀) hsrc₁ hsrc₂
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hfull : Icc 0 b ⊆ normalDom S σ ell u₀ := F.geod.2.1.Icc_subset h0D hbD
  have hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ normalDom S σ ell u₀ := by
    intro i hi t ht
    have hlo : 0 ≤ T i := by
      simpa only [T, N, hend.1] using (c2_nat_strict_grid_bounds hstep i hi.le).1
    have hhi : T (i + 1) ≤ b := by
      simpa only [T, N, hend.2.2.2] using (c2_nat_strict_grid_bounds hstep (i + 1) (by omega)).2
    exact hfull ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  let P (i : Fin N) (Li : ℝ → E) (νi : ℝ → ℝ) (ρi : ℝ) : Prop :=
    ContDiff ℝ 1 Li ∧ EqOn Li (rep (e i.val) γ n) (Icc (T i.val) (T (i.val + 1))) ∧
    ContDiff ℝ 1 νi ∧ EqOn νi ν (Icc (T i.val) (T (i.val + 1))) ∧ 0 < ρi ∧
    let C := chartCorr (e i.val) (R i.val) νi Li
    let velC : ℝ → ℝ → E := fun s t => c2ChartCorrVelocity (e i.val) (R i.val) νi Li (s, t)
    (∀ s : ℝ, |s| ≤ ρi → ∀ t ∈ Icc (T i.val) (T (i.val + 1)), C s t ∈ (e i.val).source) ∧
    ContinuousOn (fun p : ℝ × ℝ => (e i.val) (C p.1 p.2)) (Icc (-ρi) ρi ×ˢ Icc (T i.val) (T (i.val + 1))) ∧
    ContinuousOn (fun p : ℝ × ℝ => velC p.1 p.2) (Icc (-ρi) ρi ×ˢ Icc (T i.val) (T (i.val + 1))) ∧
    (∀ t ∈ Icc (T i.val) (T (i.val + 1)), (R i.val) 0 =ᶠ[𝓝 t] γ ∧ C 0 t = γ t ∧
      ContinuousAt (fun p : ℝ × ℝ => C p.1 p.2) (0, t) ∧
      ContinuousAt (fun p : ℝ × ℝ => (e i.val) (C p.1 p.2)) (0, t) ∧
      ContinuousAt (fun p : ℝ × ℝ => velC p.1 p.2) (0, t)) ∧
    (∀ s : ℝ, |s| < ρi → ∀ t ∈ Icc (T i.val) (T (i.val + 1)),
      HasDerivAt (fun r => (e i.val) (C s r)) (velC s t) t ∧
      ContDiffAt ℝ 1 (fun r => (e i.val) (C s r)) t ∧ C1CurveAt (E := E) (C s) t ∧
      famDensity S C s t ≤ -(-avg / 4) * s ^ 2) ∧
    (i.val = 0 → ∀ s : ℝ, |s| < ρi → C s 0 = σ (u₀ + s • w))
  have hex : ∀ i : Fin N, ∃ Li νi ρi, P i Li νi ρi := by
    intro i
    by_cases hi0 : i.val = 0
    · have he0 : e i.val = chartAt E (σ u₀) := by simp [e, c2ThreeBlockChart, hi0]
      have hr0 : R i.val = fun s t => headVar S σ ell u₀ w V₁ τ s t := by
        simp [R, c2ThreeBlockRaw, hi0]
      have ht0 : T i.val = 0 := by rw [hi0]; exact hend.1
      have ht1 : T (i.val + 1) = τ := by rw [hi0]; exact hend.2.1
      have hQH : ∀ t ∈ Ioo 0 τ, Q t = famSecond S (fun s t => headVar S σ ell u₀ w V₁ τ s t) t := by
        simpa only [ht0, ht1, hr0] using (hscalar i.val i.isLt).1
      have hνH : ∀ t ∈ Icc 0 τ, ν t = ν 0 + 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg) := by
        simpa only [ht0, ht1] using (hscalar i.val i.isLt).2
      obtain ⟨Li, νi, ρi, hLi, hLeq, hνi, hνeq, hρi, -, hstart, hsource, hread, hvel, hcentral, hkin⟩ :=
        c2_head_cell_construction S σ ell u₀ w hσ F V₁ V₂ τ t₁ b
          hV₁ hV₂ hτ hτt hbt hbD hV0 hV12 hV2b hsrc₀ hs₁ havg hQH hνH hν0
      refine ⟨Li, νi, ρi, ?_⟩
      dsimp only [P]
      rw [he0, hr0, ht0, ht1]
      refine ⟨hLi, hLeq, hνi, hνeq, hρi, hsource, hread, hvel, hcentral, ?_, fun _ => hstart⟩
      intro s hs t ht
      have hk := hkin s hs t ht
      exact ⟨hk.1, hk.2.1, hk.2.2.1,
        c2_famDensity_le_of_actual_chart_phase S
          (C := chartCorr (chartAt E (σ u₀)) (fun s t => headVar S σ ell u₀ w V₁ τ s t) νi Li)
          (s := s) (t := t) (chart_mem_atlas E (σ u₀))
          (hsource s hs.le t ht) hk.2.2.1.1 hk.1 hk.2.2.2⟩
    · have hradial : ∀ (V : ℝ → E), C1Along γ V (normalDom S σ ell u₀) →
          (∀ t ∈ normalDom S σ ell u₀, S.gA γ V (vel γ) t = 0) →
          R i.val = radialFam S γ V → ∃ Li νi ρi, P i Li νi ρi := by
        intro V hV hsV htag
        have hQrad : ∀ t ∈ Ioo (T i.val) (T (i.val + 1)), Q t = famSecond S (radialFam S γ V) t := by
          simpa only [htag] using (hscalar i.val i.isLt).1
        obtain ⟨Li, νi, ρi, hLi, hLeq, -, hνi, hνeq, hρi, -, hsource, hread, hvel, hcentral, hkin⟩ :=
          c2_radial_cell_construction S F hV hsV (hstep i.val i.isLt) (hI i.val i.isLt)
            (hcell i.val i.isLt).1 (hcell i.val i.isLt).2 havg hQrad (hscalar i.val i.isLt).2
        refine ⟨Li, νi, ρi, ?_⟩
        dsimp only [P]
        rw [htag]
        refine ⟨hLi, hLeq, hνi, hνeq, hρi, hsource, hread, hvel, ?_, ?_, fun hz => (hi0 hz).elim⟩
        · intro t ht
          have hbase : (radialFam S γ V) 0 =ᶠ[𝓝 t] γ := Eventually.of_forall
            (fun r => (S.maxGeo_spec (γ r) (V r) 0).2.1)
          exact ⟨hbase, hcentral t ht⟩
        · intro s hs t ht
          have hk := hkin s hs t ht
          exact ⟨hk.1, hk.2.1, hk.2.2.1,
            c2_famDensity_le_of_actual_chart_phase S
              (C := chartCorr (e i.val) (radialFam S γ V) νi Li) (s := s) (t := t)
              (hcell i.val i.isLt).1
              (hsource s hs.le t ht) hk.2.2.1.1 hk.1 hk.2.2.2⟩
      by_cases hi₁ : i.val ≤ N₁
      · exact hradial V₁ hV₁ hs₁ (by simp only [R, c2ThreeBlockRaw, if_neg hi0, if_pos hi₁])
      · exact hradial V₂ hV₂ hs₂ (by simp only [R, c2ThreeBlockRaw, if_neg hi0, if_neg hi₁])
  classical
  choose Lf νf ρf hPf using hex
  let Le : ℕ → ℝ → E := fun i => if hi : i < N then Lf ⟨i, hi⟩ else fun _ => 0
  let νe : ℕ → ℝ → ℝ := fun i => if hi : i < N then νf ⟨i, hi⟩ else fun _ => 0
  let ρ : ℕ → ℝ := fun i => if hi : i < N then ρf ⟨i, hi⟩ else 0
  refine ⟨havg, hν0, hνb, hνc, Le, νe, ρ, fun i hi => ?_⟩
  have hii : i < N := hi
  change P ⟨i, hii⟩ (Le i) (νe i) (ρ i)
  simpa only [Le, νe, ρ, dif_pos hii] using hPf ⟨i, hii⟩

end SingularityLab.Geometry
