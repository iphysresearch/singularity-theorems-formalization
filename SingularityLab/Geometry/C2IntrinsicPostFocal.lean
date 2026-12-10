import SingularityLab.Geometry.C2TrappedFocalEvent
import SingularityLab.Geometry.C2FiniteCanonicalFamilies
import SingularityLab.Geometry.C2FiniteCanonicalCompatibility
import SingularityLab.Geometry.C2FiniteRepairedChron
import SingularityLab.Geometry.C2IntrinsicJunctionInputs

/-!
Actual intrinsic post-focal connection on a finite atlas cover.
The final actual intrinsic post-focal wrapper. Its only inputs are the actual focal-index
certificate, actual null-normal surface, ONE initial future normal and the SPECIFIED b in
the actual maximal domain after its focal time. No chart/phase/TLPiece/Chron provider,
affine transition assumption or whole-ray one/two-chart cover is an input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

namespace SingularityLab.Geometry

open Set Filter Topology MeasureTheory
open SG32Spec SG34Spec SG35Spec SG38Spec SG39Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}
variable {d : ℕ} [NeZero d] {σ : (Fin d → ℝ) → X} {ell : (Fin d → ℝ) → E}
  {u₀ : Fin d → ℝ} {u : Fin d → Fin d → ℝ} {J : Fin d → ℝ → E}

/-- Actual future-timelike connection to the SPECIFIED post-focal endpoint, with moved
start on the original surface parameterization. Only this normal's initial future value
is used. No completeness assumption is needed for b in the actual domain. -/
theorem C2FocalTimeCertificate.chron_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, F.c a • u a)) (normalGeo S σ ell u₀ b) := by
  let w : Fin d → ℝ := ∑ a, F.c a • u a
  let γ := normalGeo S σ ell u₀
  let I := normalDom S σ ell u₀
  obtain ⟨V₁, V₂, hV₁, hV₂, hscreen, hV0, hV12, hV2b, hSI⟩ := F.negative_index b hbD htb
  obtain ⟨-, τ, hτ, hτt, hτD, hsrc₀⟩ := c2_normal_future_small_head S hσ hfut F.t₁_pos
  obtain ⟨h0D, -, -, -⟩ := normalGeo_spec S (σ := σ) (ℓ := ell) (u₀ := u₀)
  have hfull : Icc 0 b ⊆ I := F.nullFrame.geod.2.1.Icc_subset h0D hbD
  have hcont₁ : ContinuousOn γ (Icc τ F.t₁) := by
    intro t ht
    exact (F.nullFrame.geod.continuousAt S
      (hfull ⟨hτ.le.trans ht.1, ht.2.trans htb.le⟩)).continuousWithinAt
  have hcont₂ : ContinuousOn γ (Icc F.t₁ b) := by
    intro t ht
    exact (F.nullFrame.geod.continuousAt S
      (hfull ⟨F.t₁_pos.le.trans ht.1, ht.2⟩)).continuousWithinAt
  obtain ⟨N₁, p, e₁, hN₁, hp0, hp1, hpmono, hsrc₁⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) hτt hcont₁
  obtain ⟨N₂, q, e₂, hN₂, hq0, hq1, hqmono, hsrc₂⟩ :=
    c2_exists_strict_atlas_subdivision (E := E) (γ := γ) htb hcont₂
  let N := N₁ + 1 + N₂
  have hN : 0 < N := by dsimp only [N]; omega
  let T := c2ThreeBlockTime p q
  let e := c2ThreeBlockChart hN₁ hN₂ (chartAt E (σ u₀)) e₁ e₂
  let R := c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
    (radialFam S γ V₁) (radialFam S γ V₂) N₁
  let Q := famSecond S (surfFam S σ ell u₀ w V₁ V₂ τ F.t₁)
  let avg := 2 * surfaceIndex S σ ell u₀ w V₁ V₂ F.t₁ b / b
  let ν : ℝ → ℝ := fun t => 1 / 4 * ∫ x in (0 : ℝ)..t, (Q x - avg)
  have hFamilies := c2_finite_canonical_families S hN₁ hN₂ σ ell u₀ w hσ F.nullFrame
    V₁ V₂ τ F.t₁ b hV₁ hV₂ (fun t ht => (hscreen t ht).1) (fun t ht => (hscreen t ht).2)
    hτ hτt htb hbD hV0 hV12 hV2b hsrc₀ hSI p q hpmono hqmono hp0 hp1 hq0 hq1
    e₁ e₂ hsrc₁ hsrc₂
  obtain ⟨havg, hν0, hνb, -, Le, νe, ρ, hProps⟩ := hFamilies
  let C : ℕ → ℝ → ℝ → X := fun i => chartCorr (e i) (R i) (νe i) (Le i)
  let velC : ℕ → ℝ → ℝ → E := fun i s t => c2ChartCorrVelocity (e i) (R i) (νe i) (Le i) (s, t)
  let κ : ℝ := -avg / 4
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hj : p (Fin.last N₁) = q 0 := hp1.trans hq0.symm
  have hend := c2ThreeBlockTime_endpoints p q hp0 hp1 hq0 hq1
  have hT0 : T 0 = 0 := hend.1
  have hTτ : T 1 = τ := hend.2.1
  have hTt : T (N₁ + 1) = F.t₁ := hend.2.2.1
  have hTN : T N = b := hend.2.2.2
  have hstep : ∀ i < N, T i < T (i + 1) :=
    c2ThreeBlockTime_strict_cells p q hpmono hqmono hj (by rw [hp0]; exact hτ)
  have hcell := c2ThreeBlockChart_actual_sources (γ := γ) hN₁ hN₂ p q hj
    (chartAt E (σ u₀)) e₁ e₂ (chart_mem_atlas E (σ u₀))
    (by simpa only [hp0] using hsrc₀) hsrc₁ hsrc₂
  have he : ∀ i < N, e i ∈ atlas E X := fun i hi => (hcell i hi).1
  have hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source :=
    fun i hi => (hcell i hi).2
  have hI : ∀ i < N, Icc (T i) (T (i + 1)) ⊆ I := by
    intro i hi t ht
    have hlo : 0 ≤ T i := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep i hi.le).1
      rw [hT0] at h
      exact h
    have hhi : T (i + 1) ≤ b := by
      have h := (c2_nat_strict_grid_bounds (N := N) hstep (i + 1) (by omega)).2
      rw [hTN] at h
      exact h
    exact hfull ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have hLeq : ∀ i < N, EqOn (Le i) (rep (e i) γ F.n) (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.1
  have hνeq : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1))) :=
    fun i hi => (hProps i hi).2.2.2.1
  have hρpos : ∀ i < N, 0 < ρ i := fun i hi => (hProps i hi).2.2.2.2.1
  have hData (i : ℕ) (hi : i < N) := (hProps i hi).2.2.2.2.2
  have hbase : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).1
  have hcenter : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), C i 0 t = γ t :=
    fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.1
  have hrawcont : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun z : ℝ × ℝ => R i z.1 z.2) (0, t) :=
    c2_actual_three_block_raw_continuous_base S (N₁ := N₁) (N₂ := N₂)
      σ ell u₀ w hσ V₁ V₂ τ hV₁ hV₂ hτ hτD hsrc₀ T hT0 hTτ hI
  obtain ⟨hHJ, hRJ, hRend, -, -, -⟩ := c2_actual_head_radial_junction_data
    S σ ell u₀ w hσ V₁ V₂ τ F.t₁ b hV₁ hV0 hτ hτD hsrc₀ hV12 hV2b
  have hrawjoin : ∀ i : ℕ, 0 < i → i < N → ∀ᶠ s in 𝓝 (0 : ℝ),
      R (i - 1) s (T i) = R i s (T i) :=
    c2ThreeBlockRaw_junctions (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₁ T hTτ hTt
      (hHJ.mono (fun _ hs => hs.2)) hRJ
  have hΔ := c2_finite_corrected_mismatch_isLittleO (N := N) (γ := γ) (n := F.n)
    (ν := ν) (Le := Le) (νe := νe) (T := T) (e := e) (R := R)
    hstep he hsrc hLeq hνeq hbase hrawcont hrawjoin
  have hfuture := c2_finite_canonical_centers_future S hσ hfut
    (N := N) (T := T) (e := e) (R := R) (Le := Le) (νe := νe)
    hstep he hI hsrc (fun i hi => hbase i hi (T i) ⟨le_rfl, (hstep i hi).le⟩)
  obtain ⟨δG, hδG, hchron⟩ := c2Chron_of_finite_canonical_repairs S hN
    (C := C) (e := e) (T := T) (v := velC) (ρ := ρ) (γ := γ) (κ := κ)
    hκ hstep he hρpos
    (fun i hi => (hData i hi).1)
    (fun i hi => (hData i hi).2.1)
    (fun i hi => (hData i hi).2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.1)
    (fun i hi t ht => ((hData i hi).2.2.2.1 t ht).2.2.2.2)
    hcenter
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.1)
    (fun i hi s hs t ht => ((hData i hi).2.2.2.2.1 s hs t ht).2.2.2)
    hfuture hΔ
  have hNpred : N - 1 = N₁ + N₂ := by dsimp only [N]; omega
  have hlastRaw : ∀ s : ℝ, R (N - 1) s b = γ b := by
    intro s
    rw [hNpred]
    have hsel := (c2ThreeBlockRaw_first_last (N₁ := N₁) (N₂ := N₂)
      (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) hN₂).2
    change c2ThreeBlockRaw (fun s t => headVar S σ ell u₀ w V₁ τ s t)
      (radialFam S γ V₁) (radialFam S γ V₂) N₁ (N₁ + N₂) s b = γ b
    rw [hsel]
    exact hRend s
  have hlast : ∀ s : ℝ, c2CanonicalCellNode C T s N = γ b :=
    c2_final_canonical_node_eq (γ := γ) (ν := ν) (Le := Le) (νe := νe)
      (R := R) (T := T) (e := e) hN hstep hTN hνb hsrc hνeq hlastRaw
  have h0N : (0 : ℕ) < N := hN
  have hstart : ∀ s : ℝ, |s| < ρ 0 → C 0 s 0 = σ (u₀ + s • w) :=
    (hData 0 h0N).2.2.2.2.2 rfl
  refine ⟨min δG (ρ 0), lt_min hδG (hρpos 0 h0N), fun s hs0 hs => ?_⟩
  have hc := hchron s hs0 (hs.trans_le (min_le_left _ _))
  have hfirst : c2CanonicalCellNode C T s 0 = σ (u₀ + s • w) := by
    change C 0 s (T 0) = σ (u₀ + s • w)
    rw [hT0]
    exact hstart s (hs.trans_le (min_le_right _ _))
  rw [hfirst, hlast s] at hc
  exact hc

/-- The moving start lies on the SAME actual embedded carrier, so the specified endpoint
is in its chronological future. -/
theorem C2FocalTimeCertificate.mem_ifut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) : normalGeo S σ ell u₀ b ∈ S.C2IFut Z := by
  obtain ⟨δ, hδ, hchron⟩ := F.chron_after_specified_b hσ hfut hbD htb
  apply c2_ifut_of_embedded_varying_chron S (w := ∑ a, F.c a • u a) CZ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  intro hs0
  exact hchron s hs0 (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs)

/-- Actual same-carrier future-horismos exit beyond this actual focal time. -/
theorem C2FocalTimeCertificate.not_mem_efut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) : normalGeo S σ ell u₀ b ∉ S.C2EFut Z := by
  intro hE
  exact hE.2 (F.mem_ifut_after_specified_b hσ hfut hbD htb CZ)

/-- The specified post-focal point also lies off the TOPOLOGICAL causal-future frontier.
Openness of the actual chronological future and its actual causal inclusion supply this. -/
theorem C2FocalTimeCertificate.not_mem_frontier_jfut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) :
    normalGeo S σ ell u₀ b ∉ frontier (S.C2JFut Z) := by
  have hI := F.mem_ifut_after_specified_b hσ hfut hbD htb CZ
  have hJ := S.c2IFut_subset_c2JFut Z hI
  apply (mem_interior_iff_notMem_frontier hJ).mp
  apply interior_mono (S.c2IFut_subset_c2JFut Z)
  rwa [(S.isOpen_c2IFut Z).interior_eq]

end LorentzSpacetimeC2
end SingularityLab.Geometry
