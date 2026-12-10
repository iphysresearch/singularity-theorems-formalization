import SingularityLab.Geometry.SG32Bridge
import SingularityLab.MatrixODE.PlateauBudget
import SingularityLab.Geometry.C2FutureNullPlateauBudget
import SingularityLab.Geometry.C2OrientedTrappedFocal

/-! Actual normal Jacobi IVP and actual surface focal combination from finite curvature budget on the original maximal affine domain. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Matrix MatrixODE Finset ContinuousLinearMap SG31Spec SG32Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)

/-- Compatibility wrapper for actual surface Jacobi data; final existence is below. -/
theorem normal_surfaceJacobi_focal_of_plateauBudget (hdim : Module.finrank ℝ E = 4)
    {σ : (Fin 2 → ℝ) → X} {ℓ : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ}
    {u : Fin 2 → Fin 2 → ℝ} (h : IsNullNormalSurfaceAt S σ ℓ u₀)
    (hu : IsOrthonormalTangent S σ u₀ u) {J : Fin 2 → ℝ → E}
    (hJ : IsSurfaceJacobi S σ ℓ u₀ u J)
    (hfuture : Ici (0:ℝ) ⊆ normalDom S σ ℓ u₀)
    (hbud : PlateauFocusingBudget 2 (S.ricA (normalGeo S σ ℓ u₀)) 0
      (nullExpansion S σ ℓ u₀ u)) :
    ∃ R : ℝ, 0 < R ∧ ∃ b ∈ Ioc (0:ℝ) (2*R), b ∈ normalDom S σ ℓ u₀ ∧
      ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
        (∑ j, c j • J j b) = β • vel (normalGeo S σ ℓ u₀) b := by
  let γ := normalGeo S σ ℓ u₀
  let I := normalDom S σ ℓ u₀
  have hdim' : Module.finrank ℝ E = 2+1+1 := by omega
  obtain ⟨h0, _, _, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  obtain ⟨n, e, hF, he0, _⟩ := exists_adaptedFrame S hdim' h hu
  obtain ⟨hA0, hP0, hsym, hθ0, hperp, _⟩ := b0EqChi S 2 hdim' σ ℓ u₀ u h hu n e hF he0 J hJ
  let A := S.jacobiMatA γ e J
  let P := S.jacobiMatA' γ e J
  let K := S.tidalA γ e
  have hγ : S.IsSpacetimeGeodesic γ I := hF.geod
  have hA : ∀ t ∈ I, HasMDerivAt A (P t) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA hγ hF.parallel (fun j t ht => (hJ.1 j t ht).1.1) ht
  have hP : ∀ t ∈ I, HasMDerivAt P (-(K t * A t)) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA'_null hF hdim' hJ.1 (fun j t ht => (hperp j t ht).1) ht
  have hW0 : wronskian (A 0) (P 0) = 0 :=
    LorentzSpacetimeC2.wronskian_zero_surface S hγ h0 hA hP hA0 hsym hP0 h0
  have hdet0 : (A 0).det ≠ 0 := by
    change (S.jacobiMatA (normalGeo S σ ℓ u₀) e J 0).det ≠ 0
    rw [hA0, Matrix.det_one]
    exact one_ne_zero
  have hKI : ContinuousOn K I := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    S.continuousOn_tidalA hγ (fun k t ht => (hF.parallel k t ht).1) i j
  obtain ⟨R, hR, hcost⟩ := hbud
  have hsub : Icc (0:ℝ) (0+2*R) ⊆ I := fun t ht => hfuture ht.1
  have htrace : indexCost 2 (fun t => (K t).trace) 0 R = indexCost 2 (S.ricA γ) 0 R :=
    indexCost_congr hR.le (fun t ht => S.tidalA_trace_null hF hdim' (hsub ht))
  have hcost' : indexCost 2 (fun t => (K t).trace) 0 R < -theta (A 0) (P 0) := by
    rw [htrace, hθ0]
    exact hcost
  obtain ⟨b, hb, hbR, hdetb⟩ := exists_det_zero_of_indexCost hγ.1 hγ.2.1 hR hsub hA hP
    (fun t _ => S.tidalA_symm γ e t)
    (fun t ht => hKI.continuousAt (hγ.1.mem_nhds (hsub ht))) hdet0 hW0 hcost'
  have hbI : b ∈ I := hfuture hb.le
  have hbR' : b ≤ 2*R := by simpa only [zero_add] using hbR
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetb
  have hscr : ∀ i, S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) b = 0 := fun i =>
    S.screen_components_zero (fun i => by
      have hh := congrFun hAc i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hh
      rw [← hh]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _) i
  have hcombperp : S.gA γ (vel γ) (fun τ => ∑ j, c j • J j τ) b = 0 := by
    have hp : ∀ j, S.gA γ (vel γ) (J j) b = 0 := fun j => (hperp j b hbI).1
    simp only [LorentzSpacetimeC2.gA] at hp ⊢
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hp j, smul_zero]
  have hon := hF.orthonormal b hbI
  have hnull := hF.null b hbI
  have hll := hF.null_l b hbI
  have hkl := hF.cross b hbI
  have hke := hF.perp_k b hbI
  have hle := hF.perp_l b hbI
  simp only [LorentzSpacetimeC2.gA] at hcombperp hscr hon hnull hll hkl hke hle
  refine ⟨R, hR, b, ⟨hb, hbR'⟩, hbI, c, hc,
    -((S.met (γ b)).g (chartAt E (γ b) (γ b)) (n b) (∑ j, c j • J j b)), ?_⟩
  set β := -((S.met (γ b)).g (chartAt E (γ b) (γ b)) (n b) (∑ j, c j • J j b)) with hβ
  change (∑ j, c j • J j b) = β • vel γ b
  rw [FormAlg.null_expand (v := ∑ j, c j • J j b)
    ((S.met (γ b)).isSymmForm_g (S.met_mem_U (γ b))) hnull hll hkl
    hke hle hon hdim' hcombperp]
  simp only [hscr, zero_smul, Finset.sum_const_zero, add_zero, hβ]
  rfl

/-- J is CONSTRUCTED by actual C² IVP, never supplied by a curvature-budget field. -/
theorem normal_focal_of_plateauBudget (hdim : Module.finrank ℝ E = 4)
    {σ : (Fin 2 → ℝ) → X} {ℓ : (Fin 2 → ℝ) → E} {u₀ : Fin 2 → ℝ}
    {u : Fin 2 → Fin 2 → ℝ} (h : IsNullNormalSurfaceAt S σ ℓ u₀)
    (hu : IsOrthonormalTangent S σ u₀ u)
    (hfuture : Ici (0:ℝ) ⊆ normalDom S σ ℓ u₀)
    (hbud : PlateauFocusingBudget 2 (S.ricA (normalGeo S σ ℓ u₀)) 0
      (nullExpansion S σ ℓ u₀ u)) :
    ∃ J : Fin 2 → ℝ → E, IsSurfaceJacobi S σ ℓ u₀ u J ∧
      ∃ R : ℝ, 0 < R ∧ ∃ b ∈ Ioc (0:ℝ) (2*R), b ∈ normalDom S σ ℓ u₀ ∧
        ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
          (∑ j, c j • J j b) = β • vel (normalGeo S σ ℓ u₀) b := by
  obtain ⟨h0, _, _, hmax⟩ := normalGeo_spec S (σ := σ) (ℓ := ℓ) (u₀ := u₀)
  choose J hJ using fun j : Fin 2 => S.exists_jacobiAlong hmax.1 h0
    (surfTan σ u₀ (u j)) (nullWeingarten S σ ℓ u₀ (u j))
  have hSJ : IsSurfaceJacobi S σ ℓ u₀ u J :=
    ⟨fun j => (hJ j).1, fun j => (hJ j).2.1, fun j => (hJ j).2.2⟩
  exact ⟨J, hSJ, normal_surfaceJacobi_focal_of_plateauBudget S hdim h hu hSJ hfuture hbud⟩

section SelectedFutureNormal
variable [Fact (Module.finrank ℝ E = 4)]

/-- The finite budget is applied to the SAME selected actual maximal normal;
completeness is used only to supply its whole forward domain. J is an output. -/
theorem selected_future_normal_focal_of_plateauBudget
    (P : LorentzSpacetimeC2.C2SelectedFutureTrappedPoint S)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget) :
    ∃ J : Fin 2 → ℝ → E, IsSurfaceJacobi S P.σ P.ellPlus P.u₀ P.frame J ∧
      ∃ R : ℝ, 0 < R ∧ ∃ b ∈ Ioc (0:ℝ) (2*R),
        b ∈ normalDom S P.σ P.ellPlus P.u₀ ∧
        ∃ c : Fin 2 → ℝ, c ≠ 0 ∧ ∃ β : ℝ,
          (∑ j, c j • J j b) = β • vel (normalGeo S P.σ P.ellPlus P.u₀) b := by
  have hm := P.toC2SelectedFutureNullPair.plus_maximal_future_null
  have hD : normalDom S P.σ P.ellPlus P.u₀ = univ :=
    hcomplete _ _ hm.1 (fun t ht => (hm.2 t ht).1)
  have hG : S.IsSpacetimeGeodesic (normalGeo S P.σ P.ellPlus P.u₀) univ := by
    simpa only [hD] using hm.1.1
  have hmem : ∀ t : ℝ, t ∈ normalDom S P.σ P.ellPlus P.u₀ := by
    intro t
    rw [hD]
    exact mem_univ t
  have hB := hbudget _ hG (fun t => (hm.2 t (hmem t)).1)
    (fun t => (hm.2 t (hmem t)).2) 0 _ P.plus_contracting
  exact normal_focal_of_plateauBudget S (Fact.out : Module.finrank ℝ E = 4)
    P.plus_normal P.orthonormal (fun t _ => hmem t) hB
end SelectedFutureNormal

end SingularityLab.Geometry
