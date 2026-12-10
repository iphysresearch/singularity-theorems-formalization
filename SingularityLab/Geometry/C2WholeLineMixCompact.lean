import SingularityLab.Geometry.C2WholeLineMix
import SingularityLab.Geometry.C2TimelikeSixCriterion
import SingularityLab.Geometry.C2FaithfulCompactHypersurface
import SingularityLab.Geometry.SG30Scale
import SingularityLab.Geometry.C2HP1970PrimaryCurves

/-! Only the compact embedded spacelike hypersurface branch. All-maximal conjugacy is derived under the completeness contradiction; actual maximal domains and finite unattained endpoints are retained. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.G3WholeLine
open Set Matrix MatrixODE SG31Spec LorentzSpacetimeC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E = 4)]

/-- Actual full 3-normal frame; the principal block is computed from its actual curvature. -/
theorem negSixTimelike_pair (S : LorentzSpacetimeC2 E X) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    {γ : ℝ → X} (hN : NegSixTimelike S χ ω γ) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b := by
  obtain ⟨e, a, b, hF, hab, hc⟩ := hN
  have hc' : ∃ c : TidalSix → ℝ,
      c ⬝ᵥ (tidalSixMatrix (fun t => principalTwo (S.tidalA γ e t)) χ a b ω *ᵥ c) < 0 := by
    have hK : timelikeScreenTwoTidal S γ e =
        (fun t => principalTwo (S.tidalA γ e t)) := rfl
    rw [hK] at hc
    exact hc
  obtain ⟨t, ht, hpair⟩ := LorentzSpacetimeC2.c2_timelike_pair_of_tidalSixMatrix_principal_neg
    (Fact.out : Module.finrank ℝ E = 4) hF hab (subset_univ _) hχ hχ0 hχ1 ω hc'
  exact ⟨a, t, ht.1, hpair⟩

theorem negSixNull_pair (S : LorentzSpacetimeC2 E X) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    {γ : ℝ → X} (hN : NegSixNull S χ ω γ) :
    ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong γ univ a b := by
  obtain ⟨l, e, a, b, hF, hab, hc⟩ := hN
  obtain ⟨t, ht, hpair⟩ := LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
    (Fact.out : Module.finrank ℝ E = 4) hF hab (subset_univ _) hχ hχ0 hχ1 ω hc
  exact ⟨a, t, ht.1, hpair⟩

/-- The ALL-maximal conjugacy conclusion is DERIVED; it is not part of N. -/
theorem allCausalGeodesicsConjugate_of_complete_mix (S : LorentzSpacetimeC2 E X)
    {χ : ℝ → ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0) (hmix : WholeLineMix S χ ω)
    (hcomplete : S.C2IsCausallyComplete) (hgen : S.C2HPCausalGenericAntisym) :
    S.C2AllCausalGeodesicsConjugate := by
  intro G D hG hC
  have hD : D = univ := hcomplete G D hG hC
  subst D
  have hgeo : S.IsSpacetimeGeodesic G univ := hG.1
  have hC' : ∀ t, S.C2ConeAt (G t) (vel G t) := fun t => hC t (mem_univ t)
  have hconst : ∀ t, S.gA G (vel G) (vel G) t = S.gA G (vel G) (vel G) 0 :=
    fun t => hgeo.gA_vel_const S (mem_univ t) (mem_univ 0)
  rcases lt_or_eq_of_le (hC' 0).2.1 with htimelike | hnull
  · set q := S.gA G (vel G) (vel G) 0
    change q < 0 at htimelike
    set μ := Real.sqrt (-q)
    have hμ : 0 < μ := Real.sqrt_pos.2 (neg_pos.mpr htimelike)
    have hμ2 : μ^2 = -q := Real.sq_sqrt (neg_nonneg.mpr htimelike.le)
    set Γ : ℝ → X := fun s => G (μ⁻¹*s)
    have hΓ : S.IsSpacetimeGeodesic Γ univ := by
      have h := hgeo.comp_affine' (l := μ⁻¹) (inv_ne_zero hμ.ne') 0
      simpa [Γ] using h
    have hvel : ∀ s, vel (E := E) Γ s = μ⁻¹ • vel G (μ⁻¹*s) := by
      intro s
      simpa [Γ] using LorentzSpacetimeC2.vel_comp_affine_local (E := E) (X := X) G μ⁻¹ 0 s
    have hunit : ∀ s, S.gA Γ (vel Γ) (vel Γ) s = -1 := by
      intro s
      have hc := hconst (μ⁻¹*s)
      simp only [LorentzSpacetimeC2.gA] at hc ⊢
      rw [hvel, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      change μ⁻¹*(μ⁻¹*(S.met (G (μ⁻¹*s))).g
        (chartAt E (G (μ⁻¹*s)) (G (μ⁻¹*s))) (vel G (μ⁻¹*s)) (vel G (μ⁻¹*s))) = -1
      rw [hc]
      change μ⁻¹*(μ⁻¹*q) = -1
      field_simp [hμ.ne']
      nlinarith [hμ2]
    have hCΓ : ∀ s, S.C2ConeAt (Γ s) (vel Γ s) := by
      intro s
      change S.C2ConeAt (G (μ⁻¹*s)) (vel Γ s)
      rw [hvel]
      exact (hC' (μ⁻¹*s)).smul (inv_pos.2 hμ)
    have hTΓ : ∀ s, S.C2TimelikeAt (Γ s) (vel Γ s) := by
      intro s
      refine ⟨?_, (hCΓ s).2.2⟩
      change S.gA Γ (vel Γ) (vel Γ) s < 0
      rw [hunit s]
      norm_num
    have hpairΓ : ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong Γ univ a b := by
      rcases hmix.1 Γ hΓ hTΓ hunit with hav | hneg
      · exact S.c2_unitTimelike_pair_of_plateau_hpGeneric hΓ hTΓ hunit hav hgen
      · exact negSixTimelike_pair S hχ hχ0 hχ1 hneg
    obtain ⟨a, b, hab, hp⟩ := hpairΓ
    have hGG : (fun t => Γ (μ*t)) = G := funext fun t => by
      dsimp only [Γ]
      rw [inv_mul_cancel_left₀ hμ.ne']
    have hback := (S.conjugateScaleProps Γ univ μ hμ hΓ).2.2.2 a b hp
    rw [hGG, preimage_univ] at hback
    exact ⟨a/μ, mem_univ _, b/μ, mem_univ _, div_lt_div_of_pos_right hab hμ, hback⟩
  · have hnull' : ∀ t, S.gA G (vel G) (vel G) t = 0 := fun t => (hconst t).trans hnull
    have hpair : ∃ a b : ℝ, a < b ∧ S.IsConjugateAlong G univ a b := by
      rcases hmix.2 G hgeo hC' hnull' with hav | hneg
      · exact S.c2_null_pair_of_plateau_hpGeneric hgeo hC' hnull' hav hgen
      · exact negSixNull_pair S hχ hχ0 hχ1 hneg
    obtain ⟨a, b, hab, hp⟩ := hpair
    exact ⟨a, mem_univ _, b, mem_univ _, hab, hp⟩

/-- Only the compact-hypersurface branch: NO extra normal/cone budget. -/
theorem compact_notCausallyComplete_mix (S : LorentzSpacetimeC2 E X)
    (surfaceData : C2EmbeddedCompactSpacelikeHypersurface S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : WholeLineMix S χ ω) (hchr : S.C2IsChronological)
    (hgen : S.C2HPCausalGenericAntisym) : ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  exact surfaceData.contradiction_of_HP (Fact.out : Module.finrank ℝ E = 4) hchr
    (allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen)

/-- Genuine maximal G/D with an UNATTAINED finite upper OR lower endpoint. -/
theorem compact_finiteAffineEndpoint_mix (S : LorentzSpacetimeC2 E X)
    (surfaceData : C2EmbeddedCompactSpacelikeHypersurface S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : WholeLineMix S χ ω) (hchr : S.C2IsChronological)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  LorentzSpacetimeC2.c2_exists_incomplete_end
    (compact_notCausallyComplete_mix S surfaceData hχ hχ0 hχ1 hmix hchr hgen)

/-- Original primary smooth-curve chronology, through its proved C² endpoint dictionary. -/
theorem compact_finiteAffineEndpoint_mix_primaryCurves (S : LorentzSpacetimeC2 E X)
    (surfaceData : C2EmbeddedCompactSpacelikeHypersurface S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hmix : WholeLineMix S χ ω) (hchr : S.C2HPIsChronological)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  compact_finiteAffineEndpoint_mix S surfaceData hχ hχ0 hχ1 hmix
    (c2_hpIsChronological_iff.mp hchr) hgen

/-- The frozen smooth average baseline is consumed on the SAME spacetime's C² geometry. -/
theorem newFixed_compact_finiteAffineEndpoint_primaryCurves (S : LorentzSpacetime E X)
    (surfaceData : C2EmbeddedCompactSpacelikeHypersurface S.toC2)
    (hnew : P07PlusSpec.NewFixed S) {χ : ℝ → ℝ} {ω : ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 0)
    (hchr : S.toC2.C2HPIsChronological) (hgen : S.toC2.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.toC2.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  compact_finiteAffineEndpoint_mix_primaryCurves S.toC2 surfaceData hχ hχ0 hχ1
    (newFixed_toC2_wholeLineMix S hnew χ ω) hchr hgen

end SingularityLab.Geometry.G3WholeLine
