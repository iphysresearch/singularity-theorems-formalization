import SingularityLab.Geometry.C2TimelikeLengthAlgebra
import SingularityLab.Geometry.C2RadialGSeg
import SingularityLab.Geometry.SG29Surgery

/-!
A genuine corner of two actual causal affine
geodesic segments creates an ORIGINAL PW timelike connector longer than their
combined actual length. This uses actual nonunit SG29 surgery and true mixed
length push-up; no alignment or global maximality hypothesis is introduced.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology MeasureTheory intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Timelike connections of every smaller length, or a causal connection of
zero length. This intermediate alternative is derived below for actual geodesics. -/
def C2TLs (S : LorentzSpacetimeC2 E X) (x y : X) (ℓ : ℝ) : Prop :=
  (∀ r < ℓ, S.C2TL x y r) ∨ (ℓ = 0 ∧ S.C2Caus x y)

theorem IsSpacetimeGeodesic.c2_tls {γ : ℝ → X} {J : Set ℝ}
    (hγ : S.IsSpacetimeGeodesic γ J) {s t : ℝ} (hst : s ≤ t)
    (hsub : Icc s t ⊆ J) (hC : S.C2ConeAt (γ s) (vel γ s)) :
    C2TLs S (γ s) (γ t) (S.properTimeC2 γ s t) := by
  rcases hst.lt_or_eq with hlt | rfl
  · have hsJ := hsub ⟨le_rfl, hst⟩
    have hcc := hγ.ccPiece_of_initial hsJ hC.1 hC.2.1 hC.2.2 hlt hsub
    by_cases hT : S.gA γ (vel γ) (vel γ) s < 0
    · left
      have htl : S.TLPiece γ s t := by
        refine ⟨hlt, fun u hu => ?_⟩
        have hh := hcc.2 u hu
        refine ⟨hh.1, hh.2.1, ?_, hh.2.2.2.2⟩
        rw [hγ.gA_vel_const S (hsub hu) hsJ]
        exact hT
      exact fun r hr => ⟨γ, s, t, PWC2.piece _ htl (fun _ _ => rfl), rfl, rfl, hr⟩
    · right
      have hzero : S.gA γ (vel γ) (vel γ) s = 0 :=
        le_antisymm hC.2.1 (not_lt.1 hT)
      refine ⟨?_, Or.inr ⟨γ, s, t, PWC2.piece _ hcc (fun _ _ => rfl),
        rfl, rfl, fun _ _ => mem_univ _⟩⟩
      unfold properTimeC2
      rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0 : ℝ)) (fun u hu => ?_)]
      · simp
      · rw [hγ.gA_vel_const S (hsub (by rwa [uIcc_of_le hst] at hu)) hsJ, hzero]
        simp
  · right
    exact ⟨by simp [properTimeC2], C2Caus.refl _⟩

theorem C2TLs.trans_TL {x y z : X} {ℓ₁ ℓ₂ : ℝ} (h₁ : C2TLs S x y ℓ₁)
    (h₂ : ∀ r < ℓ₂, S.C2TL y z r) : ∀ r < ℓ₁ + ℓ₂, S.C2TL x z r := by
  intro r hr
  rcases h₁ with h₁ | ⟨rfl, hc⟩
  · let δ := (ℓ₁ + ℓ₂ - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    exact ((h₁ (ℓ₁ - δ) (by linarith)).trans
      (h₂ (ℓ₂ - δ) (by linarith))).mono (by dsimp only [δ]; linarith)
  · exact hc.trans_C2TL (h₂ r (by linarith))

theorem c2TL_trans_TLs {x y z : X} {ℓ₁ ℓ₂ : ℝ}
    (h₁ : ∀ r < ℓ₁, S.C2TL x y r) (h₂ : C2TLs S y z ℓ₂) :
    ∀ r < ℓ₁ + ℓ₂, S.C2TL x z r := by
  intro r hr
  rcases h₂ with h₂ | ⟨rfl, hc⟩
  · let δ := (ℓ₁ + ℓ₂ - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    exact ((h₁ (ℓ₁ - δ) (by linarith)).trans
      (h₂ (ℓ₂ - δ) (by linarith))).mono (by dsimp only [δ]; linarith)
  · exact (h₁ r (by linarith)).trans_caus hc

/-- Actual nonunit corner surgery gives a STRICTLY LONGER original PW timelike
connector between the outer endpoints of two genuine causal affine segments. -/
theorem c2_corner_TL {u w v : X} {ℓ₁ ℓ₂ : ℝ}
    (σ₁ : C2GSeg S u w ℓ₁) (σ₂ : C2GSeg S w v ℓ₂)
    (hnot : ∀ k : ℝ, 0 < k → vel (E := E) σ₂.γ 0 ≠ k • vel σ₁.γ 1) :
    S.C2TL u v (ℓ₁ + ℓ₂) := by
  let γ₂ : ℝ → X := fun s => σ₂.γ (1 * s + -1)
  have hgeo₂ : S.IsSpacetimeGeodesic γ₂ ((fun s : ℝ => 1 * s + -1) ⁻¹' σ₂.J) :=
    σ₂.geo.comp_affine' (l := 1) one_ne_zero (-1)
  have hsub₂ : ∀ {a b : ℝ}, 1 ≤ a → b ≤ 2 →
      Icc a b ⊆ (fun s : ℝ => 1 * s + -1) ⁻¹' σ₂.J := by
    intro a b ha hb s hs
    exact σ₂.sub ⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩
  have hvel₂ : ∀ s, vel (E := E) γ₂ s = vel σ₂.γ (1 * s + -1) := by
    intro s
    simpa only [γ₂, one_smul] using vel_comp_affine_local σ₂.γ 1 (-1) s
  have hcone₂ : ∀ s ∈ Icc (1 : ℝ) 2, S.C2ConeAt (γ₂ s) (vel γ₂ s) := by
    intro s hs
    rw [hvel₂]
    exact σ₂.cone _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hp₁ := σ₁.ccPiece
  have hp₂ := c2_ccPiece_geodesic hgeo₂ one_lt_two (hsub₂ le_rfl le_rfl) hcone₂
  have hjoin : σ₁.γ 1 = γ₂ 1 := by
    simpa only [γ₂, mul_one, add_neg_cancel] using σ₁.stop.trans σ₂.start.symm
  have hnot' : ∀ k : ℝ, 0 < k → vel (E := E) γ₂ 1 ≠ k • vel σ₁.γ 1 := by
    intro k hk
    simpa only [hvel₂, mul_one, add_neg_cancel] using hnot k hk
  obtain ⟨a', b', r, haα, ha'm, hmb', hbβ, hr, hr0, hr1, hrC, hgain, hrest⟩ :=
    cornerSurgeryProps S univ isOpen_univ σ₁.γ γ₂ 0 1 2 zero_lt_one one_lt_two
      hp₁ hp₂ hjoin (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hnot'
      (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmid : ∀ r' < S.properTimeC2 r 0 1, S.C2TL (σ₁.γ a') (γ₂ b') r' :=
    fun r' hlen => ⟨r, 0, 1, PWC2.piece _ hr (fun _ _ => rfl), hr0, hr1, hlen⟩
  have h₁ := σ₁.geo.c2_tls (by linarith : (0 : ℝ) ≤ a')
    (fun s hs => σ₁.sub ⟨hs.1, hs.2.trans ha'm.le⟩)
    (σ₁.cone 0 ⟨le_rfl, zero_le_one⟩)
  have h₃ := hgeo₂.c2_tls (by linarith : b' ≤ (2 : ℝ))
    (hsub₂ hmb'.le le_rfl) (hcone₂ b' ⟨hmb'.le, by linarith⟩)
  have hall := c2TL_trans_TLs (C2TLs.trans_TL h₁ hmid) h₃
  have hc₁ : S.IsPWFutureCausalC2 σ₁.γ 0 1 := PWC2.piece _ hp₁ (fun _ _ => rfl)
  have hc₂ : S.IsPWFutureCausalC2 γ₂ 1 2 := PWC2.piece _ hp₂ (fun _ _ => rfl)
  have e1 := properTimeC2_split hc₁ ⟨by linarith, ha'm.le⟩
  have e2 := properTimeC2_split hc₂ ⟨hmb'.le, by linarith⟩
  have e3 : S.properTimeC2 γ₂ 1 2 = ℓ₂ := by
    have heq := S.properTimeC2_comp_affine σ₂.γ one_pos (-1) 0 1
    norm_num at heq
    simpa only [γ₂, one_mul] using heq.trans σ₂.len
  rw [σ₁.len] at e1
  rw [e3] at e2
  have hresult := hall (ℓ₁ + ℓ₂) (by linarith)
  have hend : γ₂ 2 = v := by
    change σ₂.γ (1 * 2 + -1) = v
    norm_num
    exact σ₂.stop
  rw [σ₁.start, hend] at hresult
  exact hresult

/-- Separate labels for the SAME physical junction can be identified explicitly. -/
theorem c2_corner_TL' {u w w' v : X} {ℓ₁ ℓ₂ : ℝ}
    (σ₁ : C2GSeg S u w ℓ₁) (σ₂ : C2GSeg S w' v ℓ₂) (hw : w = w')
    (hnot : ∀ k : ℝ, 0 < k → vel (E := E) σ₂.γ 0 ≠ k • vel σ₁.γ 1) :
    S.C2TL u v (ℓ₁ + ℓ₂) := by
  subst w'
  exact c2_corner_TL σ₁ σ₂ hnot

end LorentzSpacetimeC2
end SingularityLab.Geometry
