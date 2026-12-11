import SingularityLab.Geometry.SpacetimeHomothetyAlong

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetime
open Set Filter Topology ContinuousLinearMap Matrix MatrixODE G3WholeLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]
variable (S : LorentzSpacetime E X) {scale : ℝ} (hscale : 0<scale)

theorem vel_comp_mul (γ : ℝ → X) (a t : ℝ) :
    vel (E := E) (fun s => γ (a*s)) t = a • vel (E := E) γ (a*t) := by
  simpa only [add_zero] using LorentzSpacetimeC2.vel_comp_affine_local γ a 0 t

theorem tidalA_first_two (γ : ℝ → X) (f : Fin 3 → ℝ → E) :
    S.toC2.tidalA γ (fun i : Fin 2 => f i.castSucc) =
      timelikeScreenTwoTidal S.toC2 γ f := by
  funext t
  ext i j
  rfl

/-- Only the two actual fields are transferred from the old unit curve.
The full THREE-normal frame on the new unit curve is reconstructed downstream
by complete_unit_timelike_preserving_two, with its actual parallel-IVP proof. -/
theorem homothety_square_twoScreen_of_timelikeFrame
    {γ : ℝ → X} {f : Fin 3 → ℝ → E}
    (hF : S.toC2.IsTimelikeFrameAlong (fun t => γ (scale*t)) f univ) :
    ∃ e : Fin 2 → ℝ → E,
      (∀ i,(S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.IsParallelAlong γ (e i) univ) ∧
      (∀ i,(S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.gA γ (vel γ) (e i) 0=0) ∧
      (∀ i j,(S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.gA γ (e i) (e j) 0=if i=j then 1 else 0) ∧
      (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.tidalA
        (fun s => γ (scale*s+0)) (fun i s => e i (scale*s+0)) =
        timelikeScreenTwoTidal S.toC2 (fun t => γ (scale*t)) f := by
  let e : Fin 2 → ℝ → E := fun i s => scale⁻¹ • f i.castSucc (scale⁻¹*s)
  have hback : (fun s => (fun t => γ (scale*t)) (scale⁻¹*s+0))=γ := by
    funext s
    congr 1
    field_simp [hscale.ne'] <;> ring
  have hpar : ∀ i,S.toC2.IsParallelAlong γ (e i) univ := by
    intro i
    have hh := (hF.parallel i.castSucc).comp_affine' hF.geod scale⁻¹ 0
    rw [hback] at hh
    have hs := LorentzSpacetimeC2.IsParallelAlong.smul S.toC2 scale⁻¹ hh
    simpa only [preimage_univ,add_zero,e,Pi.smul_def] using hs
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i
    exact (homothety_c2ParallelAlong_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
      γ (e i) univ).mpr (hpar i)
  · intro i
    have hh := hF.perp 0 (mem_univ 0) i.castSucc
    have hp : S.toC2.gA γ (vel γ) (fun s => f i.castSucc s) 0=0 := by
      simp only [LorentzSpacetimeC2.gA,vel_comp_mul,
        mul_zero,zero_add,map_smul,_root_.smul_apply,smul_eq_mul] at hh ⊢
      exact (mul_eq_zero.mp hh).resolve_left hscale.ne'
    rw [homothety_c2gA]
    simp only [LorentzSpacetimeC2.gA,e,mul_zero,map_smul,_root_.smul_apply,smul_eq_mul]
    have hp' := hp
    simp only [LorentzSpacetimeC2.gA] at hp'
    rw [hp']
    ring
  · intro i j
    have hh := hF.orthonormal 0 (mem_univ 0) i.castSucc j.castSucc
    rw [homothety_c2gA]
    simp only [LorentzSpacetimeC2.gA,e,mul_zero,map_smul,_root_.smul_apply,smul_eq_mul]
    simp only [LorentzSpacetimeC2.gA,mul_zero] at hh
    rw [hh]
    simp only [Fin.castSucc_inj]
    split_ifs <;> field_simp [hscale.ne'] <;> ring
  · have he : (fun i s => e i (scale*s+0))=
        (fun i s => scale⁻¹ • f i.castSucc s) := by
      funext i s
      dsimp [e]
      congr 2
      field_simp [hscale.ne'] <;> ring
    rw [he]
    have hh := funext (homothety_square_tidalA S hscale
      (fun t => γ (scale*t)) (fun i : Fin 2 => f i.castSucc))
    simpa only [add_zero] using
      hh.trans (tidalA_first_two S (fun t => γ (scale*t)) f)

theorem homothety_square_NegSixTimelike {γ : ℝ → X} {χ : ℝ → ℝ} {ω : ℝ}
    (hG : (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.IsSpacetimeGeodesic γ univ)
    (hunit : (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.gA γ (vel γ) (vel γ) 0 = -1)
    (hN : NegSixTimelike S.toC2 χ ω (fun t => γ (scale*t))) :
    NegSixTimelike
      (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2 χ ω γ := by
  obtain ⟨f,a,b,hF,hab,v,hv⟩ := hN
  obtain ⟨e,hpar,hperp,hee,hK⟩ := homothety_square_twoScreen_of_timelikeFrame S hscale hF
  have hhat : v ⬝ᵥ (tidalSixMatrix
      ((S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.tidalA
        (fun s => γ (scale*s+0)) (fun i s => e i (scale*s+0))) χ a b ω *ᵥ v)<0 := by
    rw [hK]
    exact hv
  exact G2FrameCompletion.original_unit_timelike_NegSix_of_normalized_two
    hG hunit hpar hperp hee χ hscale hab ω v hhat

/-- The parameter is fixed before ALL actual test curves. No compactness,
tail interchange, sample-line approximation or stronger matrix-only N occurs. -/
theorem homothety_square_WholeLineMix {χ : ℝ → ℝ} {ω : ℝ}
    (hmix : WholeLineMix S.toC2 χ ω) :
    WholeLineMix
      (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2 χ ω := by
  constructor
  · intro γ hG hT hunit
    let γ₀ : ℝ → X := fun t => γ (scale*t)
    have hGold : S.toC2.IsSpacetimeGeodesic γ univ :=
      (homothety_c2Geodesic_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) γ univ).mp hG
    have hG₀ : S.toC2.IsSpacetimeGeodesic γ₀ univ := by
      simpa only [γ₀,add_zero,preimage_univ] using hGold.comp_affine' hscale.ne' 0
    have hT₀ : ∀ t,S.toC2.C2TimelikeAt (γ₀ t) (vel γ₀ t) := by
      intro t
      have ht := (homothety_c2TimelikeAt_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
        (γ (scale*t)) (vel γ (scale*t))).mp (hT (scale*t))
      change S.TCone (γ (scale*t)) (vel γ (scale*t)) at ht
      change S.TCone (γ₀ t) (vel γ₀ t)
      simpa only [γ₀,vel_comp_mul,add_zero] using
        (LorentzSpacetime.TCone.smul S hscale ht)
    have hunit₀ : ∀ t,S.toC2.gA γ₀ (vel γ₀) (vel γ₀) t=-1 := by
      intro t
      have hh := hunit (scale*t)
      rw [homothety_c2gA] at hh
      simpa only [γ₀,LorentzSpacetimeC2.gA,vel_comp_mul,
        add_zero,map_smul,_root_.smul_apply,smul_eq_mul,pow_two,mul_assoc] using hh
    rcases hmix.1 γ₀ hG₀ hT₀ hunit₀ with hav | hN
    · left
      have hback : (fun s => γ₀ (scale⁻¹*s+0))=γ := by
        funext s
        dsimp [γ₀]
        congr 1
        field_simp [hscale.ne'] <;> ring
      have hrho : (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.ricA γ =
          (fun s => (scale⁻¹)^2*S.toC2.ricA γ₀ (scale⁻¹*s+0)) := by
        funext s
        rw [homothety_c2ricA]
        have hh := S.toC2.ricA_comp_affine γ₀ scale⁻¹ 0 s
        rw [hback] at hh
        exact hh
      rw [hrho]
      exact hav.comp_affine (inv_ne_zero hscale.ne') 0
    · right
      exact homothety_square_NegSixTimelike S hscale hG (hunit 0) hN
  · intro γ hG hC hnull
    have hGold : S.toC2.IsSpacetimeGeodesic γ univ :=
      (homothety_c2Geodesic_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) γ univ).mp hG
    have hCold : ∀ t,S.toC2.C2ConeAt (γ t) (vel γ t) := fun t =>
      (homothety_c2ConeAt_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) (γ t) (vel γ t)).mp (hC t)
    have hnullold : ∀ t,S.toC2.gA γ (vel γ) (vel γ) t=0 := by
      intro t
      have hh := hnull t
      rw [homothety_c2gA] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sq_pos_of_pos hscale).ne'
    rcases hmix.2 γ hGold hCold hnullold with hav | hN
    · left
      have he : (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.ricA γ =
          S.toC2.ricA γ := funext (homothety_c2ricA S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) γ)
      rw [he]
      exact hav
    · right
      exact homothety_square_NegSixNull S hscale hN

end SingularityLab.Geometry.LorentzSpacetime
