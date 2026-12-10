import SingularityLab.Geometry.C2WholeLineMix
import SingularityLab.Geometry.C2SixAffineInvariant
import Mathlib.LinearAlgebra.CrossProduct

/-! Actual prescribed two-screen completion on the original unit timelike or null curve, and positive affine transfer with the same six coefficients. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.G2FrameCompletion
open Set Matrix MatrixODE ContinuousLinearMap

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def nullProjection (b : E →L[ℝ] E →L[ℝ] ℝ) (T : E) (e : Fin 2 → E) : E :=
  T-b T (e 0) • e 0-b T (e 1) • e 1
noncomputable def nullPartner (b : E →L[ℝ] E →L[ℝ] ℝ) (T k : E) (e : Fin 2 → E) : E :=
  let κ := -b T k
  let u := nullProjection b T e
  κ⁻¹ • u+(b u u/(2*κ^2)) • k

/-- Keep the GIVEN two screens. kappa is positive from actual future pairing;
the null partner is constructed, rather than requested from a frame provider. -/
theorem nullPartner_spec {b : E →L[ℝ] E →L[ℝ] ℝ} (hs : IsSymmForm b)
    {T k : E} {e : Fin 2 → E} (hk : b k k=0) (hfuture : b T k<0)
    (hke : ∀ i,b k (e i)=0)
    (hee : ∀ i j,b (e i) (e j)=if i=j then 1 else 0) :
    0 < -b T k ∧ b (nullPartner b T k e) (nullPartner b T k e)=0 ∧
      b k (nullPartner b T k e)=-1 ∧ ∀ i,b (nullPartner b T k e) (e i)=0 := by
  let κ := -b T k
  let u := nullProjection b T e
  have hκ : 0<κ := neg_pos.mpr hfuture
  have hn : κ ≠ 0 := hκ.ne'
  have hue : ∀ i,b u (e i)=0 := by
    intro i
    fin_cases i <;> simp [u,nullProjection,map_sub,map_smul,
      _root_.sub_apply,_root_.smul_apply,smul_eq_mul,hee]
  have hku : b k u = -κ := by
    simp only [u,nullProjection,map_sub,map_smul,smul_eq_mul,hke,mul_zero,sub_zero]
    rw [hs k T]
    simp [κ]
  have huk : b u k = -κ := by rw [hs u k]; exact hku
  have hkl : b k (nullPartner b T k e)=-1 := by
    change b k (κ⁻¹ • u+(b u u/(2*κ^2)) • k)=-1
    simp only [map_add,map_smul,smul_eq_mul,hku,hk,mul_zero,add_zero]
    field_simp [hn]
  have hll : b (nullPartner b T k e) (nullPartner b T k e)=0 := by
    change b (κ⁻¹ • u+(b u u/(2*κ^2)) • k)
      (κ⁻¹ • u+(b u u/(2*κ^2)) • k)=0
    simp only [map_add,map_smul,_root_.add_apply,
      _root_.smul_apply,smul_eq_mul,hku,huk,hk]
    field_simp [hn]
    ring
  refine ⟨hκ,hll,hkl,?_⟩
  intro i
  change b (κ⁻¹ • u+(b u u/(2*κ^2)) • k) (e i)=0
  simp [hue,hke]

noncomputable def synth (f : Fin 3 → E) (u : Fin 3 → ℝ) : E := ∑ i,u i • f i

theorem synth_pair {b : E →L[ℝ] E →L[ℝ] ℝ} {f : Fin 3 → E}
    (hee : ∀ i j,b (f i) (f j)=if i=j then 1 else 0) (u v : Fin 3 → ℝ) :
    b (synth f u) (synth f v)=u ⬝ᵥ v := by
  simp [synth,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,hee,dotProduct,Finset.mul_sum,mul_comm]

/-- The cross product is in literal Fin3 scalar coordinates of an ACTUAL
orthonormal normal basis. E itself is never given a Euclidean inner product. -/
theorem extend_two_unit_timelike {b : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : IsLorentzian b) {T : E} (hT : b T T=-1)
    (hdim : Module.finrank ℝ E=4) {e : Fin 2 → E}
    (hTe : ∀ i,b T (e i)=0)
    (hee : ∀ i j,b (e i) (e j)=if i=j then 1 else 0) :
    ∃ f : Fin 3 → E, (∀ i,b T (f i)=0) ∧
      (∀ i j,b (f i) (f j)=if i=j then 1 else 0) ∧
      ∀ i : Fin 2,f i.castSucc=e i := by
  obtain ⟨n,hTn,hnn⟩ := FormAlg.exists_orthonormal_perp_timelike hb hT
    (show Module.finrank ℝ E=3+1 from hdim)
  let u : Fin 3 → ℝ := fun i => b (n i) (e 0)
  let v : Fin 3 → ℝ := fun i => b (n i) (e 1)
  have hu : e 0=synth n u :=
    FormAlg.timelike_expand hb.1 hT hTn hnn (show Module.finrank ℝ E=3+1 from hdim) (hTe 0)
  have hv : e 1=synth n v :=
    FormAlg.timelike_expand hb.1 hT hTn hnn (show Module.finrank ℝ E=3+1 from hdim) (hTe 1)
  have huu : u ⬝ᵥ u=1 := by rw [← synth_pair hnn,← hu]; simpa using hee 0 0
  have hvv : v ⬝ᵥ v=1 := by rw [← synth_pair hnn,← hv]; simpa using hee 1 1
  have huv : u ⬝ᵥ v=0 := by rw [← synth_pair hnn,← hu,← hv]; simpa using hee 0 1
  let z := synth n (u ⨯₃ v)
  have hTz : b T z=0 := by simp [z,synth,map_sum,map_smul,smul_eq_mul,hTn]
  have h0z : b (e 0) z=0 := by rw [hu]; exact (synth_pair hnn u (u ⨯₃ v)).trans (dot_self_cross u v)
  have h1z : b (e 1) z=0 := by rw [hv]; exact (synth_pair hnn v (u ⨯₃ v)).trans (dot_cross_self u v)
  have hzz : b z z=1 := by
    rw [show b z z=(u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) from synth_pair hnn _ _,cross_dot_cross]
    simp [huu,hvv,huv]
  refine ⟨![e 0,e 1,z],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hTe 0
    · exact hTe 1
    · exact hTz
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hee,h0z,h1z,hzz,hb.symm z (e 0),hb.symm z (e 1)]
  · intro i
    fin_cases i <;> rfl
end Algebra

section ActualSpacetime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- Original complete null curve; the ACTUAL original two parallel fields are
retained globally by the existing actual parallel-IVP uniqueness theorem. -/
theorem complete_null_preserving_two {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ) {t₀ : ℝ}
    (hnull : S.gA γ (vel γ) (vel γ) t₀=0)
    (hfuture : S.C2ConeAt (γ t₀) (vel γ t₀)) {e : Fin 2 → ℝ → E}
    (hpar : ∀ i,S.IsParallelAlong γ (e i) univ)
    (hke : ∀ i,S.gA γ (vel γ) (e i) t₀=0)
    (hee : ∀ i j,S.gA γ (e i) (e j) t₀=if i=j then 1 else 0) :
    ∃ l : ℝ → E,S.IsNullFrameAlong γ l e univ := by
  let b := (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀))
  let T := S.timeVecC2 (γ t₀)
  let k := vel (E := E) γ t₀
  let e₀ : Fin 2 → E := fun i => e i t₀
  have hb : IsSymmForm b := ((S.met (γ t₀)).lorentz _ (S.met_mem_U (γ t₀))).1
  have hf : b T k<0 := hfuture.2.2
  obtain ⟨hκ,hll,hkl,hle⟩ := nullPartner_spec hb hnull hf hke hee
  obtain ⟨l,f,hF,hl,hinit,hne⟩ := S.transport_nullFrame hG (mem_univ t₀) hnull
    (nullPartner b T k e₀) e₀ hll hkl hke hle hee
  have heq : f=e := by
    funext i t
    exact LorentzSpacetimeC2.IsParallelAlong.eqOn S hG isOpen_univ isPreconnected_univ subset_rfl
      (hF.parallel i) (hpar i) (mem_univ t₀) (hinit i) (mem_univ t)
  rw [heq] at hF
  exact ⟨l,hF⟩

/-- Full THREE-normal frame is constructed only on the ORIGINAL unit curve.
The two already chosen actual parallel fields are the first two fields exactly. -/
theorem complete_unit_timelike_preserving_two (hdim : Module.finrank ℝ E=4)
    {γ : ℝ → X} (hG : S.IsSpacetimeGeodesic γ univ) {t₀ : ℝ}
    (hunit : S.gA γ (vel γ) (vel γ) t₀=-1) {e : Fin 2 → ℝ → E}
    (hpar : ∀ i,S.IsParallelAlong γ (e i) univ)
    (hke : ∀ i,S.gA γ (vel γ) (e i) t₀=0)
    (hee : ∀ i j,S.gA γ (e i) (e j) t₀=if i=j then 1 else 0) :
    ∃ f : Fin 3 → ℝ → E,S.IsTimelikeFrameAlong γ f univ ∧
      ∀ i : Fin 2,∀ t,f i.castSucc t=e i t := by
  have hb := (S.met (γ t₀)).lorentz _ (S.met_mem_U (γ t₀))
  obtain ⟨f₀,hTf₀,hon,hanchor⟩ := extend_two_unit_timelike hb hunit hdim hke hee
  obtain ⟨f,hF,hinit⟩ := S.transport_timelikeFrame hG (mem_univ t₀) hunit f₀ hTf₀ hon
  refine ⟨f,hF,?_⟩
  intro i t
  exact LorentzSpacetimeC2.IsParallelAlong.eqOn S hG isOpen_univ isPreconnected_univ subset_rfl
    (hF.parallel i.castSucc) (hpar i) (mem_univ t₀)
    ((hinit i.castSucc).trans (hanchor i)) (mem_univ t)

/-- Pull back ONLY the actual parallel pair. No normalized TL frame is built. -/
theorem two_parallel_normalized {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (hG : S.IsSpacetimeGeodesic γ univ)
    (hpar : ∀ i,S.IsParallelAlong γ (e i) univ) (scale t₀ : ℝ) :
    ∀ i,S.IsParallelAlong (fun s => γ (scale*s+t₀))
      (fun s => e i (scale*s+t₀)) univ := by
  intro i
  simpa using (hpar i).comp_affine' hG scale t₀

theorem original_unit_normalized_norm {γ : ℝ → X}
    (hunit : ∀ t,S.gA γ (vel γ) (vel γ) t=-1) (scale t₀ s : ℝ) :
    S.gA (fun r => γ (scale*r+t₀)) (vel (fun r => γ (scale*r+t₀)))
      (vel (fun r => γ (scale*r+t₀))) s=-(scale^2) := by
  have h := hunit (scale*s+t₀)
  simp only [LorentzSpacetimeC2.gA,LorentzSpacetimeC2.vel_comp_affine_local,map_smul,
    _root_.smul_apply,smul_eq_mul] at h ⊢
  rw [h]
  ring

/-- Exact matrix factor Mhat=lambda Morig. This uses only the actual Riemann
affine identity and the pure six-integral affine identity, with SAME chi/omega. -/
theorem six_matrix_normalized (γ : ℝ → X) (e : Fin 2 → ℝ → E)
    (χ : ℝ → ℝ) {scale A B : ℝ} (hscale : 0<scale) (hAB : A<B) (t₀ ω : ℝ) :
    tidalSixMatrix (S.tidalA (fun s => γ (scale*s+t₀))
      (fun i s => e i (scale*s+t₀))) χ A B ω =
      scale • tidalSixMatrix (S.tidalA γ e) χ (scale*A+t₀) (scale*B+t₀) ω :=
  S.tidalSixMatrix_comp_affine_pos χ hscale hAB t₀ ω

theorem same_coefficients_negative_original {γ : ℝ → X} {e : Fin 2 → ℝ → E}
    (χ : ℝ → ℝ) {scale A B : ℝ} (hscale : 0<scale) (hAB : A<B) (t₀ ω : ℝ)
    (c : TidalSix → ℝ)
    (hhat : c ⬝ᵥ (tidalSixMatrix (S.tidalA (fun s => γ (scale*s+t₀))
      (fun i s => e i (scale*s+t₀))) χ A B ω *ᵥ c)<0) :
    c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ (scale*A+t₀) (scale*B+t₀) ω *ᵥ c)<0 := by
  rw [six_matrix_normalized γ e χ hscale hAB t₀ ω] at hhat
  have hm : scale*(c ⬝ᵥ (tidalSixMatrix (S.tidalA γ e) χ (scale*A+t₀) (scale*B+t₀) ω *ᵥ c))<0 := by
    simpa only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using hhat
  nlinarith

variable [Fact (Module.finrank ℝ E=4)]

theorem original_null_NegSix_of_normalized_two {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ) {t₀ : ℝ}
    (hnull : S.gA γ (vel γ) (vel γ) t₀=0)
    (hfuture : S.C2ConeAt (γ t₀) (vel γ t₀)) {e : Fin 2 → ℝ → E}
    (hpar : ∀ i,S.IsParallelAlong γ (e i) univ)
    (hke : ∀ i,S.gA γ (vel γ) (e i) t₀=0)
    (hee : ∀ i j,S.gA γ (e i) (e j) t₀=if i=j then 1 else 0)
    (χ : ℝ → ℝ) {scale A B : ℝ} (hscale : 0<scale) (hAB : A<B) (ω : ℝ)
    (c : TidalSix → ℝ)
    (hhat : c ⬝ᵥ (tidalSixMatrix (S.tidalA (fun s => γ (scale*s+t₀))
      (fun i s => e i (scale*s+t₀))) χ A B ω *ᵥ c)<0) :
    G3WholeLine.NegSixNull S χ ω γ := by
  obtain ⟨l,hF⟩ := complete_null_preserving_two hG hnull hfuture hpar hke hee
  exact ⟨l,e,scale*A+t₀,scale*B+t₀,hF,by nlinarith [mul_lt_mul_of_pos_left hAB hscale],
    c,same_coefficients_negative_original χ hscale hAB t₀ ω c hhat⟩

theorem original_unit_timelike_NegSix_of_normalized_two {γ : ℝ → X}
    (hG : S.IsSpacetimeGeodesic γ univ) {t₀ : ℝ}
    (hunit : S.gA γ (vel γ) (vel γ) t₀=-1) {e : Fin 2 → ℝ → E}
    (hpar : ∀ i,S.IsParallelAlong γ (e i) univ)
    (hke : ∀ i,S.gA γ (vel γ) (e i) t₀=0)
    (hee : ∀ i j,S.gA γ (e i) (e j) t₀=if i=j then 1 else 0)
    (χ : ℝ → ℝ) {scale A B : ℝ} (hscale : 0<scale) (hAB : A<B) (ω : ℝ)
    (c : TidalSix → ℝ)
    (hhat : c ⬝ᵥ (tidalSixMatrix (S.tidalA (fun s => γ (scale*s+t₀))
      (fun i s => e i (scale*s+t₀))) χ A B ω *ᵥ c)<0) :
    G3WholeLine.NegSixTimelike S χ ω γ := by
  obtain ⟨f,hF,hanchor⟩ := complete_unit_timelike_preserving_two Fact.out hG hunit hpar hke hee
  have hK : G3WholeLine.timelikeScreenTwoTidal S γ f=S.tidalA γ e := by
    funext t
    ext i j
    simp only [G3WholeLine.timelikeScreenTwoTidal,Matrix.of_apply,
      LorentzSpacetimeC2.tidalA,LorentzSpacetimeC2.gA,LorentzSpacetimeC2.riemA,hanchor]
  refine ⟨f,scale*A+t₀,scale*B+t₀,hF,by nlinarith [mul_lt_mul_of_pos_left hAB hscale],c,?_⟩
  rw [hK]
  exact same_coefficients_negative_original χ hscale hAB t₀ ω c hhat
end ActualSpacetime

/-! These intermediate negative-matrix hypotheses are discharged by the actual
reference-flow, initial-screen lift and all-complete-line gate construction.
The original prescribed tests are unit timelike or nonzero future null. Only the
two parallel screens are pulled back: the normalized timelike norm is -lambda^2.
No negative-matrix or flow provider is a field of the frozen curvature condition. -/
end SingularityLab.Geometry.G2FrameCompletion
