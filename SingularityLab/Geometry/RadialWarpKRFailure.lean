-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpG2StrictInstance
import SingularityLab.Analysis.KRHatSelection
import SingularityLab.Geometry.RadialWarpCanonicalFixedIndex
import SingularityLab.Geometry.C2NullScreenParallel

/-! Production finite-segment comparison, 2026-11-26.
Module: SingularityLab.Geometry.RadialWarpKRFailure.
All final curvature data are computed on G2Strict.spacetime/negativeNullLine.
The field V has Lorentz norm +1 and is actually parallel/perpendicular to k;
no Pi-norm isometry, invariant plane or desired index-sign field is assumed.
The finite FTC and shifted endpoint theorems are proved in the imports.
R3 exports actualR_continuous for the actual physical-index companion.
R2 adds ORIGINAL finite-segment fields: parallelism/unit/perpendicularity are
required only on [a,b], with no global-extension provider. R1 is retained intact.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.Analysis.KRHat
open Set

theorem hat_eq_left {A D δ t : ℝ} (hδ : 0<δ) (hgap : A+δ ≤ D-δ)
    (ht : t∈Icc A (A+δ)) : hat A D δ t=(t-A)/δ := by
  have h0 : 0 ≤ (t-A)/δ:=div_nonneg (by linarith [ht.1]) hδ.le
  have h1 : (t-A)/δ ≤ 1:=(div_le_iff₀ hδ).mpr (by linarith [ht.2])
  have hLR : (t-A)/δ ≤ (D-t)/δ:=(div_le_div_iff_of_pos_right hδ).mpr (by linarith [ht.2])
  simp only [hat,min_eq_left hLR,min_eq_right h1,max_eq_right h0]

theorem hat_eq_middle {A D δ t : ℝ} (hδ : 0<δ)
    (ht : t∈Icc (A+δ) (D-δ)) : hat A D δ t=1 := by
  have h1 : 1 ≤ (t-A)/δ:=(le_div_iff₀ hδ).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (D-t)/δ:=(le_div_iff₀ hδ).mpr (by linarith [ht.2])
  simp only [hat,min_eq_left (le_min h1 h2)]
  norm_num

theorem hat_eq_right {A D δ t : ℝ} (hδ : 0<δ) (hgap : A+δ ≤ D-δ)
    (ht : t∈Icc (D-δ) D) : hat A D δ t=(D-t)/δ := by
  have h0 : 0 ≤ (D-t)/δ:=div_nonneg (by linarith [ht.2]) hδ.le
  have h1 : (D-t)/δ ≤ 1:=(div_le_iff₀ hδ).mpr (by linarith [ht.1])
  have hRL : (D-t)/δ ≤ (t-A)/δ:=(div_le_div_iff_of_pos_right hδ).mpr (by linarith [ht.1])
  simp only [hat,min_eq_right hRL,min_eq_right h1,max_eq_right h0]

theorem hat_zero_outside {A D δ t : ℝ} (hδ : 0<δ) (ht : t<A ∨ D<t) :
    hat A D δ t=0 := by
  apply max_eq_left
  rcases ht with hL | hR
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

/-- Equality only on the original finite segment transfers ALL KR guards,
including closed sign neighborhoods and the original integral. -/
theorem KR33Trigger_transfer {k q : ℝ→ℝ} {a b t1 t2 δ : ℝ}
    (heq : ∀t∈Icc a b,k t=q t) (h : KR33Trigger k a b t1 t2 δ) :
    KR33Trigger q a b t1 t2 δ := by
  rcases h with ⟨ha,ht,hb,hδ,hsep,hale,hdbe,hs1,hs2,hI⟩
  have eq1 : ∀t∈Icc (t1-δ) (t1+δ),k t=q t := by
    intro t hx
    exact heq t ⟨hale.trans hx.1,by linarith [hx.2]⟩
  have eq2 : ∀t∈Icc (t2-δ) (t2+δ),k t=q t := by
    intro t hx
    exact heq t ⟨by linarith [hx.1],hx.2.trans hdbe⟩
  have sign1 : ConstantSign q (t1-δ) (t1+δ) := by
    rcases hs1 with hp | hn
    · exact Or.inl (fun t hx=>by rw [←eq1 t hx];exact hp t hx)
    · exact Or.inr (fun t hx=>by rw [←eq1 t hx];exact hn t hx)
  have sign2 : ConstantSign q (t2-δ) (t2+δ) := by
    rcases hs2 with hp | hn
    · exact Or.inl (fun t hx=>by rw [←eq2 t hx];exact hp t hx)
    · exact Or.inr (fun t hx=>by rw [←eq2 t hx];exact hn t hx)
  have ei : (∫t in t1..t2,k t)=∫t in t1..t2,q t := by
    apply intervalIntegral.integral_congr
    intro t hx
    rw [uIcc_of_le ht.le] at hx
    exact heq t ⟨ha.le.trans hx.1,hx.2.trans hb.le⟩
  exact ⟨ha,ht,hb,hδ,hsep,hale,hdbe,sign1,sign2,ei ▸ hI⟩

end SingularityLab.Analysis.KRHat

namespace SingularityLab.Geometry
open Set Filter Topology Matrix
open SingularityLab.Analysis.KRHat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise actual Riemann quadratic form in the genuine null-screen quotient. -/
theorem kr_point_quadratic (M : LorentzMetricC2 E) {x k l : E} {e : Fin 2→E}
    (hx : x∈M.U) (hk : M.g x k k=0) (hl : M.g x l l=0) (hkl : M.g x k l= -1)
    (hke : ∀i,M.g x k (e i)=0) (hle : ∀i,M.g x l (e i)=0)
    (hee : ∀i j,M.g x (e i) (e j)=if i=j then 1 else 0)
    (hdim : Module.finrank ℝ E=4) {v : E} (hv : M.g x k v=0) :
    M.g x v (M.riem x v k k)=
      (fun i=>M.g x (e i) v) ⬝ᵥ
        ((Matrix.of fun i j=>M.g x (e i) (M.riem x (e j) k k))*ᵥ(fun i=>M.g x (e i) v)) := by
  have hexp:=FormAlg.null_expand (M.isSymmForm_g hx) hk hl hkl hke hle hee hdim hv
  rw [M.tidal_expand_null hx hk hl hkl hke hle hee hdim hv v]
  have hfront (j : Fin 2) : M.g x v (M.riem x (e j) k k)=
      ∑i,(M.g x (e i) v)*M.g x (e i) (M.riem x (e j) k k) := by
    conv_lhs => rw [hexp]
    simp only [map_add,map_sum,map_smul,_root_.add_apply,_root_.sum_apply,
      _root_.smul_apply,smul_eq_mul,M.g_riem_tangent hx, mul_zero,zero_add]
  simp_rw [hfront]
  simp only [Matrix.mulVec,Matrix.of_apply,dotProduct,Fin.sum_univ_two]
  ring

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Arbitrary actual parallel unit normal has CONSTANT unit quotient coordinates.
No claim that V lies in a prescribed invariant two-plane is needed. -/
theorem kr_parallel_coordinates {S : LorentzSpacetimeC2 E X}
    {γ₀ : ℝ→X} {n : ℝ→E} {e : Fin 2→ℝ→E}
    (hF : S.IsNullFrameAlong γ₀ n e univ) (hdim : Module.finrank ℝ E=4)
    (V : ℝ→E) (hpar : S.IsParallelAlong γ₀ V univ)
    (hperp : ∀t,S.gA γ₀ (vel γ₀) V t=0) (hunit : ∀t,S.gA γ₀ V V t=1) :
    ∃c : Fin 2→ℝ,c ⬝ᵥ c=1 ∧ ∀t,
      S.gA γ₀ V (S.riemA γ₀ V (vel γ₀) (vel γ₀)) t=
        c ⬝ᵥ (S.tidalA γ₀ e t*ᵥ c) := by
  let c : Fin 2→ℝ:=fun i=>S.gA γ₀ (e i) V 0
  have hcoord : ∀t i,S.gA γ₀ (e i) V t=c i := by
    intro t i
    have hd : ∀r∈univ,deriv (S.gA γ₀ (e i) V) r=0 := by
      intro r hr
      have h:=(LorentzSpacetimeC2.hasDerivAt_screen_coordinate hF hr (hpar r hr).1 i).deriv
      simpa [LorentzSpacetimeC2.gA,(hpar r hr).2] using h
    exact hF.geod.1.is_const_of_deriv_eq_zero hF.geod.2.1
      (fun r hr=>(LorentzSpacetimeC2.hasDerivAt_screen_coordinate hF hr (hpar r hr).1 i).differentiableAt.differentiableWithinAt)
      hd (mem_univ t) (mem_univ 0)
  have hnorm : c ⬝ᵥ c=1 := by
    let M:=S.met (γ₀ 0)
    let x:=chartAt E (γ₀ 0) (γ₀ 0)
    let k:=vel (E:=E) γ₀ 0
    let v : NullScreenQuotient.Perp (M.g x) k:=⟨V 0,hperp 0⟩
    have h:=NullScreenQuotient.pairing_eq_coordinates (M.g x) k (fun i=>e i 0) (n 0)
      (M.isSymmForm_g (S.met_mem_U (γ₀ 0))) (hF.null 0 (mem_univ _))
      (hF.null_l 0 (mem_univ _)) (hF.cross 0 (mem_univ _))
      (hF.perp_k 0 (mem_univ _)) (hF.perp_l 0 (mem_univ _))
      (hF.orthonormal 0 (mem_univ _)) hdim v v
    change S.gA γ₀ V V 0=c ⬝ᵥ c at h
    exact h.symm.trans (hunit 0)
  refine ⟨c,hnorm,?_⟩
  intro t
  have h:=kr_point_quadratic (S.met (γ₀ t)) (S.met_mem_U (γ₀ t))
    (hF.null t (mem_univ _)) (hF.null_l t (mem_univ _)) (hF.cross t (mem_univ _))
    (hF.perp_k t (mem_univ _)) (hF.perp_l t (mem_univ _))
    (hF.orthonormal t (mem_univ _)) hdim (hperp t)
  change S.gA γ₀ V (S.riemA γ₀ V (vel γ₀) (vel γ₀)) t=
    (fun i=>S.gA γ₀ (e i) V t) ⬝ᵥ
      (S.tidalA γ₀ e t*ᵥ(fun i=>S.gA γ₀ (e i) V t)) at h
  simpa only [hcoord] using h

/-- ORIGINAL finite-segment parallel fields, with no global parallelism premise.
HasDerivAt at the closed endpoints supplies continuity; the interval mean-value
lemma makes their quotient coordinates constant all the way to both endpoints. -/
theorem kr_parallel_coordinates_segment {S : LorentzSpacetimeC2 E X}
    {γ₀ : ℝ→X} {n : ℝ→E} {e : Fin 2→ℝ→E}
    (hF : S.IsNullFrameAlong γ₀ n e univ) (hdim : Module.finrank ℝ E=4)
    {a b : ℝ} (hab : a ≤ b) (V : ℝ→E)
    (hpar : S.IsParallelAlong γ₀ V (Icc a b))
    (hperp : ∀t∈Icc a b,S.gA γ₀ (vel γ₀) V t=0)
    (hunit : ∀t∈Icc a b,S.gA γ₀ V V t=1) :
    ∃c : Fin 2→ℝ,c ⬝ᵥ c=1 ∧ ∀t∈Icc a b,
      S.gA γ₀ V (S.riemA γ₀ V (vel γ₀) (vel γ₀)) t=
        c ⬝ᵥ (S.tidalA γ₀ e t*ᵥ c) := by
  let c : Fin 2→ℝ:=fun i=>S.gA γ₀ (e i) V a
  have hcoord : ∀t∈Icc a b,∀i,S.gA γ₀ (e i) V t=c i := by
    intro t ht i
    have hz : ∀r∈Icc a b,HasDerivAt (S.gA γ₀ (e i) V) 0 r := by
      intro r hr
      have hd:=LorentzSpacetimeC2.hasDerivAt_screen_coordinate hF (mem_univ r) (hpar r hr).1 i
      simpa [LorentzSpacetimeC2.gA,(hpar r hr).2] using hd
    have hc : ContinuousOn (S.gA γ₀ (e i) V) (Icc a b) :=
      fun r hr=>(hz r hr).continuousAt.continuousWithinAt
    exact constant_of_has_deriv_right_zero hc
      (fun r hr=>(hz r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt) t ht
  have hnorm : c ⬝ᵥ c=1 := by
    let M:=S.met (γ₀ a)
    let x:=chartAt E (γ₀ a) (γ₀ a)
    let k:=vel (E:=E) γ₀ a
    let v : NullScreenQuotient.Perp (M.g x) k:=⟨V a,hperp a ⟨le_rfl,hab⟩⟩
    have h:=NullScreenQuotient.pairing_eq_coordinates (M.g x) k (fun i=>e i a) (n a)
      (M.isSymmForm_g (S.met_mem_U (γ₀ a))) (hF.null a (mem_univ _))
      (hF.null_l a (mem_univ _)) (hF.cross a (mem_univ _))
      (hF.perp_k a (mem_univ _)) (hF.perp_l a (mem_univ _))
      (hF.orthonormal a (mem_univ _)) hdim v v
    change S.gA γ₀ V V a=c ⬝ᵥ c at h
    exact h.symm.trans (hunit a ⟨le_rfl,hab⟩)
  refine ⟨c,hnorm,?_⟩
  intro t ht
  have h:=kr_point_quadratic (S.met (γ₀ t)) (S.met_mem_U (γ₀ t))
    (hF.null t (mem_univ _)) (hF.null_l t (mem_univ _)) (hF.cross t (mem_univ _))
    (hF.perp_k t (mem_univ _)) (hF.perp_l t (mem_univ _))
    (hF.orthonormal t (mem_univ _)) hdim (hperp t ht)
  change S.gA γ₀ V (S.riemA γ₀ V (vel γ₀) (vel γ₀)) t=
    (fun i=>S.gA γ₀ (e i) V t) ⬝ᵥ
      (S.tidalA γ₀ e t*ᵥ(fun i=>S.gA γ₀ (e i) V t)) at h
  simpa only [hcoord t ht] using h

end SingularityLab.Geometry

namespace SingularityLab.Geometry.RadialWarp.G2Strict.KRComparison
open Set Matrix MatrixODE ControlProfile ControlledTube
open SingularityLab.Analysis.KRHat
open Minkowski (E4)
attribute [local instance] SingularityLab.Geometry.RadialWarp.G2Strict.carrier_nonempty

private theorem actualRestrictedNonempty :
    Nonempty (OpenMetric.Carrier (restrictedMetric (Gate.carrierSet radius)
      (Gate.isOpen_carrierSet radius) (Gate.carrierSet_subset_good radius))) :=
  SingularityLab.Geometry.RadialWarp.G2Strict.carrier_nonempty
attribute [local instance] actualRestrictedNonempty

noncomputable abbrev S:=SingularityLab.Geometry.RadialWarp.G2Strict.spacetime.toC2
noncomputable abbrev γ:=SingularityLab.Geometry.RadialWarp.G2Strict.negativeNullLine
noncomputable abbrev e:=nullScreenField collarWarp collarWarp_contDiff warpLower
noncomputable abbrev n:=nullCompanionField collarWarp collarWarp_contDiff warpLower

private theorem actualFrame : S.IsNullFrameAlong γ n e univ := by
  exact restrictedNullLine_c2_nullFrame (Gate.carrierSet radius) (Gate.isOpen_carrierSet radius)
    (Gate.carrierSet_subset_good radius) (Gate.nullCoords_mem_carrierSet radius_pos)

private theorem actualK (s : ℝ) :
    S.tidalA γ e s=rotatingPulseK pulseLength (s-10)-canonicalEffectiveR s •(1:Matrix (Fin 2) (Fin 2) ℝ) := by
  exact (restrictedNullLine_c2_tidalA (Gate.carrierSet radius) (Gate.isOpen_carrierSet radius)
    (Gate.carrierSet_subset_good radius) (Gate.nullCoords_mem_carrierSet radius_pos) e s).trans
    (nullLine_tidalA_global s)

/-- Continuity of R comes from the actual global K and its computed trace, not an external bound. -/
theorem actualR_continuous : Continuous canonicalEffectiveR := by
  let P : ℝ→Matrix (Fin 2) (Fin 2) ℝ:=fun s=>rotatingPulseK pulseLength (s-10)
  let K : ℝ→Matrix (Fin 2) (Fin 2) ℝ:=fun s=>ControlledTube.spacetime.toC2.tidalA nullLine e s
  have hp : Continuous P:=(rotatingPulseK_continuous pulseLength).comp (continuous_id.sub continuous_const)
  have hk : Continuous K:=nullLine_tidalA_continuous
  have hp0:=(continuous_apply 0).comp ((continuous_apply 0).comp hp)
  have hp1:=(continuous_apply 1).comp ((continuous_apply 1).comp hp)
  have hk0:=(continuous_apply 0).comp ((continuous_apply 0).comp hk)
  have hk1:=(continuous_apply 1).comp ((continuous_apply 1).comp hk)
  have he : canonicalEffectiveR=fun s=>((P s 0 0+P s 1 1)-(K s 0 0+K s 1 1))/2 := by
    funext s
    have h0:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 0 0) (nullLine_tidalA_global s)
    have h1:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 1 1) (nullLine_tidalA_global s)
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,ite_true,smul_eq_mul,mul_one] at h0 h1
    dsimp [P,K]
    linarith
  rw [he]
  exact ((hp0.add hp1).sub (hk0.add hk1)).div_const 2

noncomputable def actualPotential (V : ℝ→E4) (s : ℝ) : ℝ :=
  S.gA γ V (S.riemA γ V (vel γ) (vel γ)) s

/-- Same actual fixed parallel unit E; its potential is the explicit scalar model. -/
theorem actualPotential_model (V : ℝ→E4) (hpar : S.IsParallelAlong γ V univ)
    (hperp : ∀s,S.gA γ (vel γ) V s=0) (hunit : ∀s,S.gA γ V V s=1) :
    ∃φ:ℝ,actualPotential V=pulseScalar pulseLength φ canonicalEffectiveR := by
  obtain ⟨c,hc,hquad⟩:=SingularityLab.Geometry.kr_parallel_coordinates
    actualFrame Minkowski.finrank_E4 V hpar hperp hunit
  obtain ⟨φ,hφ⟩:=rotatingUnitVector_exhausts hc
  refine ⟨φ,?_⟩
  funext s
  unfold actualPotential
  rw [hquad,actualK]
  have heq : c ⬝ᵥ ((rotatingPulseK pulseLength (s-10)-canonicalEffectiveR s •(1:Matrix (Fin 2) (Fin 2) ℝ))*ᵥ c)=
      ((rotatingPulseA pulseLength (s-10))^2*rotatingFixedPotential φ (s-10)-
        ((deriv (rotatingPulseA pulseLength) (s-10))^2+(deriv (rotatingPulseB pulseLength) (s-10))^2))-
        canonicalEffectiveR s := by
    rw [dotProduct_comm,hφ]
    simp only [rotatingPulseK,tidalPartitionProfile,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,sub_dotProduct,smul_dotProduct,smul_eq_mul,rotatingUnitVector_unit,
      rotatingFixedPotential_eq,mul_one]
  exact heq

/-- Strict actual finite index for the ORIGINAL shifted piecewise-linear hat. -/
theorem actual_parallel_hat_positive (V : ℝ→E4) (hpar : S.IsParallelAlong γ V univ)
    (hperp : ∀s,S.gA γ (vel γ) V s=0) (hunit : ∀s,S.gA γ V V s=1)
    {A D δ : ℝ} (hδ : 0<δ) (hgap : A+δ ≤ D-δ) :
    0<hatIndex (actualPotential V) A D δ := by
  obtain ⟨φ,hφ⟩:=actualPotential_model V hpar hperp hunit
  rw [hφ]
  exact pulseScalar_hat_positive pulseLength φ actualR_continuous canonicalEffectiveR_pos hδ hgap

/-- All exact KR data, including delta equality and arbitrary actual parallel unit E.
No output/index-sign/geometric witness provider occurs in the statement. -/
theorem negativeNullLine_no_KR33Trigger (V : ℝ→E4) (hpar : S.IsParallelAlong γ V univ)
    (hperp : ∀s,S.gA γ (vel γ) V s=0) (hunit : ∀s,S.gA γ V V s=1)
    (a b t1 t2 δ : ℝ) : ¬KR33Trigger (actualPotential V) a b t1 t2 δ := by
  obtain ⟨φ,hφ⟩:=actualPotential_model V hpar hperp hunit
  rw [hφ]
  exact not_KR33Trigger_pulseScalar pulseLength φ actualR_continuous canonicalEffectiveR_pos a b t1 t2 δ


/-- Same actual model for arbitrary fields parallel ONLY on the original [a,b]. -/
theorem actualPotential_model_segment (V : ℝ→E4) {a b : ℝ} (hab : a ≤ b)
    (hpar : S.IsParallelAlong γ V (Icc a b))
    (hperp : ∀s∈Icc a b,S.gA γ (vel γ) V s=0)
    (hunit : ∀s∈Icc a b,S.gA γ V V s=1) :
    ∃φ:ℝ,∀s∈Icc a b,actualPotential V s=pulseScalar pulseLength φ canonicalEffectiveR s := by
  obtain ⟨c,hc,hquad⟩:=SingularityLab.Geometry.kr_parallel_coordinates_segment
    actualFrame Minkowski.finrank_E4 hab V hpar hperp hunit
  obtain ⟨φ,hφ⟩:=rotatingUnitVector_exhausts hc
  refine ⟨φ,?_⟩
  intro s hs
  unfold actualPotential
  rw [hquad s hs,actualK]
  rw [dotProduct_comm,hφ]
  simp only [pulseScalar,rotatingPulseK,tidalPartitionProfile,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    rotatingUnitVector_unit,rotatingFixedPotential_eq,mul_one]

/-- The original finite-segment E-quantifier, not a globally parallel substitute. -/
theorem negativeNullLine_segment_no_KR33Trigger (V : ℝ→E4) {a b : ℝ} (hab : a ≤ b)
    (hpar : S.IsParallelAlong γ V (Icc a b))
    (hperp : ∀s∈Icc a b,S.gA γ (vel γ) V s=0)
    (hunit : ∀s∈Icc a b,S.gA γ V V s=1) (t1 t2 δ : ℝ) :
    ¬KR33Trigger (actualPotential V) a b t1 t2 δ := by
  obtain ⟨φ,hφ⟩:=actualPotential_model_segment V hab hpar hperp hunit
  intro h
  exact not_KR33Trigger_pulseScalar pulseLength φ actualR_continuous canonicalEffectiveR_pos
    a b t1 t2 δ (KR33Trigger_transfer hφ h)

end SingularityLab.Geometry.RadialWarp.G2Strict.KRComparison
