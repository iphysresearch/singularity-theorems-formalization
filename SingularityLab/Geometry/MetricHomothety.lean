import SingularityLab.Geometry.ClassicalFocusing

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsLorentzian.pos_smul {b : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : IsLorentzian b) {c : ℝ} (hc : 0 < c) : IsLorentzian (c • b) := by
  rcases hb with ⟨hs,e,he,hp⟩
  refine ⟨?_,e,?_,?_⟩
  · intro u v
    simpa only [smul_apply,smul_eq_mul] using congrArg (fun r : ℝ => c*r) (hs u v)
  · simpa only [smul_apply,smul_eq_mul] using mul_neg_of_pos_of_neg hc he
  · intro w hw hne
    have hw0 : b e w=0 := by
      have hh : c*b e w=0 := by simpa only [smul_apply,smul_eq_mul] using hw
      exact (mul_eq_zero.mp hh).resolve_left hc.ne'
    simpa only [smul_apply,smul_eq_mul] using mul_pos hc (hp w hw0 hne)

namespace LorentzMetric

/-- Actual constant positive multiplication of the metric on its SAME domain. -/
noncomputable def homothety (M : LorentzMetric E) (c : ℝ) (hc : 0 < c) :
    LorentzMetric E where
  U := M.U
  isOpen_U := M.isOpen_U
  g := fun x => c • M.g x
  smooth := M.smooth.const_smul c
  lorentz := fun x hx => (M.lorentz x hx).pos_smul hc

variable (M : LorentzMetric E) {c : ℝ} (hc : 0<c)

theorem homothety_U : (M.homothety c hc).U=M.U := rfl

theorem homothety_g (x : E) : (M.homothety c hc).g x=c • M.g x := rfl

theorem homothety_fderiv_g {x : E} (hx : x∈M.U) :
    fderiv ℝ (M.homothety c hc).g x=c • fderiv ℝ M.g x := by
  exact ((M.differentiableAt_g hx).hasFDerivAt.const_smul c).fderiv

variable [FiniteDimensional ℝ E]

/-- The original constructed connection is the constructed connection of c*g.
The proof uses metric compatibility/uniqueness, not an assumed scaling rule. -/
theorem homothety_Γ {x : E} (hx : x∈M.U) :
    (M.homothety c hc).Γ x=M.Γ x := by
  symm
  apply (M.homothety c hc).Γ_unique hx (M.Γ x) (M.Γ_symm hx)
  intro z v w
  rw [homothety_fderiv_g M hc hx]
  simp only [homothety,smul_apply,smul_eq_mul]
  rw [M.compat hx]
  ring

/-- Γ agrees on a genuine ambient open neighborhood before differentiating it. -/
theorem homothety_Γ_germ {x : E} (hx : x∈M.U) :
    (M.homothety c hc).Γ=ᶠ[𝓝 x] M.Γ := by
  filter_upwards [M.isOpen_U.mem_nhds hx] with y hy
  exact homothety_Γ M hc hy

theorem homothety_riem {x : E} (hx : x∈M.U) (u v w : E) :
    (M.homothety c hc).riem x u v w=M.riem x u v w := by
  have hg := homothety_Γ_germ M hc hx
  simp only [riem,hg.fderiv_eq,homothety_Γ M hc hx]

theorem homothety_riemOp {x : E} (hx : x∈M.U) (v w : E) :
    (M.homothety c hc).riemOp x v w=M.riemOp x v w := by
  ext u
  exact homothety_riem M hc hx u v w

theorem homothety_ricci {x : E} (hx : x∈M.U) (v w : E) :
    (M.homothety c hc).ricci x v w=M.ricci x v w := by
  simp only [ricci,homothety_riemOp M hc hx]

theorem homothety_Rm {x : E} (hx : x∈M.U) (u v w z : E) :
    (M.homothety c hc).Rm x u v w z=c*M.Rm x u v w z := by
  simp only [Rm,homothety_riem M hc hx,homothety_g,smul_apply,smul_eq_mul]

theorem homothety_tidalForm {x : E} (hx : x∈M.U) (T a b : E) :
    (M.homothety c hc).tidalForm x T a b=c*M.tidalForm x T a b := by
  exact homothety_Rm M hc hx a T T b

/-- Three covariant-metric factors in the actual HP tensor give c^3. -/
theorem homothety_genTensor {x : E} (hx : x∈M.U) (T a b d e : E) :
    (M.homothety c hc).genTensor x T a b d e=c^3*M.genTensor x T a b d e := by
  simp only [genTensor,homothety_g,homothety_tidalForm M hc hx,
    smul_apply,smul_eq_mul]
  ring

theorem homothety_isGenericVec_iff {x : E} (hx : x∈M.U) (T : E) :
    (M.homothety c hc).IsGenericVec x T ↔ M.IsGenericVec x T := by
  have hpow : c ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
  constructor
  · rintro ⟨a,b,d,e,h⟩
    refine ⟨a,b,d,e,?_⟩
    rw [homothety_genTensor M hc hx] at h
    exact (mul_ne_zero_iff.mp h).2
  · rintro ⟨a,b,d,e,h⟩
    refine ⟨a,b,d,e,?_⟩
    rw [homothety_genTensor M hc hx]
    exact mul_ne_zero hpow h

theorem homothety_covD {γ V : ℝ → E} {t : ℝ} (ht : γ t∈M.U) :
    (M.homothety c hc).covD γ V t=M.covD γ V t := by
  simp only [covD,homothety_Γ M hc ht]

theorem homothety_isGeodesic_iff {γ : ℝ → E} {D : Set ℝ} :
    (M.homothety c hc).IsGeodesic γ D ↔ M.IsGeodesic γ D := by
  constructor
  · intro h
    refine ⟨h.isOpen,h.isPreconnected,h.nonempty,h.mem_U,h.hasDerivAt,?_⟩
    intro t ht
    simpa only [homothety_Γ M hc (h.mem_U t ht)] using h.hasDerivAt_deriv t ht
  · intro h
    refine ⟨h.isOpen,h.isPreconnected,h.nonempty,h.mem_U,h.hasDerivAt,?_⟩
    intro t ht
    simpa only [homothety_Γ M hc (h.mem_U t ht)] using h.hasDerivAt_deriv t ht

/-- No choice of a new maximal domain is needed under constant homothety. -/
theorem homothety_isMaximalGeodesic_iff {γ : ℝ → E} {D : Set ℝ} :
    (M.homothety c hc).IsMaximalGeodesic γ D ↔ M.IsMaximalGeodesic γ D := by
  constructor
  · rintro ⟨hG,hmax⟩
    refine ⟨(homothety_isGeodesic_iff M hc).mp hG,?_⟩
    intro γ' D' hG' hDD' heq
    exact hmax γ' D' ((homothety_isGeodesic_iff M hc).mpr hG') hDD' heq
  · rintro ⟨hG,hmax⟩
    refine ⟨(homothety_isGeodesic_iff M hc).mpr hG,?_⟩
    intro γ' D' hG' hDD' heq
    exact hmax γ' D' ((homothety_isGeodesic_iff M hc).mp hG') hDD' heq

end LorentzMetric
end SingularityLab.Geometry
