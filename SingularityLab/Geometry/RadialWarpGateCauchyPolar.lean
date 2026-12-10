-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.Geometry.RadialWarpG2StrictInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2CauchyPolar
open Set Filter Topology ContinuousLinearMap
open Minkowski (E4)

abbrev UnitSphere := {z : E4 // radiusSquare z=1}

theorem unit_mem_domain (u : UnitSphere) : (u:E4)∈RadialWarp.domain := by
  change 0<radiusSquare (u:E4)
  rw [u.property]
  norm_num

theorem cosmicTime_exp_smul {z : E4} (hz : z∈RadialWarp.domain) (t : ℝ) :
    cosmicTime (Real.exp t • z)=t+cosmicTime z := by
  rw [cosmicTime,radiusSquare_smul,
    Real.log_mul (pow_ne_zero 2 (Real.exp_ne_zero t)) (ne_of_gt hz),
    Real.log_pow,Real.log_exp]
  unfold cosmicTime
  ring

noncomputable def normalize (z : E4) : E4 := Real.exp (-cosmicTime z) • z

theorem normalize_radius {z : E4} (hz : z∈RadialWarp.domain) :
    radiusSquare (normalize z)=1 := by
  rw [normalize,radiusSquare_smul,← ControlledTube.CosmicCoverage.exp_twice_cosmicTime hz]
  rw [pow_two,← Real.exp_add,← Real.exp_add]
  convert Real.exp_zero using 1 <;> congr 1 <;> ring

theorem normalize_exp_smul {z : E4} (hz : z∈RadialWarp.domain) (t : ℝ) :
    normalize (Real.exp t • z)=normalize z := by
  rw [normalize,cosmicTime_exp_smul hz,smul_smul,← Real.exp_add,normalize]
  congr 1
  congr 1
  ring

theorem normalize_of_unit (u : UnitSphere) : normalize (u:E4)=(u:E4) := by
  simp only [normalize,cosmicTime,u.property,Real.log_one,zero_div,neg_zero,Real.exp_zero,one_smul]

noncomputable def polarForward (x : RadialWarp.Carrier) : ℝ × UnitSphere :=
  (cosmicTime (x:E4),⟨normalize (x:E4),normalize_radius x.property⟩)

noncomputable def polarInverse (v : ℝ × UnitSphere) : RadialWarp.Carrier :=
  ⟨Real.exp v.1 • (v.2:E4),by
    change 0<radiusSquare (Real.exp v.1 • (v.2:E4))
    rw [radiusSquare_smul,v.2.property,mul_one]
    exact pow_pos (Real.exp_pos v.1) 2⟩

theorem continuous_cosmicTime :
    Continuous (fun x : RadialWarp.Carrier => cosmicTime (x:E4)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (cosmicTime_contDiffOn.contDiffAt
    (RadialWarp.isOpen_domain.mem_nhds x.property)).continuousAt.comp
      continuous_subtype_val.continuousAt

theorem continuous_polarForward : Continuous polarForward := by
  apply continuous_cosmicTime.prodMk
  exact ((Real.continuous_exp.comp continuous_cosmicTime.neg).smul
    continuous_subtype_val).subtype_mk _

theorem continuous_polarInverse : Continuous polarInverse := by
  exact ((Real.continuous_exp.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

noncomputable def polarHomeomorph : RadialWarp.Carrier ≃ₜ ℝ × UnitSphere where
  toFun := polarForward
  invFun := polarInverse
  left_inv := by
    intro x
    apply Subtype.ext
    change Real.exp (cosmicTime (x:E4)) •
      (Real.exp (-cosmicTime (x:E4)) • (x:E4))=(x:E4)
    rw [smul_smul,← Real.exp_add]
    simp
  right_inv := by
    rintro ⟨t,u⟩
    apply Prod.ext
    · change cosmicTime (Real.exp t • (u:E4))=t
      rw [cosmicTime_exp_smul (unit_mem_domain u)]
      simp [cosmicTime,u.property]
    · apply Subtype.ext
      change normalize (Real.exp t • (u:E4))=(u:E4)
      rw [normalize_exp_smul (unit_mem_domain u),normalize_of_unit]
  continuous_toFun := continuous_polarForward
  continuous_invFun := continuous_polarInverse

/-- The actual G2 gate, viewed inside the already constructed polar carrier. -/
def gatedRegion : Set RadialWarp.Carrier :=
  {x | (x:E4)∈ControlledTube.Gate.carrierSet G2Strict.radius}

theorem gatedRegion_isOpen : IsOpen gatedRegion :=
  (ControlledTube.Gate.isOpen_carrierSet G2Strict.radius).preimage continuous_subtype_val

def polarRegion : Set (ℝ × UnitSphere) := polarHomeomorph '' gatedRegion

theorem polarRegion_isOpen : IsOpen polarRegion :=
  polarHomeomorph.isOpenMap gatedRegion gatedRegion_isOpen

theorem polarRegion_contains_zero_slice (u : UnitSphere) : (0,u)∈polarRegion := by
  let x : RadialWarp.Carrier := ⟨(u:E4),unit_mem_domain u⟩
  refine ⟨x,ControlledTube.Gate.slice_subset_carrierSet G2Strict.radius u.property,?_⟩
  apply Prod.ext
  · change cosmicTime (u:E4)=0
    simp [cosmicTime,u.property]
  · apply Subtype.ext
    exact normalize_of_unit u

end SingularityLab.Geometry.RadialWarp.G2CauchyPolar
