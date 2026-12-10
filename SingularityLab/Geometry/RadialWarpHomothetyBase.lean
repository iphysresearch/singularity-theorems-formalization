import SingularityLab.Geometry.RadialWarpHomothetyObservable

set_option autoImplicit false
noncomputable section
namespace SingularityLab.Geometry

namespace LorentzMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem homothety_one (M : LorentzMetric E) : M.homothety 1 (by norm_num)=M := by
  cases M
  simp only [homothety,one_smul]

end LorentzMetric

namespace LorentzSpacetime
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]

theorem homothety_one_one (S : LorentzSpacetime E X) :
    S.homothety 1 1 (by norm_num) (by norm_num)=S := by
  cases S
  simp only [homothety,LorentzMetric.homothety_one,one_smul]

end LorentzSpacetime

namespace RadialWarp.G2Homothety
attribute [local instance] G2Strict.carrier_nonempty

theorem spacetime_base : spacetime baseParameter=G2Strict.spacetime := by
  simpa only [spacetime,metricScale_base,timeScale_base] using
    G2Strict.spacetime.homothety_one_one

theorem initialCarrier_base : initialCarrier=
    (ControlledTube.Gate.gateEmbeddedUnitSlice G2Strict.radius).carrier := rfl

end RadialWarp.G2Homothety
end SingularityLab.Geometry
