import SingularityLab.Geometry.C2TrappedSurface
import SingularityLab.Geometry.C2HPGlobalCore
import SingularityLab.Geometry.C2HPComplete
import SingularityLab.Geometry.C2HPGlobalBridge
import SingularityLab.Geometry.C2HPWitnessBridge

/-!
# Trapped-surface to HP trapping bridge

The local trapped-surface data already provide a compact same-spacetime carrier.  This module
adds the two global set-theoretic obligations needed by the HP trapping alternative: achronality
of the carrier and compactness of its actual future horismos.  Under those explicit fields the
carrier becomes `C2IsFutureTrapped` and can be consumed by the existing conditional HP core.
Neither obligation is derived from the local negative expansions.
-/

set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- A trapped-surface witness with the global achronality/horismos obligations made explicit. -/
structure C2TrappedSurfaceHPData where
  trapped : C2TrappedSurfaceData S
  achronal : S.C2IsAchronal trapped.carrier
  future_horismos_compact : IsCompact (S.C2EFut trapped.carrier)

theorem C2TrappedSurfaceHPData.toFutureTrapped
    (D : C2TrappedSurfaceHPData (S := S)) : S.C2IsFutureTrapped D.trapped.carrier :=
  ⟨D.trapped.nonempty, D.achronal, D.trapped.closed, D.future_horismos_compact⟩

theorem C2TrappedSurfaceHPData.toHPTrappingData
    (D : C2TrappedSurfaceHPData (S := S)) : S.C2HPTrappingData :=
  Or.inl ⟨D.trapped.carrier, D.toFutureTrapped⟩

theorem c2_hawking_penrose_of_trapped_surface_hp_data
    [Fact (Module.finrank ℝ E = 4)]
    (D : C2TrappedSurfaceHPData (S := S))
    (hcore : S.C2HPGlobalCore) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete :=
  S.c2_hawking_penrose_of_global_core hcore hchr hR hgen D.toHPTrappingData

theorem c2_hawking_penrose_complete_of_trapped_surface_hp_data
    [Fact (Module.finrank ℝ E = 4)]
    (D : C2TrappedSurfaceHPData (S := S))
    (hcore : S.C2HPGlobalCoreComplete) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete :=
  S.c2_hawking_penrose_complete_of_global_core hcore hchr hR hgen
    (Or.inl D.toHPTrappingData)

theorem c2_hawking_penrose_of_trapped_surface_and_global_bridge
    [Fact (Module.finrank ℝ E = 4)]
    (D : C2TrappedSurfaceHPData (S := S))
    (B : S.C2HPGlobalBridge) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete :=
  S.c2_hawking_penrose_complete_of_global_bridge B hchr hR hgen
    (Or.inl D.toHPTrappingData)

theorem c2_hawking_penrose_of_trapped_surface_and_witness_bridge
    [Fact (Module.finrank ℝ E = 4)]
    (D : C2TrappedSurfaceHPData (S := S))
    (B : C2HPGlobalWitnessBridge (S := S)) (hchr : S.C2IsChronological)
    (hR : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete :=
  S.c2_hawking_penrose_complete_of_witness_bridge B hchr hR hgen
    (Or.inl D.toHPTrappingData)

end LorentzSpacetimeC2

end SingularityLab.Geometry
