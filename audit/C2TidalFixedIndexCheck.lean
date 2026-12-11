import SingularityLab
set_option autoImplicit false
set_option pp.fullNames true

-- Attribute-prefixed public declarations must also be inventoried.
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_zero
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_zero
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_one
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_one

#check @SingularityLab.MatrixODE.finiteTestField
#print axioms SingularityLab.MatrixODE.finiteTestField
#check @SingularityLab.MatrixODE.tidalPair
#print axioms SingularityLab.MatrixODE.tidalPair
#check @SingularityLab.MatrixODE.finiteTidalMatrix
#print axioms SingularityLab.MatrixODE.finiteTidalMatrix
#check @SingularityLab.MatrixODE.tidalPair_symm
#print axioms SingularityLab.MatrixODE.tidalPair_symm
#check @SingularityLab.MatrixODE.finiteTidalMatrix_symm
#print axioms SingularityLab.MatrixODE.finiteTidalMatrix_symm
#check @SingularityLab.MatrixODE.finiteTestField_deriv
#print axioms SingularityLab.MatrixODE.finiteTestField_deriv
#check @SingularityLab.MatrixODE.finiteTestField_zero
#print axioms SingularityLab.MatrixODE.finiteTestField_zero
#check @SingularityLab.MatrixODE.finiteTestField_density
#print axioms SingularityLab.MatrixODE.finiteTestField_density
#check @SingularityLab.MatrixODE.tidalPair_continuousOn
#print axioms SingularityLab.MatrixODE.tidalPair_continuousOn
#check @SingularityLab.MatrixODE.finiteTidalMatrix_quadratic
#print axioms SingularityLab.MatrixODE.finiteTidalMatrix_quadratic

#check @SingularityLab.MatrixODE.TidalSix
#print axioms SingularityLab.MatrixODE.TidalSix
#check @SingularityLab.MatrixODE.tidalSix_card
#print axioms SingularityLab.MatrixODE.tidalSix_card
#check @SingularityLab.MatrixODE.tidalHarmonic
#print axioms SingularityLab.MatrixODE.tidalHarmonic
#check @SingularityLab.MatrixODE.tidalHarmonicPrime
#print axioms SingularityLab.MatrixODE.tidalHarmonicPrime
#check @SingularityLab.MatrixODE.tidalHarmonic_hasDerivAt
#print axioms SingularityLab.MatrixODE.tidalHarmonic_hasDerivAt
#check @SingularityLab.MatrixODE.tidalHarmonic_contDiff
#print axioms SingularityLab.MatrixODE.tidalHarmonic_contDiff
#check @SingularityLab.MatrixODE.tidalUnitParameter
#print axioms SingularityLab.MatrixODE.tidalUnitParameter
#check @SingularityLab.MatrixODE.tidalEndpointCutoff
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_contDiff
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_contDiff
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_bounds
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_bounds
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_plateau
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_plateau
#check @SingularityLab.MatrixODE.tidalEndpointCutoff_nonzero
#print axioms SingularityLab.MatrixODE.tidalEndpointCutoff_nonzero
#check @SingularityLab.MatrixODE.tidalSixBasis
#print axioms SingularityLab.MatrixODE.tidalSixBasis
#check @SingularityLab.MatrixODE.tidalSixBasisPrime
#print axioms SingularityLab.MatrixODE.tidalSixBasisPrime
#check @SingularityLab.MatrixODE.tidalSixBasis_hasDerivAt
#print axioms SingularityLab.MatrixODE.tidalSixBasis_hasDerivAt
#check @SingularityLab.MatrixODE.tidalSixBasis_contDiff
#print axioms SingularityLab.MatrixODE.tidalSixBasis_contDiff
#check @SingularityLab.MatrixODE.tidalSixBasis_left
#print axioms SingularityLab.MatrixODE.tidalSixBasis_left
#check @SingularityLab.MatrixODE.tidalSixBasis_right
#print axioms SingularityLab.MatrixODE.tidalSixBasis_right
#check @SingularityLab.MatrixODE.tidalSixBasisPrime_continuous
#print axioms SingularityLab.MatrixODE.tidalSixBasisPrime_continuous
#check @SingularityLab.MatrixODE.tidalSixMatrix
#print axioms SingularityLab.MatrixODE.tidalSixMatrix
#check @SingularityLab.MatrixODE.tidalSixMatrix_symm
#print axioms SingularityLab.MatrixODE.tidalSixMatrix_symm
#check @SingularityLab.MatrixODE.tidalSixMatrix_quadratic
#print axioms SingularityLab.MatrixODE.tidalSixMatrix_quadratic

#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_conjugate_of_finiteTidalMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_conjugate_of_finiteTidalMatrix_neg
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_finiteTidalMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_finiteTidalMatrix_neg

#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg

#check @SingularityLab.MatrixODE.rotatingD
#print axioms SingularityLab.MatrixODE.rotatingD
#check @SingularityLab.MatrixODE.rotatingK
#print axioms SingularityLab.MatrixODE.rotatingK
#check @SingularityLab.MatrixODE.rotatingTrial
#print axioms SingularityLab.MatrixODE.rotatingTrial
#check @SingularityLab.MatrixODE.rotatingTrialPrime
#print axioms SingularityLab.MatrixODE.rotatingTrialPrime
#check @SingularityLab.MatrixODE.rotatingD_symm
#print axioms SingularityLab.MatrixODE.rotatingD_symm
#check @SingularityLab.MatrixODE.rotatingK_symm
#print axioms SingularityLab.MatrixODE.rotatingK_symm
#check @SingularityLab.MatrixODE.rotatingD_sq
#print axioms SingularityLab.MatrixODE.rotatingD_sq
#check @SingularityLab.MatrixODE.rotatingK_trace
#print axioms SingularityLab.MatrixODE.rotatingK_trace
#check @SingularityLab.MatrixODE.rotatingTrial_hasDerivAt
#print axioms SingularityLab.MatrixODE.rotatingTrial_hasDerivAt
#check @SingularityLab.MatrixODE.rotatingTrial_density
#print axioms SingularityLab.MatrixODE.rotatingTrial_density
#check @SingularityLab.MatrixODE.rotatingPrimitive
#print axioms SingularityLab.MatrixODE.rotatingPrimitive
#check @SingularityLab.MatrixODE.rotatingPrimitive_hasDerivAt
#print axioms SingularityLab.MatrixODE.rotatingPrimitive_hasDerivAt
#check @SingularityLab.MatrixODE.rotatingTrial_index
#print axioms SingularityLab.MatrixODE.rotatingTrial_index
#check @SingularityLab.MatrixODE.rotatingTrial_whole_periods
#print axioms SingularityLab.MatrixODE.rotatingTrial_whole_periods
#check @SingularityLab.MatrixODE.rotatingTrial_period_average
#print axioms SingularityLab.MatrixODE.rotatingTrial_period_average
#check @SingularityLab.MatrixODE.rotatingSupersolution
#print axioms SingularityLab.MatrixODE.rotatingSupersolution
#check @SingularityLab.MatrixODE.rotatingSupersolutionPrime
#print axioms SingularityLab.MatrixODE.rotatingSupersolutionPrime
#check @SingularityLab.MatrixODE.rotatingSupersolutionSecond
#print axioms SingularityLab.MatrixODE.rotatingSupersolutionSecond
#check @SingularityLab.MatrixODE.rotatingSupersolution_hasDerivAt
#print axioms SingularityLab.MatrixODE.rotatingSupersolution_hasDerivAt
#check @SingularityLab.MatrixODE.rotatingSupersolutionPrime_hasDerivAt
#print axioms SingularityLab.MatrixODE.rotatingSupersolutionPrime_hasDerivAt
#check @SingularityLab.MatrixODE.rotatingSupersolution_bounds
#print axioms SingularityLab.MatrixODE.rotatingSupersolution_bounds
#check @SingularityLab.MatrixODE.rotatingSupersolution_pos
#print axioms SingularityLab.MatrixODE.rotatingSupersolution_pos
#check @SingularityLab.MatrixODE.rotatingResidual
#print axioms SingularityLab.MatrixODE.rotatingResidual
#check @SingularityLab.MatrixODE.rotatingResidual_formula
#print axioms SingularityLab.MatrixODE.rotatingResidual_formula
#check @SingularityLab.MatrixODE.rotatingResidual_lower
#print axioms SingularityLab.MatrixODE.rotatingResidual_lower
#check @SingularityLab.MatrixODE.rotatingResidual_ratio_lower
#print axioms SingularityLab.MatrixODE.rotatingResidual_ratio_lower

#check @SingularityLab.Geometry.c2ScreenLift
#print axioms SingularityLab.Geometry.c2ScreenLift
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_covDA
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_covDA
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_pairing
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_pairing
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_tidal
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_tidal
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_indexDensity
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_indexDensity
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_indexForm
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2ScreenLift_indexForm
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalSixMatrix_physical_index
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalSixMatrix_physical_index
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalA_add_tangent
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalA_add_tangent
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalSixMatrix_add_tangent
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_tidalSixMatrix_add_tangent

#check @SingularityLab.MatrixODE.scalarPiconeFlux
#print axioms SingularityLab.MatrixODE.scalarPiconeFlux
#check @SingularityLab.MatrixODE.scalarPiconeFluxPrime
#print axioms SingularityLab.MatrixODE.scalarPiconeFluxPrime
#check @SingularityLab.MatrixODE.scalarPiconeFlux_hasDerivAt
#print axioms SingularityLab.MatrixODE.scalarPiconeFlux_hasDerivAt
#check @SingularityLab.MatrixODE.scalarPicone_identity
#print axioms SingularityLab.MatrixODE.scalarPicone_identity
#check @SingularityLab.MatrixODE.scalar_index_coercive
#print axioms SingularityLab.MatrixODE.scalar_index_coercive

#check @SingularityLab.MatrixODE.rotatingFixedPotential
#print axioms SingularityLab.MatrixODE.rotatingFixedPotential
#check @SingularityLab.MatrixODE.rotatingUnitVector
#print axioms SingularityLab.MatrixODE.rotatingUnitVector
#check @SingularityLab.MatrixODE.rotatingUnitVector_unit
#print axioms SingularityLab.MatrixODE.rotatingUnitVector_unit
#check @SingularityLab.MatrixODE.rotatingFixedPotential_eq
#print axioms SingularityLab.MatrixODE.rotatingFixedPotential_eq
#check @SingularityLab.MatrixODE.rotatingUnitVector_exhausts
#print axioms SingularityLab.MatrixODE.rotatingUnitVector_exhausts
#check @SingularityLab.MatrixODE.rotatingFixedPhase_coercive
#print axioms SingularityLab.MatrixODE.rotatingFixedPhase_coercive
#check @SingularityLab.MatrixODE.rotatingFixedUnit_coercive
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_coercive
#check @SingularityLab.MatrixODE.rotatingFixedUnit_nonneg
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_nonneg
#check @SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_coercive
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_coercive
#check @SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_nonneg
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_nonneg
#check @SingularityLab.MatrixODE.rotatingFixedUnit_integrable
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_integrable
#check @SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_pos
#print axioms SingularityLab.MatrixODE.rotatingFixedUnit_fullLine_pos

