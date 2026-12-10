import SingularityLab
set_option autoImplicit false
set_option pp.fullNames true

-- MatrixODE/FiniteTidalMatrix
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

-- MatrixODE/TidalHarmonicTests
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

-- Geometry/C2FiniteTidalConjugate
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_conjugate_of_finiteTidalMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_conjugate_of_finiteTidalMatrix_neg
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_finiteTidalMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_finiteTidalMatrix_neg

-- Geometry/C2TidalSixCriterion
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
#check @SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg
#print axioms SingularityLab.Geometry.LorentzSpacetimeC2.c2_null_pair_of_prescribedTidalSixMatrix_neg

-- Existing actual-Riemann symmetry, trace and Jacobi sign used by the new path.
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_symm
#check @SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_trace_null
#check @SingularityLab.Geometry.LorentzSpacetimeC2.hasMDerivAt_jacobiMatA'_null
