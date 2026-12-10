import SingularityLab

set_option autoImplicit false
open SingularityLab.Geometry

-- Actual constructed head/radial cells on one flattened atlas list.
-- The intrinsic specified-endpoint repaired Chron theorem and HP core remain open.
#check c2ThreeBlockTime_endpoints
#check c2ThreeBlockTime_strict_cells
#check c2ThreeBlockChart_actual_sources
#check c2ThreeBlockRaw_junctions
#check c2ThreeBlockRaw_central_cells
#check c2ThreeBlockRaw_first_last
#check c2_actual_head_radial_junction_data
#check c2_chartCorr_central_future_pair
#check c2_surface_head_first_zero
#check c2_radial_cell_construction
#check c2_head_cell_construction

example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms c2ThreeBlockTime_endpoints
#print axioms c2ThreeBlockTime_strict_cells
#print axioms c2ThreeBlockChart_actual_sources
#print axioms c2ThreeBlockRaw_junctions
#print axioms c2ThreeBlockRaw_central_cells
#print axioms c2ThreeBlockRaw_first_last
#print axioms c2_actual_head_radial_junction_data
#print axioms c2_chartCorr_central_future_pair
#print axioms c2_surface_head_first_zero
#print axioms c2_radial_cell_construction
#print axioms c2_head_cell_construction
