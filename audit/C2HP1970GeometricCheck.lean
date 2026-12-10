import SingularityLab
set_option autoImplicit false
open SingularityLab.Geometry SingularityLab.Geometry.LorentzSpacetimeC2

-- Literal actual cone variation, Gram area, expansion, first-caustic and
-- already-conjugate cases, all original directions, all frames and atlas charts.
-- The complete actual geometric initial condition is consumed without an
-- external global core or a supplied Jacobi field. Final V remains separate.
#check c2PointConeDirection
#check c2PointConeAngularJ_jacobi
#check exists_c2PointConeFrame
#check C2PointConeFrame.direction_null
#check C2PointConeFrame.direction_cone_eventually
#check C2PointConeFrame.coneGram_eq
#check C2PointConeFrame.coneArea_eq_abs_det
#check C2PointConeFrame.hasDerivAt_log_coneArea
#check C2PointConeFrame.tendsto_coneArea_div_sq
#check C2PointConeFrame.tendsto_mul_coneTheta
#check C2PointConeFrame.exists_vertex_divergence
#check C2PointConeFrame.coneMatA_det_eq_zero_iff
#check C2PointConeFrame.areaReconvergingWith_of_zero
#check c2PointConeAreaReconvergingDir_iff_reconvergingAt
#check c2PastConeAreaReconvergence_iff
#check C2PointConeFrame.past_direction_eventually
#check C2PastConeAreaReconvergence.hp_finite_affine_endpoint
#check C2PointConeFrame.coneJ_frame_change
#check C2PointConeFrame.frameMatrix_orth
#check C2PointConeFrame.coneArea_frame_indep
#check C2PointConeFrame.coneTheta_frame_indep
#check c2PointConeAreaReconvergingDir_iff_forall
#check c2PastConeAreaReconvergenceAllFrames_iff_reconverging
#check trD_c2PointConeDirection
#check c2PointConeFamily_chart_data
#check c2PointConeAngularSlice_curveDiffAt
#check rep_c2PointConeAngularJ_chart
#check c2PointConeGram_chart
#check c2HP1970AreaInitial_iff
#check c2_hp1970_geometric_ricci

#print C2PointConeAreaReconvergingWith
#print C2PastConeAreaReconvergenceAllFrames
#print C2HP1970AreaInitial

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

example : S.C2HP1970CausalCoreStatement := c2_hp1970_causalCore
example : S.C2HP1970RicciStatement := c2_hp1970_ricci
example (hdim : Module.finrank ℝ E = 4) :
    S.C2HP1970AreaInitial ↔ S.C2HP1970Initial := c2HP1970AreaInitial_iff hdim

example (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hinit : S.C2HP1970AreaInitial) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_geometric_ricci hconn hdim hchr hRic hgen hinit
end
example : P07PlusSpec.P07PlusGoalWitness := BounceWindow.actual_goalWitness

#print axioms c2PointConeAngularJ_jacobi
#print axioms exists_c2PointConeFrame
#print axioms C2PointConeFrame.direction_null
#print axioms C2PointConeFrame.direction_cone_eventually
#print axioms C2PointConeFrame.coneGram_eq
#print axioms C2PointConeFrame.coneArea_eq_abs_det
#print axioms C2PointConeFrame.hasDerivAt_log_coneArea
#print axioms C2PointConeFrame.tendsto_coneArea_div_sq
#print axioms C2PointConeFrame.tendsto_mul_coneTheta
#print axioms C2PointConeFrame.exists_vertex_divergence
#print axioms C2PointConeFrame.coneMatA_det_eq_zero_iff
#print axioms C2PointConeFrame.areaReconvergingWith_of_zero
#print axioms c2PointConeAreaReconvergingDir_iff_reconvergingAt
#print axioms c2PastConeAreaReconvergence_iff
#print axioms C2PointConeFrame.past_direction_eventually
#print axioms C2PastConeAreaReconvergence.hp_finite_affine_endpoint
#print axioms C2PointConeFrame.coneJ_frame_change
#print axioms C2PointConeFrame.frameMatrix_orth
#print axioms C2PointConeFrame.coneArea_frame_indep
#print axioms C2PointConeFrame.coneTheta_frame_indep
#print axioms c2PointConeAreaReconvergingDir_iff_forall
#print axioms c2PastConeAreaReconvergenceAllFrames_iff_reconverging
#print axioms trD_c2PointConeDirection
#print axioms c2PointConeFamily_chart_data
#print axioms c2PointConeAngularSlice_curveDiffAt
#print axioms rep_c2PointConeAngularJ_chart
#print axioms c2PointConeGram_chart
#print axioms c2HP1970AreaInitial_iff
#print axioms c2_hp1970_geometric_ricci
