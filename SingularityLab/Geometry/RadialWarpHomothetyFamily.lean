import SingularityLab.Geometry.RadialWarpHomothetyObservable
import SingularityLab.Geometry.SpacetimeHomothetyGlobal
import SingularityLab.Geometry.SpacetimeHomothetyWholeLineMix
import SingularityLab.MatrixODE.PositiveScaleDensity

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.RadialWarp.G2Homothety
open Set MeasureTheory Matrix MatrixODE ControlProfile G3WholeLine LorentzSpacetimeC2
open ControlledTube
open Minkowski (E4)

attribute [local instance] Gate.gateCarrier_nonempty

theorem metricScale_square (p : ℝ) : metricScale p=(lengthScale p)^2 := by
  unfold metricScale lengthScale
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

theorem timeScale_inverse (p : ℝ) : timeScale p=(lengthScale p)⁻¹ := by
  exact Real.exp_neg p

theorem spacetime_eq_square (p : ℝ) :
    spacetime p=G2Strict.spacetime.homothety ((lengthScale p)^2) ((lengthScale p)⁻¹)
      (sq_pos_of_pos (lengthScale_pos p)) (inv_pos.mpr (lengthScale_pos p)) := by
  simp only [spacetime,metricScale_square,timeScale_inverse]

theorem carrier_connected (_p : ℝ) : ConnectedSpace Carrier := G2Strict.carrier_connected
theorem carrier_nonempty (_p : ℝ) : Nonempty Carrier := G2Strict.carrier_nonempty

noncomputable def embeddedInitial (p : ℝ) :
    (spacetime p).toC2.C2EmbeddedCompactSpacelikeHypersurface :=
  G2Strict.spacetime.homothety_embeddedCompactHypersurface
    (metricScale_pos p) (timeScale_pos p) (Gate.gateEmbeddedUnitSlice G2Strict.radius)

noncomputable def initial (p : ℝ) : C2TidalHPInitial (spacetime p).toC2 :=
  .compactHypersurface (embeddedInitial p)

theorem same_initial_carrier (p : ℝ) : (embeddedInitial p).carrier=initialCarrier := rfl

theorem same_initial_smooth_compact_hypersurface (p : ℝ) :
    (spacetime p).IsCompactSpacelikeHypersurface initialCarrier :=
  G2Strict.spacetime.homothety_compactSpacelikeHypersurface
    (metricScale_pos p) (timeScale_pos p) G2Strict.same_initial_smooth_compact_hypersurface

theorem original_H (p : ℝ) : P07PlusSpec.HFixed (spacetime p) :=
  G2Strict.spacetime.homothety_HFixed_of_compact (metricScale_pos p) (timeScale_pos p)
    G2Strict.original_H.1 G2Strict.original_H.2.1
    G2Strict.same_initial_smooth_compact_hypersurface

theorem primary_chronological (p : ℝ) : (spacetime p).toC2.C2HPIsChronological :=
  G2Strict.spacetime.homothety_primaryChronological (metricScale_pos p) (timeScale_pos p)
    G2Strict.original_H.1

theorem all_maximal_HP_generic (p : ℝ) : (spacetime p).toC2.C2HPCausalGenericAntisym :=
  G2Strict.spacetime.homothety_allMaximalHPGeneric (metricScale_pos p) (timeScale_pos p)
    G2Strict.original_H.2.1

/-- Literal old cutoff/frequency, with the parameter fixed BEFORE all curves. -/
theorem wholeLineMix (p : ℝ) :
    WholeLineMix (spacetime p).toC2 G2Strict.cutoff G2Strict.frequency := by
  rw [spacetime_eq_square]
  exact G2Strict.spacetime.homothety_square_WholeLineMix (lengthScale_pos p) G2Strict.wholeLineMix

theorem curvature_N (p : ℝ) :
    C2TidalHPN (spacetime p).toC2 (initial p) G2Strict.cutoff G2Strict.frequency :=
  ⟨wholeLineMix p,trivial⟩

theorem actual_complete_timelike_family (p : ℝ) :
    P07PlusSpec.P07PlusNonemptyTimelike (spacetime p) := by
  obtain ⟨G,hG,hT⟩ := G2Strict.actual_complete_timelike_family
  refine ⟨G,?_,?_⟩
  · exact (LorentzSpacetime.homothety_isSpacetimeGeodesic_iff G2Strict.spacetime
      (metricScale_pos p) (timeScale_pos p)).mpr hG
  · intro t
    exact (LorentzSpacetime.homothety_TCone_iff G2Strict.spacetime
      (metricScale_pos p) (timeScale_pos p) (G t) (vel G t)).mpr (hT t)

/-- The prescribed UNIT timelike test family is genuinely nonempty. The
normalization uses the conserved actual speed on a complete affine line. -/
theorem actual_complete_unit_timelike_family (p : ℝ) :
    ∃ G : ℝ → Carrier, P07PlusSpec.IsCompleteTimelikeLine (spacetime p) G ∧
      ∀ s, (spacetime p).gA G (vel G) (vel G) s = -1 := by
  obtain ⟨G,hG,hT⟩ := actual_complete_timelike_family p
  let S := spacetime p
  let q : ℝ := S.gA G (vel G) (vel G) 0
  have hq : q < 0 := (hT 0).1
  let speed : ℝ := Real.sqrt (-q)
  have hs : 0 < speed := Real.sqrt_pos.mpr (by linarith)
  have hs2 : speed ^ 2 = -q := Real.sq_sqrt (by linarith)
  obtain ⟨hGa,hTa⟩ := S.timelike_comp_affine hG hT (inv_pos.mpr hs) 0
  refine ⟨(fun u => G (speed⁻¹*u+0)),⟨hGa,hTa⟩,?_⟩
  intro s
  have hc := hG.gA_vel_const S (mem_univ (speed⁻¹*s+0)) (mem_univ 0)
  change S.gA (fun u => G (speed⁻¹*u+0)) (vel fun u => G (speed⁻¹*u+0))
    (vel fun u => G (speed⁻¹*u+0)) s = -1
  simp only [LorentzSpacetime.gA] at hc ⊢
  rw [LorentzSpacetime.vel_comp_affine,map_smul,map_smul,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,hc]
  change speed⁻¹ * (speed⁻¹ * q) = -1
  field_simp [hs.ne']
  linarith

/-- A different binder from the incomplete G/D below. This actual test line
has the WHOLE affine domain ℝ in every member, and actual T-energy scale is kept. -/
noncomputable def negativeNullLine (p : ℝ) : ℝ → Carrier :=
  fun s => G2Strict.negativeNullLine (timeScale p*s)

noncomputable def negativeScreen (p : ℝ) : Fin 2 → ℝ → E4 :=
  fun i s => timeScale p •
    nullScreenField collarWarp collarWarp_contDiff warpLower i (timeScale p*s)

theorem negativeNullLine_c2_geodesic (p : ℝ) :
    (spacetime p).toC2.IsSpacetimeGeodesic (negativeNullLine p) univ := by
  have hbase := (G2Strict.spacetime.toC2_isSpacetimeGeodesic_iff
    G2Strict.negativeNullLine univ).mpr G2Strict.negativeNullLine_test.1
  have ha := hbase.comp_affine' (timeScale_pos p).ne' 0
  apply (LorentzSpacetime.homothety_c2Geodesic_iff G2Strict.spacetime
    (metricScale_pos p) (timeScale_pos p) (negativeNullLine p) univ).mpr
  unfold negativeNullLine
  simpa only [add_zero,preimage_univ] using ha

theorem negativeNullLine_test (p : ℝ) :
    P07PlusSpec.IsCompleteNullLine (spacetime p) (negativeNullLine p) := by
  refine ⟨((spacetime p).toC2_isSpacetimeGeodesic_iff _ _).mp
    (negativeNullLine_c2_geodesic p),?_,?_⟩
  · intro s
    apply (LorentzSpacetime.homothety_CCone_iff G2Strict.spacetime
      (metricScale_pos p) (timeScale_pos p) _ _).mpr
    have hh := LorentzSpacetime.CCone.smul G2Strict.spacetime (timeScale_pos p)
      (G2Strict.negativeNullLine_test.2.1 (timeScale p*s))
    unfold negativeNullLine
    rw [LorentzSpacetime.vel_comp_mul]
    exact hh
  · intro s
    have hh := G2Strict.negativeNullLine_test.2.2 (timeScale p*s)
    unfold spacetime
    rw [LorentzSpacetime.homothety_gA]
    unfold negativeNullLine
    simp only [LorentzSpacetime.gA,LorentzSpacetime.vel_comp_mul,
      add_zero,map_smul,_root_.smul_apply,smul_eq_mul]
    simp only [LorentzSpacetime.gA] at hh
    rw [hh]
    ring

theorem actual_complete_null_family (p : ℝ) :
    P07PlusSpec.P07PlusNonemptyNull (spacetime p) :=
  ⟨negativeNullLine p,negativeNullLine_test p⟩

theorem negativeNullLine_maximal (p : ℝ) :
    (spacetime p).IsMaximalSpacetimeGeodesic (negativeNullLine p) univ :=
  ((spacetime p).toC2_isMaximal_iff _ _).mp
    ((spacetime p).toC2.isMaximal_of_univ (negativeNullLine_c2_geodesic p))

theorem negativeNullLine_actual_Ricci (p : ℝ) (s : ℝ) :
    (spacetime p).ricA (negativeNullLine p) s=
      (timeScale p)^2*G2Strict.spacetime.ricA G2Strict.negativeNullLine (timeScale p*s) := by
  change (spacetime p).toC2.ricA (negativeNullLine p) s=_
  unfold spacetime
  rw [LorentzSpacetime.homothety_c2ricA]
  unfold negativeNullLine
  rw [← G2Strict.spacetime.toC2_ricA G2Strict.negativeNullLine (timeScale p*s)]
  simpa only [add_zero] using
    G2Strict.spacetime.toC2.ricA_comp_affine G2Strict.negativeNullLine (timeScale p) 0 s

theorem negativeNullLine_ricci_integrable (p : ℝ) :
    Integrable ((spacetime p).ricA (negativeNullLine p)) := by
  have he : (spacetime p).ricA (negativeNullLine p)=
      PositiveScaleDensity.density (G2Strict.spacetime.ricA G2Strict.negativeNullLine)
        (timeScale p) := funext (negativeNullLine_actual_Ricci p)
  rw [he]
  exact PositiveScaleDensity.density_integrable G2Strict.negativeNullLine_ricci_integrable
    (timeScale_pos p).ne'

theorem negativeNullLine_totalRicci_exact (p : ℝ) :
    (∫ s : ℝ,(spacetime p).ricA (negativeNullLine p) s)=
      timeScale p*(∫ s : ℝ,G2Strict.spacetime.ricA G2Strict.negativeNullLine s) := by
  have he : (spacetime p).ricA (negativeNullLine p)=
      PositiveScaleDensity.density (G2Strict.spacetime.ricA G2Strict.negativeNullLine)
        (timeScale p) := funext (negativeNullLine_actual_Ricci p)
  rw [he]
  exact PositiveScaleDensity.density_total _ (timeScale_pos p)

theorem negativeNullLine_totalRicci_negative (p : ℝ) :
    (∫ s : ℝ,(spacetime p).ricA (negativeNullLine p) s)<0 := by
  rw [negativeNullLine_totalRicci_exact]
  exact mul_neg_of_pos_of_neg (timeScale_pos p) G2Strict.negativeNullLine_totalRicci_negative

theorem negativeNullLine_actual_tidal (p : ℝ) (s : ℝ) :
    (spacetime p).toC2.tidalA (negativeNullLine p) (negativeScreen p) s=
      (timeScale p)^2 • G2Strict.spacetime.toC2.tidalA G2Strict.negativeNullLine
        (nullScreenField collarWarp collarWarp_contDiff warpLower) (timeScale p*s) := by
  rw [spacetime_eq_square]
  have he : negativeScreen p=(fun i s => (lengthScale p)⁻¹ •
      nullScreenField collarWarp collarWarp_contDiff warpLower i (timeScale p*s)) := by
    unfold negativeScreen
    simp only [timeScale_inverse]
  rw [he,LorentzSpacetime.homothety_square_tidalA G2Strict.spacetime (lengthScale_pos p)]
  unfold negativeNullLine
  simpa only [add_zero] using
    G2Strict.spacetime.toC2.tidalA_comp_affine G2Strict.negativeNullLine
      (nullScreenField collarWarp collarWarp_contDiff warpLower) (timeScale p) 0 s

def negativeWindowLeft (p : ℝ) : ℝ := 9/timeScale p
def negativeWindowRight (p : ℝ) : ℝ := (pulseLength+11)/timeScale p

theorem negativeWindow_lt (p : ℝ) : negativeWindowLeft p<negativeWindowRight p := by
  unfold negativeWindowLeft negativeWindowRight
  apply div_lt_div_of_pos_right _ (timeScale_pos p)
  have hL : 0<pulseLength := by unfold pulseLength; positivity
  linarith

theorem negativeNullLine_sixMatrix_exact (p : ℝ) :
    tidalSixMatrix ((spacetime p).toC2.tidalA (negativeNullLine p) (negativeScreen p))
      G2Strict.cutoff (negativeWindowLeft p) (negativeWindowRight p) G2Strict.frequency=
      timeScale p • tidalSixMatrix
        (G2Strict.spacetime.toC2.tidalA G2Strict.negativeNullLine
          (nullScreenField collarWarp collarWarp_contDiff warpLower))
        G2Strict.cutoff 9 (pulseLength+11) G2Strict.frequency := by
  rw [funext (negativeNullLine_actual_tidal p)]
  apply PositiveScaleDensity.density_sixMatrix _ _ (timeScale_pos p)
  have hL : 0<pulseLength := by unfold pulseLength; positivity
  linarith

theorem negativeNullLine_sixMatrix_negative (p : ℝ) :
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix ((spacetime p).toC2.tidalA (negativeNullLine p) (negativeScreen p))
        G2Strict.cutoff (negativeWindowLeft p) (negativeWindowRight p) G2Strict.frequency *ᵥ
        rotatingSixCoefficients)<0 := by
  rw [negativeNullLine_sixMatrix_exact]
  simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (timeScale_pos p) G2Strict.negativeNullLine_sixMatrix_negative

theorem negativeNullLine_actual_nullFrame (p : ℝ) :
    ∃ l : ℝ → E4,(spacetime p).toC2.IsNullFrameAlong
      (negativeNullLine p) l (negativeScreen p) univ := by
  letI : Nonempty (OpenMetric.Carrier (restrictedMetric (Gate.carrierSet G2Strict.radius)
      (Gate.isOpen_carrierSet G2Strict.radius) (Gate.carrierSet_subset_good G2Strict.radius))) :=
    G2Strict.carrier_nonempty
  have hbase : G2Strict.spacetime.toC2.IsNullFrameAlong G2Strict.negativeNullLine
      (nullCompanionField collarWarp collarWarp_contDiff warpLower)
      (nullScreenField collarWarp collarWarp_contDiff warpLower) univ :=
    restrictedNullLine_c2_nullFrame (Gate.carrierSet G2Strict.radius)
      (Gate.isOpen_carrierSet G2Strict.radius) (Gate.carrierSet_subset_good G2Strict.radius)
      (Gate.nullCoords_mem_carrierSet G2Strict.radius_pos)
  have ha := hbase.comp_affine' (timeScale_pos p).ne' 0
  have hh := LorentzSpacetime.homothety_square_nullFrame G2Strict.spacetime
    (lengthScale_pos p) ha
  rw [← spacetime_eq_square p] at hh
  refine ⟨(fun s => ((lengthScale p)⁻¹)^2 •
    ((timeScale p)⁻¹ • nullCompanionField collarWarp collarWarp_contDiff warpLower
      (timeScale p*s+0))),?_⟩
  unfold negativeNullLine negativeScreen
  simpa only [timeScale_inverse,add_zero,preimage_univ] using hh

/-- Re-run the actual general six-matrix Jacobi criterion on THIS member.
No old conjugacy conclusion or external focal witness is supplied. -/
theorem negativeNullLine_actual_conjugate_pair (p : ℝ) :
    ∃ t∈Ioc (negativeWindowLeft p) (negativeWindowRight p),
      (spacetime p).toC2.IsConjugateAlong (negativeNullLine p) univ (negativeWindowLeft p) t := by
  obtain ⟨l,hF⟩ := negativeNullLine_actual_nullFrame p
  exact LorentzSpacetimeC2.c2_null_pair_of_tidalSixMatrix_neg
    Minkowski.finrank_E4 hF (negativeWindow_lt p) (fun _ _ => mem_univ _)
    (tidalUnitRampCutoff_contDiff pulseLength) (tidalUnitRampCutoff_zero pulseLength)
    (tidalUnitRampCutoff_one pulseLength) G2Strict.frequency
    ⟨rotatingSixCoefficients,negativeNullLine_sixMatrix_negative p⟩

theorem not_NewFixed (p : ℝ) : ¬ P07PlusSpec.NewFixed (spacetime p) := by
  intro h
  have htest := negativeNullLine_test p
  have hh := h.2 (negativeNullLine p) htest.1 htest.2.1 htest.2.2
  have hp := (twoSidedHalfPlateauAverage_iff (negativeNullLine_ricci_integrable p)).mp hh 0
  have he := total_eq_pastPart_add_futurePart (negativeNullLine_ricci_integrable p) 0
  have hn : total ((spacetime p).ricA (negativeNullLine p))<0 := negativeNullLine_totalRicci_negative p
  rw [he] at hn
  linarith [hp.1,hp.2]

/-- Transparent conjunction. J is fixed first; each p has its OWN actual S/I.
The stronger estimates above happen to work for all real p. -/
theorem family_strict_instance (p : ℝ) (_hp : p∈parameterDomain) :
    P07PlusSpec.HFixed (spacetime p) ∧
    C2TidalHPN (spacetime p).toC2 (initial p) G2Strict.cutoff G2Strict.frequency ∧
    P07PlusSpec.P07PlusNonemptyTimelike (spacetime p) ∧
    P07PlusSpec.P07PlusNonemptyNull (spacetime p) ∧
    Integrable ((spacetime p).ricA (negativeNullLine p)) ∧
    (∫ s : ℝ,(spacetime p).ricA (negativeNullLine p) s)<0 ∧
    rotatingSixCoefficients ⬝ᵥ
      (tidalSixMatrix ((spacetime p).toC2.tidalA (negativeNullLine p) (negativeScreen p))
        G2Strict.cutoff (negativeWindowLeft p) (negativeWindowRight p) G2Strict.frequency *ᵥ
        rotatingSixCoefficients)<0 ∧
    (∃ t∈Ioc (negativeWindowLeft p) (negativeWindowRight p),
      (spacetime p).toC2.IsConjugateAlong (negativeNullLine p) univ (negativeWindowLeft p) t) ∧
    ¬ P07PlusSpec.NewFixed (spacetime p) :=
  ⟨original_H p,curvature_N p,actual_complete_timelike_family p,actual_complete_null_family p,
    negativeNullLine_ricci_integrable p,negativeNullLine_totalRicci_negative p,
    negativeNullLine_sixMatrix_negative p,negativeNullLine_actual_conjugate_pair p,not_NewFixed p⟩

/-- Actual use of the general frozen-N/p538-core theorem on arbitrary member.
The incomplete G/D is distinct from the complete negativeNullLine test binder.
The end is finite, untaken, upper OR lower; no D=ℝ is preset. -/
theorem finite_actual_affine_endpoint (p : ℝ) (_hp : p∈parameterDomain) :
    ∃ (G : ℝ → Carrier) (D : Set ℝ), (spacetime p).toC2.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,(spacetime p).toC2.C2ConeAt (G t) (vel (E:=E4) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  c2_tidalHP_finiteAffineEndpoint (initial p) G2Strict.carrier_connected
    (primary_chronological p) (all_maximal_HP_generic p)
    (tidalUnitRampCutoff_contDiff pulseLength) (tidalUnitRampCutoff_zero pulseLength)
    (tidalUnitRampCutoff_one pulseLength) (curvature_N p)

end SingularityLab.Geometry.RadialWarp.G2Homothety
