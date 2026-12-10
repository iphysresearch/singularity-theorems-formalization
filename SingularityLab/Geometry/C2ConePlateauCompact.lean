import SingularityLab.Geometry.C2ConePlateauSource
import SingularityLab.Geometry.C2WholeLineMixCompact
import SingularityLab.Geometry.C2PointConeCompact
import SingularityLab.Geometry.C2HP1970PrimaryCurves

/-! Actual original-vertex post-conjugate exits, compact cone horismos and primary causal-core finite affine endpoints. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology SG31Spec SG40Spec MatrixODE G3WholeLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- ANY specified actual c after a proved source-0 conjugate point gives a real timelike connector. -/
theorem c2_chron_at_after_source_conjugate
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0:ℝ)∈D) (hC0 : S.C2ConeAt (G 0) (vel (E:=E) G 0))
    {b c : ℝ} (hb : 0<b) (hbc : b<c) (hcD : c∈D)
    (hcj : S.IsConjugateAlong G D 0 b) : S.C2Chron (G 0) (G c) := by
  have h0c : 0<c := hb.trans hbc
  have hsub : Icc (0:ℝ) c ⊆ D := hG.1.2.1.Icc_subset h0 hcD
  have hcc : S.CCPiece G 0 c :=
    hG.1.ccPiece_of_initial h0 hC0.1 hC0.2.1 hC0.2.2 h0c hsub
  exact c2Chron_of_conjugate_causal hG.1 hsub hcc le_rfl hbc hcj

/-- Chronology is a proved exclusion from the ACTUAL future causal boundary of the source. -/
theorem c2_notEFut_after_source_conjugate
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0:ℝ)∈D) (hC0 : S.C2ConeAt (G 0) (vel (E:=E) G 0))
    {b c : ℝ} (hb : 0<b) (hbc : b<c) (hcD : c∈D)
    (hcj : S.IsConjugateAlong G D 0 b) : G c ∉ S.C2EFut {G 0} := by
  intro hE
  exact hE.2 ⟨G 0,mem_singleton _,
    S.c2_chron_at_after_source_conjugate hG h0 hC0 hb hbc hcD hcj⟩

variable {S} [Fact (Module.finrank ℝ E = 4)]

/-- Every original future ray, with the SAME actual maxGeo and literal maxDom. -/
theorem C2FutureConeAreaReconvergenceAllFrames.chron_exit_plateau
    {p : X} (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget)
    {v : E} (hv : S.C2ConeAt p v) (hn : (S.met p).g (chartAt E p p) v v=0) :
    ∃ t : ℝ, 0<t ∧ t∈S.maxDom p v 0 ∧ S.C2Chron p (S.maxGeo p v 0 t) := by
  have ha : S.C2PointConeAreaReconvergingDir p v :=
    (c2PointConeAreaReconvergingDir_iff_forall (S:=S) hn hv.1).mpr (harea v hv hn)
  obtain ⟨b,hb,hbD,hcj⟩ := S.c2_pointConeArea_conjugate_of_plateau hcomplete hbudget hv ha
  obtain ⟨h0,hp,hvel,hm,_⟩ := S.maxGeo_spec p v 0
  have hc0 : S.C2ConeAt (S.maxGeo p v 0 0) (vel (E:=E) (S.maxGeo p v 0) 0) := by
    rw [hp,hvel]
    exact hv
  have hCD := hm.1.future_causal_of_initial h0 hc0.1 hc0.2.1 hc0.2.2
  have hD : S.maxDom p v 0=univ := hcomplete _ _ hm hCD
  have hcD : b+1∈S.maxDom p v 0 := by rw [hD]; exact mem_univ _
  have hc := S.c2_chron_at_after_source_conjugate hm h0 hc0 hb
    (show b<b+1 by linarith) hcD hcj
  refine ⟨b+1,by linarith,hcD,?_⟩
  simpa only [hp] using hc

/-- Every original tested past ray is future in revC2, retaining S's chosen -v curve/domain. -/
theorem C2PastConeAreaReconvergence.chron_exit_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergence p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    {v : E} (hv : S.C2ConeAt p v) (hn : (S.met p).g (chartAt E p p) v v=0) :
    ∃ t : ℝ, 0<t ∧ t∈S.maxDom p (-v) 0 ∧ S.C2Chron (S.maxGeo p (-v) 0 t) p := by
  obtain ⟨b,hb,hbD,hcj⟩ := C2PastConeAreaReconvergence.source_conjugate_of_plateau (S:=S) harea hcomplete hbudget v hv hn
  obtain ⟨h0,hp,hvel,hm,_⟩ := S.maxGeo_spec p (-v) 0
  have hmax : (revC2 S).IsMaximalSpacetimeGeodesic
      (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) := revC2_isMaximalSpacetimeGeodesic.mpr hm
  have hc0 : (revC2 S).C2ConeAt (S.maxGeo p (-v) 0 0)
      (vel (E:=E) (S.maxGeo p (-v) 0) 0) := by
    rw [hp,hvel]
    exact revC2_cone_neg hv
  have hCD := hmax.1.future_causal_of_initial h0 hc0.1 hc0.2.1 hc0.2.2
  have hD : S.maxDom p (-v) 0=univ := hcomplete.reverse_c2 _ _ hmax hCD
  have hcD : b+1∈S.maxDom p (-v) 0 := by rw [hD]; exact mem_univ _
  have hc := (revC2 S).c2_chron_at_after_source_conjugate hmax h0 hc0 hb
    (show b<b+1 by linarith) hcD ((S.conePlateau_rev_conjugate_iff).mpr hcj)
  rw [hp] at hc
  exact ⟨b+1,by linarith,hcD,revC2_chron.mp hc⟩

/-- The compactness consumer's revC2-chosen maxGeo is reached by actual IVP uniqueness. -/
theorem C2PastConeAreaReconvergence.rev_chron_exit_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergence p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    {k : E} (hk : (revC2 S).C2ConeAt p k)
    (hn : ((revC2 S).met p).g (chartAt E p p) k k=0) :
    ∃ t : ℝ, 0<t ∧ t∈(revC2 S).maxDom p k 0 ∧
      (revC2 S).C2Chron p ((revC2 S).maxGeo p k 0 t) := by
  have hv : S.C2ConeAt p (-k) := by
    simpa only [revC2_revC2] using revC2_cone_neg hk
  have hnv : (S.met p).g (chartAt E p p) (-k) (-k)=0 := by
    change (S.met p).g (chartAt E p p) k k=0 at hn
    simpa only [map_neg, _root_.neg_apply, neg_neg] using hn
  obtain ⟨t,ht,htD,hc⟩ := harea.chron_exit_plateau hcomplete hbudget hv hnv
  simp only [neg_neg] at htD hc
  obtain ⟨hD,heq⟩ := revC2_maxGeo_domain_eqOn (S:=S) p k 0
  refine ⟨t,ht,by rw [hD]; exact htD,?_⟩
  rw [heq htD]
  exact revC2_chron.mpr hc

/-- Curvature inputs produce actual per-ray exits before the old compact null-direction cover is used. -/
theorem C2FutureConeAreaReconvergenceAllFrames.isCompact_c2EFut_plateau
    {p : X} (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget) :
    IsCompact (S.C2EFut {p}) :=
  c2_isCompact_pointEFut_of_chron_exits hcomplete (fun _ hv hn => by
    obtain ⟨t,ht,_,hc⟩ := harea.chron_exit_plateau hcomplete hbudget hv hn
    exact ⟨t,ht.le,hc⟩)

/-- Every original past generator is consumed; actual finite-cover compactness is inherited by EPast. -/
theorem C2PastConeAreaReconvergenceAllFrames.isCompact_c2EPast_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergenceAllFrames p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : (revC2 S).C2FutureNullPlateauBudget) :
    IsCompact (S.C2EPast {p}) := by
  have hA : S.C2PastConeAreaReconvergence p :=
    (c2PastConeAreaReconvergenceAllFrames_iff p).mp harea
  have hE : IsCompact ((revC2 S).C2EFut {p}) :=
    c2_isCompact_pointEFut_of_chron_exits (S:=revC2 S) hcomplete.reverse_c2
      (fun k hk hn => by
        obtain ⟨t,ht,_,hc⟩ := hA.rev_chron_exit_plateau hcomplete hbudget hk hn
        exact ⟨t,ht.le,hc⟩)
  rwa [revC2_c2EFut] at hE

/-- Actual nonempty, closed, achronal source is the SAME singleton vertex. -/
theorem C2FutureConeAreaReconvergenceAllFrames.isFutureTrapped_plateau
    {p : X} (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) : S.C2HPIsFutureTrapped {p} := by
  apply (c2_hpIsFutureTrapped_iff (S:=S) {p}).mpr
  refine ⟨singleton_nonempty p,?_,isClosed_singleton,
    harea.isCompact_c2EFut_plateau hcomplete hbudget⟩
  intro x hx y hy
  have hx' : x=p := hx
  have hy' : y=p := hy
  subst x
  subst y
  exact (c2_hpIsChronological_iff.mp hchr) p

/-- Past orientation, same actual source, with the original primary curve class. -/
theorem C2PastConeAreaReconvergenceAllFrames.isPastTrapped_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergenceAllFrames p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    (hchr : S.C2HPIsChronological) : S.C2HPIsPastTrapped {p} := by
  apply (c2_hpIsPastTrapped_iff (S:=S) {p}).mpr
  refine ⟨singleton_nonempty p,?_,isClosed_singleton,
    harea.isCompact_c2EPast_plateau hcomplete hbudget⟩
  intro x hx y hy
  have hx' : x=p := hx
  have hy' : y=p := hy
  subst x
  subst y
  exact (c2_hpIsChronological_iff.mp hchr) p

/-- Original p538 primary causal core is ACTUALLY CALLED, with all-conjugacy derived from Mix. -/
theorem C2PastConeAreaReconvergenceAllFrames.notComplete_mix_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hchr : S.C2HPIsChronological)
    (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : (revC2 S).C2FutureNullPlateauBudget) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  have hcj := allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen
  exact c2_hp1970_causalCore_primaryCurves (S:=S) hconn
    (Fact.out : Module.finrank ℝ E=4) hchr hcj
    (Or.inr ⟨{p},harea.isPastTrapped_plateau hcomplete hbudget hchr⟩)

/-- Same final hypotheses give a real maximal G/D and a finite unattained upper OR lower endpoint. -/
theorem C2PastConeAreaReconvergenceAllFrames.finiteAffineEndpoint_mix_plateau
    {p : X} (harea : S.C2PastConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hchr : S.C2HPIsChronological)
    (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : (revC2 S).C2FutureNullPlateauBudget) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  c2_exists_incomplete_end (harea.notComplete_mix_plateau hconn hchr hgen hχ hχ0 hχ1 hmix hbudget)

/-- Separately public future-cone dual; the whole-line Mix and genericity stay on original S. -/
theorem C2FutureConeAreaReconvergenceAllFrames.notComplete_mix_plateau
    {p : X} (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hchr : S.C2HPIsChronological)
    (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget) :
    ¬ S.C2IsCausallyComplete := by
  intro hcomplete
  have hcj := allCausalGeodesicsConjugate_of_complete_mix S hχ hχ0 hχ1 hmix hcomplete hgen
  exact c2_hp1970_causalCore_primaryCurves (S:=S) hconn
    (Fact.out : Module.finrank ℝ E=4) hchr hcj
    (Or.inl ⟨{p},harea.isFutureTrapped_plateau hcomplete hbudget hchr⟩)

theorem C2FutureConeAreaReconvergenceAllFrames.finiteAffineEndpoint_mix_plateau
    {p : X} (harea : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hchr : S.C2HPIsChronological)
    (hgen : S.C2HPCausalGenericAntisym)
    {χ : ℝ→ℝ} {ω : ℝ} (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hχ0 : χ 0=0) (hχ1 : χ 1=0)
    (hmix : WholeLineMix S χ ω) (hbudget : S.C2FutureNullPlateauBudget) :
    ∃ (G : ℝ→X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t∈D,S.C2ConeAt (G t) (vel (E:=E) G t)) ∧ ∃ T : ℝ,
      (IsLUB D T ∧ ∀ t∈D,t<T) ∨ (IsGLB D T ∧ ∀ t∈D,T<t) :=
  c2_exists_incomplete_end (harea.notComplete_mix_plateau hconn hchr hgen hχ hχ0 hχ1 hmix hbudget)

end LorentzSpacetimeC2
end SingularityLab.Geometry
