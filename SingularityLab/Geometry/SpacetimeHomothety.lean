import SingularityLab.Geometry.MetricHomothety

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetime
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]

/-- Both constants are globally fixed BEFORE chart and curve quantifiers.
The atlas/carrier is literally unchanged. c multiplies g; q multiplies T. -/
noncomputable def homothety (S : LorentzSpacetime E X)
    (c q : ℝ) (hc : 0<c) (hq : 0<q) : LorentzSpacetime E X where
  metric e he := (S.metric e he).homothety c hc
  domain e he := S.domain e he
  compat e he e' he' y hy := by
    ext u v
    have hh := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B u v)
      (S.compat e he e' he' y hy)
    simpa only [LorentzMetric.homothety,LorentzMetric.ChartMap.pullForm_apply,
      smul_apply,smul_eq_mul] using congrArg (fun r : ℝ => c*r) hh
  timeField e he y := q • S.timeField e he y
  timeField_timelike e he y hy := by
    have hh := S.timeField_timelike e he y hy
    have hn := mul_neg_of_pos_of_neg (mul_pos hc (mul_pos hq hq)) hh
    simpa only [LorentzMetric.homothety,map_smul,smul_apply,smul_eq_mul,
      mul_assoc,mul_left_comm,mul_comm] using hn
  timeField_cont e he := (S.timeField_cont e he).const_smul q
  timeField_compat e he e' he' y hy := by
    have hh := S.timeField_compat e he e' he' y hy
    have hn := mul_neg_of_pos_of_neg (mul_pos hc (mul_pos hq hq)) hh
    simpa only [LorentzMetric.homothety,map_smul,smul_apply,smul_eq_mul,
      mul_assoc,mul_left_comm,mul_comm] using hn

variable (S : LorentzSpacetime E X) {c q : ℝ} (hc : 0<c) (hq : 0<q)

theorem homothety_met_g (x : X) (y : E) (v w : E) :
    ((S.homothety c q hc hq).met x).g y v w=c*(S.met x).g y v w := rfl

theorem homothety_timeAt (x : X) :
    (S.homothety c q hc hq).timeAt x=q • S.timeAt x := rfl

theorem homothety_gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) :
    (S.homothety c q hc hq).gA γ V W t=c*S.gA γ V W t := rfl

theorem homothety_isFutureVec_iff (x : X) (v : E) :
    (S.homothety c q hc hq).IsFutureVec x v ↔ S.IsFutureVec x v := by
  have he : ((S.homothety c q hc hq).met x).g (chartAt E x x)
      ((S.homothety c q hc hq).timeAt x) v =
      (c*q)*(S.met x).g (chartAt E x x) (S.timeAt x) v := by
    rw [homothety_met_g,homothety_timeAt]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  unfold IsFutureVec
  rw [he]
  simpa only [mul_neg_iff, mul_pos hc hq, not_lt_of_ge (mul_pos hc hq).le,
    true_and, false_and, or_false]

theorem homothety_TCone_iff (x : X) (v : E) :
    (S.homothety c q hc hq).TCone x v ↔ S.TCone x v := by
  simp only [TCone,homothety_met_g,homothety_isFutureVec_iff,
    mul_neg_iff,hc,not_lt_of_ge hc.le,true_and,false_and,or_false]

theorem homothety_CCone_iff (x : X) (v : E) :
    (S.homothety c q hc hq).CCone x v ↔ S.CCone x v := by
  simp only [CCone,homothety_met_g,homothety_isFutureVec_iff,
    mul_nonpos_iff,hc.le,not_le_of_gt hc,true_and,false_and,or_false]

/-- Same actual affine geodesic, same actual D. -/
theorem homothety_isSpacetimeGeodesic_iff {γ : ℝ → X} {D : Set ℝ} :
    (S.homothety c q hc hq).IsSpacetimeGeodesic γ D ↔
      S.IsSpacetimeGeodesic γ D := by
  constructor
  · rintro ⟨ho,hcD,hn,hlocal⟩
    refine ⟨ho,hcD,hn,?_⟩
    intro t ht
    obtain ⟨e,he,K,htK,hKD,hKe,hG⟩ := hlocal t ht
    exact ⟨e,he,K,htK,hKD,hKe,
      (LorentzMetric.homothety_isGeodesic_iff (S.metric e he) hc).mp hG⟩
  · rintro ⟨ho,hcD,hn,hlocal⟩
    refine ⟨ho,hcD,hn,?_⟩
    intro t ht
    obtain ⟨e,he,K,htK,hKD,hKe,hG⟩ := hlocal t ht
    exact ⟨e,he,K,htK,hKD,hKe,
      (LorentzMetric.homothety_isGeodesic_iff (S.metric e he) hc).mpr hG⟩

/-- Maximality quantifies over every extension in the same X, and the affine
domain remains the literal original D. No D=univ assumption occurs. -/
theorem homothety_isMaximalSpacetimeGeodesic_iff {γ : ℝ → X} {D : Set ℝ} :
    (S.homothety c q hc hq).IsMaximalSpacetimeGeodesic γ D ↔
      S.IsMaximalSpacetimeGeodesic γ D := by
  constructor
  · rintro ⟨hG,hmax⟩
    refine ⟨(homothety_isSpacetimeGeodesic_iff S hc hq).mp hG,?_⟩
    intro γ' D' hG' hDD' heq
    exact hmax γ' D' ((homothety_isSpacetimeGeodesic_iff S hc hq).mpr hG') hDD' heq
  · rintro ⟨hG,hmax⟩
    refine ⟨(homothety_isSpacetimeGeodesic_iff S hc hq).mpr hG,?_⟩
    intro γ' D' hG' hDD' heq
    exact hmax γ' D' ((homothety_isSpacetimeGeodesic_iff S hc hq).mp hG') hDD' heq

end SingularityLab.Geometry.LorentzSpacetime
