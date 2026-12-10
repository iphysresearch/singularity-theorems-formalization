import SingularityLab.Geometry.SpacetimeHomothety
import SingularityLab.Geometry.RadialWarpSmoothHBridge
import SingularityLab.Geometry.G2FrameCompletion

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetime
open Set Filter Topology ContinuousLinearMap Matrix MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]
variable (S : LorentzSpacetime E X) {c q : ℝ} (hc : 0<c) (hq : 0<q)

theorem homothety_c2Geodesic_iff (γ : ℝ → X) (D : Set ℝ) :
    (S.homothety c q hc hq).toC2.IsSpacetimeGeodesic γ D ↔
      S.toC2.IsSpacetimeGeodesic γ D :=
  ((S.homothety c q hc hq).toC2_isSpacetimeGeodesic_iff γ D).trans
    ((homothety_isSpacetimeGeodesic_iff S hc hq).trans
      (S.toC2_isSpacetimeGeodesic_iff γ D).symm)

theorem homothety_c2ConeAt_iff (x : X) (v : E) :
    (S.homothety c q hc hq).toC2.C2ConeAt x v ↔ S.toC2.C2ConeAt x v :=
  homothety_CCone_iff S hc hq x v

theorem homothety_c2TimelikeAt_iff (x : X) (v : E) :
    (S.homothety c q hc hq).toC2.C2TimelikeAt x v ↔ S.toC2.C2TimelikeAt x v :=
  homothety_TCone_iff S hc hq x v

theorem homothety_c2gA (γ : ℝ → X) (V W : ℝ → E) (t : ℝ) :
    (S.homothety c q hc hq).toC2.gA γ V W t=c*S.toC2.gA γ V W t := rfl

theorem homothety_c2gA_smul (γ : ℝ → X) (V W : ℝ → E) (a b t : ℝ) :
    (S.homothety c q hc hq).toC2.gA γ (fun s => a • V s) (fun s => b • W s) t =
      (c * a * b) * S.toC2.gA γ V W t := by
  rw [homothety_c2gA]
  simp only [LorentzSpacetimeC2.gA,map_smul,_root_.smul_apply,smul_eq_mul]
  ring

theorem homothety_c2gA_smul_right (γ : ℝ → X) (V W : ℝ → E) (b t : ℝ) :
    (S.homothety c q hc hq).toC2.gA γ V (fun s => b • W s) t =
      (c * b) * S.toC2.gA γ V W t := by
  simpa only [one_smul,mul_one] using homothety_c2gA_smul S hc hq γ V W 1 b t

theorem homothety_c2covDA (γ : ℝ → X) (V : ℝ → E) (t : ℝ) :
    (S.homothety c q hc hq).toC2.covDA γ V t=S.toC2.covDA γ V t := by
  change ((S.met (γ t)).homothety c hc).covD
    (fun s => chartAt E (γ t) (γ s)) (rep (chartAt E (γ t)) γ V) t =
      (S.met (γ t)).covD (fun s => chartAt E (γ t) (γ s))
        (rep (chartAt E (γ t)) γ V) t
  exact (S.met (γ t)).homothety_covD hc (S.met_mem_U (γ t))

theorem homothety_c2riemA (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ) :
    (S.homothety c q hc hq).toC2.riemA γ U V W t=S.toC2.riemA γ U V W t := by
  change ((S.met (γ t)).homothety c hc).riem
    (chartAt E (γ t) (γ t)) (U t) (V t) (W t) = _
  exact (S.met (γ t)).homothety_riem hc (S.met_mem_U (γ t)) (U t) (V t) (W t)

theorem homothety_c2ricA (γ : ℝ → X) (t : ℝ) :
    (S.homothety c q hc hq).toC2.ricA γ t=S.toC2.ricA γ t := by
  change ((S.met (γ t)).homothety c hc).ricci
    (chartAt E (γ t) (γ t)) (vel γ t) (vel γ t) = _
  exact (S.met (γ t)).homothety_ricci hc (S.met_mem_U (γ t)) (vel γ t) (vel γ t)

theorem homothety_c2ParallelAlong_iff (γ : ℝ → X) (V : ℝ → E) (D : Set ℝ) :
    (S.homothety c q hc hq).toC2.IsParallelAlong γ V D ↔
      S.toC2.IsParallelAlong γ V D := by
  simp only [LorentzSpacetimeC2.IsParallelAlong,LorentzSpacetimeC2.ParallelAt,
    homothety_c2covDA]

theorem homothety_c2Parallel_smul {γ : ℝ → X} {V : ℝ → E} {D : Set ℝ}
    (hV : S.toC2.IsParallelAlong γ V D) (a : ℝ) :
    (S.homothety c q hc hq).toC2.IsParallelAlong γ (fun s => a • V s) D :=
  (homothety_c2ParallelAlong_iff S hc hq γ _ D).mpr
    (LorentzSpacetimeC2.IsParallelAlong.smul S.toC2 a hV)

theorem homothety_c2gA_zero (γ : ℝ → X) (V W : ℝ → E) (t : ℝ)
    (hz : S.toC2.gA γ V W t = 0) :
    (S.homothety c q hc hq).toC2.gA γ V W t = 0 := by
  rw [homothety_c2gA,hz,mul_zero]

theorem homothety_c2gA_smul_zero (γ : ℝ → X) (V W : ℝ → E) (a b t : ℝ)
    (hz : S.toC2.gA γ V W t = 0) :
    (S.homothety c q hc hq).toC2.gA γ (fun s => a • V s) (fun s => b • W s) t = 0 := by
  rw [homothety_c2gA_smul,hz,mul_zero]

theorem homothety_c2gA_smul_right_zero (γ : ℝ → X) (V W : ℝ → E) (b t : ℝ)
    (hz : S.toC2.gA γ V W t = 0) :
    (S.homothety c q hc hq).toC2.gA γ V (fun s => b • W s) t = 0 := by
  rw [homothety_c2gA_smul_right,hz,mul_zero]

variable {scale : ℝ} (hscale : 0<scale)

theorem homothety_square_cross (γ : ℝ → X) (V W : ℝ → E) (t : ℝ)
    (hz : S.toC2.gA γ V W t = -1) :
    (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.gA
      γ V (fun s => (scale⁻¹)^2 • W s) t = -1 := by
  rw [homothety_c2gA_smul_right,hz]
  field_simp [hscale.ne']

theorem homothety_square_orthonormal {d : ℕ} (γ : ℝ → X) (e : Fin d → ℝ → E)
    (t : ℝ) (i j : Fin d)
    (hz : S.toC2.gA γ (e i) (e j) t = if i = j then 1 else 0) :
    (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.gA
      γ (fun s => scale⁻¹ • e i s) (fun s => scale⁻¹ • e j s) t =
        if i = j then 1 else 0 := by
  rw [homothety_c2gA_smul,hz]
  split_ifs <;> field_simp [hscale.ne']

theorem homothety_square_nullFrame {γ : ℝ → X} {D : Set ℝ}
    {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.toC2.IsNullFrameAlong γ l e D) :
    (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.IsNullFrameAlong
      γ (fun s => (scale⁻¹)^2 • l s) (fun i s => scale⁻¹ • e i s) D := by
  refine ⟨(homothety_c2Geodesic_iff S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) γ D).mpr hF.geod,
    homothety_c2Parallel_smul S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) hF.parallel_l _,
    fun i => homothety_c2Parallel_smul S (sq_pos_of_pos hscale) (inv_pos.mpr hscale) (hF.parallel i) _,
    ?_,?_,?_,?_,?_,?_⟩
  · exact fun t ht => homothety_c2gA_zero S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
      γ _ _ t (hF.null t ht)
  · exact fun t ht => homothety_c2gA_smul_zero S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
      γ l l _ _ t (hF.null_l t ht)
  · exact fun t ht => homothety_square_cross S hscale γ _ l t (hF.cross t ht)
  · exact fun t ht i => homothety_c2gA_smul_right_zero S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
      γ _ (e i) _ t (hF.perp_k t ht i)
  · exact fun t ht i => homothety_c2gA_smul_zero S (sq_pos_of_pos hscale) (inv_pos.mpr hscale)
      γ l (e i) _ _ t (hF.perp_l t ht i)
  · exact fun t ht i j => homothety_square_orthonormal S hscale γ e t i j (hF.orthonormal t ht i j)

/-- The SAME curve and affine parameter, with true scale⁻¹-normalized screens.
Metric scale² and the two screen factors cancel; actual Riemann is unchanged. -/
theorem homothety_square_tidalA (γ : ℝ → X) {d : ℕ} (e : Fin d → ℝ → E) (t : ℝ) :
    (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2.tidalA
      γ (fun i s => scale⁻¹ • e i s) t = S.toC2.tidalA γ e t := by
  ext i j
  change (scale^2)*(S.met (γ t)).g (chartAt E (γ t) (γ t)) (scale⁻¹ • e i t)
    (((S.met (γ t)).homothety (scale^2) (sq_pos_of_pos hscale)).riem
      (chartAt E (γ t) (γ t)) (scale⁻¹ • e j t) (vel γ t) (vel γ t)) = _
  rw [LorentzMetric.homothety_riem _ (sq_pos_of_pos hscale) (S.met_mem_U (γ t)),
    LorentzMetric.riem_smul_left]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  change (scale^2)*(scale⁻¹*(scale⁻¹*S.toC2.tidalA γ e t i j)) =
    S.toC2.tidalA γ e t i j
  field_simp [hscale.ne']

theorem homothety_square_NegSixNull {γ : ℝ → X} {χ : ℝ → ℝ} {ω : ℝ}
    (hN : G3WholeLine.NegSixNull S.toC2 χ ω γ) :
    G3WholeLine.NegSixNull
      (S.homothety (scale^2) (scale⁻¹) (sq_pos_of_pos hscale) (inv_pos.mpr hscale)).toC2 χ ω γ := by
  obtain ⟨l,e,a,b,hF,hab,v,hv⟩ := hN
  refine ⟨(fun s => (scale⁻¹)^2 • l s),(fun i s => scale⁻¹ • e i s),a,b,
    homothety_square_nullFrame S hscale hF,hab,v,?_⟩
  have hK := funext (homothety_square_tidalA S hscale γ e)
  rw [hK]
  exact hv

end SingularityLab.Geometry.LorentzSpacetime
