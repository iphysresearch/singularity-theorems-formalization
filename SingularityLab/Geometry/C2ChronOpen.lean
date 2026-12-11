import SingularityLab.Geometry.C2CausalRelations

/-!
# Openness of actual C² chronology

For an arbitrary `LorentzSpacetimeC2`, chronology defined by finite piecewise future timelike
C¹ curves is open in both endpoints. Here C² describes the metric regularity. A short end
segment lies in a local comparison chart;
strict log-cone inequalities persist under endpoint perturbations. Transitivity joins that
local connection to the retained part of the original curve.

No smooth source space-time or global causal bridge is assumed. This module does not prove
mixed push-up, limit curves or the complete Hawking–Penrose theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Strict local log-cone membership persists when both endpoints vary. -/
theorem logRelT_eventually_joint {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}
    (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {x y : X} (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hxy : S.logRelT e he Φ x y) :
    ∀ᶠ q : X × X in 𝓝 (x,y), S.logRelT e he Φ q.1 q.2 := by
  have hex : ContinuousAt e x := e.continuousAt hx.1
  have hey : ContinuousAt e y := e.continuousAt hy.1
  have hfirst : ContinuousAt (fun q : X × X => e q.1) (x,y) := hex.comp continuousAt_fst
  have hsecond : ContinuousAt (fun q : X × X => e q.2) (x,y) := hey.comp continuousAt_snd
  have hlog : ContinuousAt (fun q : X × X => Φ (e q.1) (e q.2)) (x,y) :=
    (contDiffAt_log hL hx.2 hy.2).continuousAt.comp
      (f := fun q : X × X => (e q.1,e q.2)) (x := (x,y)) (hfirst.prodMk hsecond)
  have hxt : e x ∈ e.target := hD.1 (ball_r_sub hL hx.2)
  have hxU : e x ∈ (S.metric e he).U := by rw [S.domain]; exact hxt
  have hg : ContinuousAt (fun q : X × X => (S.metric e he).g (e q.1)) (x,y) :=
    ((S.metric e he).contDiffAt_g hxU).continuousAt.comp
      (f := fun q : X × X => e q.1) (x := (x,y)) hfirst
  have hT : ContinuousAt (fun q : X × X => S.timeField e he (e q.1)) (x,y) :=
    ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds hxt)).comp
      (f := fun q : X × X => e q.1) (x := (x,y)) hfirst
  have hneg : ∀ᶠ q : X × X in 𝓝 (x,y),
      (S.metric e he).g (e q.1) (Φ (e q.1) (e q.2)) (Φ (e q.1) (e q.2)) < 0 :=
    ((hg.clm_apply hlog).clm_apply hlog).eventually (gt_mem_nhds hxy.1)
  have hfut : ∀ᶠ q : X × X in 𝓝 (x,y),
      (S.metric e he).g (e q.1) (S.timeField e he (e q.1)) (Φ (e q.1) (e q.2)) < 0 :=
    ((hg.clm_apply hT).clm_apply hlog).eventually (gt_mem_nhds hxy.2)
  exact hneg.and hfut

theorem logRelT_eventually_right {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}
    (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {x y : X} (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hxy : S.logRelT e he Φ x y) :
    ∀ᶠ z in 𝓝 y, S.logRelT e he Φ x z := by
  have hp : Tendsto (fun z : X => (x,z)) (𝓝 y) (𝓝 (x,y)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  exact hp.eventually (logRelT_eventually_joint hD hL hx hy hxy)

theorem logRelT_eventually_left {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
    {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}
    (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    {x y : X} (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hxy : S.logRelT e he Φ x y) :
    ∀ᶠ z in 𝓝 x, S.logRelT e he Φ z y := by
  have hp : Tendsto (fun z : X => (z,y)) (𝓝 x) (𝓝 (x,y)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  exact hp.eventually (logRelT_eventually_joint hD hL hx hy hxy)

/-- The endpoint of a finite piecewise timelike connection can be perturbed. -/
theorem C2Chron.eventually_right {x y : X} (hxy : S.C2Chron x y) :
    ∀ᶠ z in 𝓝 y, S.C2Chron x z := by
  rcases hxy with ⟨c,a,b,hc,rfl,rfl,_⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  let e := chartAt E (c b)
  have he : e ∈ atlas E X := chart_mem_atlas E (c b)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c b))
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hcontb := hc.continuousOn b ⟨hab.le,le_rfl⟩
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hcontb.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let s := max ((a+b)/2) (b-δ/2)
  have has : a < s := lt_of_lt_of_le (by linarith : a < (a+b)/2) (le_max_left _ _)
  have hsb : s < b := max_lt (by linarith) (by linarith)
  have hseg : ∀ t ∈ Icc s b, c t ∈ chartBallSet e (e (c b)) ri := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨has.le.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right ((a+b)/2) (b-δ/2)]
  have hsU := hseg s ⟨le_rfl,hsb.le⟩
  have htail : S.ChronIn (chartBallSet e (e (c b)) ro) (c s) (c b) :=
    ⟨c,s,b,hc.restrict has.le hsb le_rfl,rfl,rfl,fun t ht => hUR (hseg t ht)⟩
  have hrel := ((hconn (c s) hsU (c b) hpU).1).2 htail
  have hev := logRelT_eventually_right hD hL (hUR hsU) (hUR hpU) hrel
  have hprefix : S.C2Chron (c a) (c s) :=
    ⟨c,a,s,hc.restrict le_rfl has hsb.le,rfl,rfl,fun _ _ => mem_univ _⟩
  filter_upwards [hev,hUO.mem_nhds hpU] with z hz hzu
  have hzlocal := ((hconn (c s) hsU z hzu).1).1 hz
  rcases hzlocal with ⟨d,u,v,hd,hdu,hdv,_⟩
  exact hprefix.trans ⟨d,u,v,hd,hdu,hdv,fun _ _ => mem_univ _⟩

/-- The initial point of a finite piecewise timelike connection can be perturbed. -/
theorem C2Chron.eventually_left {x y : X} (hxy : S.C2Chron x y) :
    ∀ᶠ z in 𝓝 x, S.C2Chron z y := by
  rcases hxy with ⟨c,a,b,hc,rfl,rfl,_⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  let e := chartAt E (c a)
  have he : e ∈ atlas E X := chart_mem_atlas E (c a)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c a))
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hconta := hc.continuousOn a ⟨le_rfl,hab.le⟩
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hconta.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let s := min ((a+b)/2) (a+δ/2)
  have has : a < s := lt_min (by linarith) (by linarith)
  have hsb : s < b := lt_of_le_of_lt (min_le_left _ _) (by linarith : (a+b)/2 < b)
  have hseg : ∀ t ∈ Icc a s, c t ∈ chartBallSet e (e (c a)) ri := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨ht.1,ht.2.trans hsb.le⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,min_le_right ((a+b)/2) (a+δ/2)]
  have hsU := hseg s ⟨has.le,le_rfl⟩
  have hhead : S.ChronIn (chartBallSet e (e (c a)) ro) (c a) (c s) :=
    ⟨c,a,s,hc.restrict le_rfl has hsb.le,rfl,rfl,fun t ht => hUR (hseg t ht)⟩
  have hrel := ((hconn (c a) hpU (c s) hsU).1).2 hhead
  have hev := logRelT_eventually_left hD hL (hUR hpU) (hUR hsU) hrel
  have hsuffix : S.C2Chron (c s) (c b) :=
    ⟨c,s,b,hc.restrict has.le hsb le_rfl,rfl,rfl,fun _ _ => mem_univ _⟩
  filter_upwards [hev,hUO.mem_nhds hpU] with z hz hzu
  have hzlocal := ((hconn z hzu (c s) hsU).1).1 hz
  rcases hzlocal with ⟨d,u,v,hd,hdu,hdv,_⟩
  have hzglobal : S.C2Chron z (c s) := ⟨d,u,v,hd,hdu,hdv,fun _ _ => mem_univ _⟩
  exact hzglobal.trans hsuffix

/-- Chronology of actual C² curves is stable under simultaneous endpoint perturbations. -/
theorem c2_chron_open {x y : X} (hxy : S.C2Chron x y) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ x' ∈ U, ∀ y' ∈ V, S.C2Chron x' y' := by
  rcases hxy with ⟨c,a,b,hc,hca,hcb,_⟩
  have hab : a < b := hc.lt (fun _ _ _ hσ => hσ.1)
  let m := (a+b)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hleft : S.C2Chron x (c m) :=
    ⟨c,a,m,hc.restrict le_rfl ham hmb.le,hca,rfl,fun _ _ => mem_univ _⟩
  have hright : S.C2Chron (c m) y :=
    ⟨c,m,b,hc.restrict ham.le hmb le_rfl,rfl,hcb,fun _ _ => mem_univ _⟩
  let U := {x' | S.C2Chron x' (c m)}
  let V := {y' | S.C2Chron (c m) y'}
  refine ⟨U,hleft.eventually_left,V,hright.eventually_right,?_⟩
  intro x' hx' y' hy'
  exact hx'.trans hy'

theorem isOpen_c2ChronFuture (x : X) : IsOpen {y | S.C2Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  exact hy.eventually_right

theorem isOpen_c2ChronPast (y : X) : IsOpen {x | S.C2Chron x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact hx.eventually_left

theorem isOpen_c2Chron : IsOpen {q : X × X | S.C2Chron q.1 q.2} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨U,hU,V,hV,hUV⟩ := c2_chron_open hq
  apply mem_nhds_prod_iff.2
  exact ⟨U,hU,V,hV,fun _ h => hUV _ h.1 _ h.2⟩
end LorentzSpacetimeC2
end SingularityLab.Geometry
