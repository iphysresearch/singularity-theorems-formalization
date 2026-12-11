import SingularityLab.Geometry.RadialWarpHomothetyObservable
import SingularityLab.Geometry.SphereRawDifferential

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap

namespace FormAlg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {n : E} (hn : b n n=-1)
include hb hn

/-- Normality against the WHOLE actual timelike orthogonal plane gives a line. -/
theorem normal_eq_radial {v : E}
    (hv : ∀ w : E,b n w=0 → b v w=0) : v=(-b n v) • n := by
  let a : ℝ := -b n v
  let w : E := v-a • n
  have hnw : b n w=0 := by
    simp only [w,map_sub,map_smul,smul_eq_mul,hn]
    dsimp [a]
    ring
  have hvw : b v w=0 := hv w hnw
  have hww : b w w=0 := by
    change b (v-a • n) w=0
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
    rw [hvw,hnw]
    ring
  have hw : w=0 := by
    by_contra hne
    have hp := hb.pos_of_perp_timelike (by rw [hn]; norm_num) hnw hne
    linarith
  exact sub_eq_zero.mp hw

theorem future_unit_normal_unique {v : E}
    (hv : ∀ w : E,b n w=0 → b v w=0)
    (hunit : b v v=-1) (hfuture : b n v<0) : v=n := by
  have he := normal_eq_radial hb hn hv
  have ha : -b n v=1 := by
    rw [he] at hunit
    simp only [map_smul,smul_apply,smul_eq_mul,hn] at hunit
    nlinarith
  simpa only [ha,one_smul] using he

/-- An actual injective 3D tangent map perpendicular to n spans n-perp.
No undefined tangent, compactness or regularity hypothesis is introduced. -/
theorem future_unit_normal_unique_of_tangent
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : Module.finrank ℝ E=4) (hF : Module.finrank ℝ F=3)
    (D : F →L[ℝ] E) (hD : Function.Injective D)
    (hnD : ∀ w : F,b n (D w)=0) {v : E}
    (hvD : ∀ w : F,b v (D w)=0) (hunit : b v v=-1) (hfuture : b n v<0) : v=n := by
  let φ : E →ₗ[ℝ] ℝ := (b n).toLinearMap
  have hsurj : Function.Surjective φ := by
    intro r
    exact ⟨(-r) • n,by simp [φ,map_smul,smul_eq_mul,hn]⟩
  have hker : Module.finrank ℝ (LinearMap.ker φ)=3 := by
    have hh := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,hE] at hh
    omega
  have hrange : Module.finrank ℝ (LinearMap.range D.toLinearMap)=3 := by
    rw [LinearMap.finrank_range_of_inj hD,hF]
  have hle : LinearMap.range D.toLinearMap ≤ LinearMap.ker φ := by
    rintro w ⟨u,rfl⟩
    exact hnD u
  have heq : LinearMap.range D.toLinearMap=LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange.trans hker.symm)
  apply future_unit_normal_unique hb hn (hunit:=hunit) (hfuture:=hfuture)
  intro w hw
  have hwker : w∈LinearMap.ker φ := hw
  rw [← heq] at hwker
  obtain ⟨u,hu⟩ := hwker
  rw [← hu]
  exact hvD u

end FormAlg

namespace RadialWarp.G2Homothety
open SphereChart ControlledTube
open Minkowski (E4)
attribute [local instance] G2Strict.carrier_nonempty

/-- Actual graph tangent map, identified with the actual carrier point. -/
theorem normal_rawGraph_perp (p : ℝ) (x : Carrier) (hx : x∈initialCarrier)
    (j : Fin 4) {q : ℝ} (hq : q^2=1) {u : E3} (hu : u∈SphereChart.D)
    (hxu : rawGraph j q u=(x:E4)) (w : E3) :
    ((spacetime p).met x).g (chartAt E4 x x) (normal p x)
      (fderiv ℝ (rawGraph j q) u w)=0 := by
  let xb : OpenMetric.Carrier ControlledTube.metric :=
    ⟨(x:E4),(Gate.carrierSet_subset_good G2Strict.radius x.property).1⟩
  have hxdom : (x:E4)∈RadialWarp.domain :=
    (Gate.carrierSet_subset_good G2Strict.radius x.property).1
  have ht := rawGraph_radialU_fderiv_eq_zero j hq hu w
  rw [hxu] at ht
  change metricScale p*ControlledTube.metric.g x.val
    (timeScale p • x.val) (fderiv ℝ (rawGraph j q) u w)=0
  have he : ControlledTube.metric.g x.val = collarMetric.g x.val :=
    (ControlledTube.metric_unitSlice_germ (x:=xb) hx).self_of_nhds
  rw [he]
  simp only [map_smul,smul_apply,smul_eq_mul]
  have hrad := g_radial_left collarWarp (x:E4) hxdom
    (fderiv ℝ (rawGraph j q) u w)
  change g collarWarp (x:E4) (x:E4) (fderiv ℝ (rawGraph j q) u w)=
    -radialU (x:E4) (fderiv ℝ (rawGraph j q) u w) at hrad
  change metricScale p * (timeScale p *
    g collarWarp x.val x.val (fderiv ℝ (rawGraph j q) u w)) = 0
  change g collarWarp x.val x.val (fderiv ℝ (rawGraph j q) u w) =
    -radialU x.val (fderiv ℝ (rawGraph j q) u w) at hrad
  change radialU x.val (fderiv ℝ (rawGraph j q) u w) = 0 at ht
  rw [hrad,ht]
  ring

theorem normal_future (p : ℝ) (x : Carrier) (hx : x∈initialCarrier) :
    (spacetime p).IsFutureVec x (normal p x) := by
  change ((spacetime p).met x).g (chartAt E4 x x) (normal p x) (normal p x)<0
  rw [normal_norm p x hx]
  norm_num

theorem normal_unique_rawGraph (p : ℝ) (x : Carrier) (hx : x∈initialCarrier)
    (j : Fin 4) {q : ℝ} (hq : q^2=1) {u : E3} (hu : u∈SphereChart.D)
    (hxu : rawGraph j q u=(x:E4)) {v : E4}
    (hvperp : ∀ w : E3,((spacetime p).met x).g (chartAt E4 x x) v
      (fderiv ℝ (rawGraph j q) u w)=0)
    (hvunit : ((spacetime p).met x).g (chartAt E4 x x) v v=-1)
    (hvfuture : (spacetime p).IsFutureVec x v) : v=normal p x := by
  apply FormAlg.future_unit_normal_unique_of_tangent
    (((spacetime p).met x).lorentz _ ((spacetime p).met_mem_U x))
    (normal_norm p x hx) Minkowski.finrank_E4
    (show Module.finrank ℝ E3=3 by simp)
    (fderiv ℝ (rawGraph j q) u) (rawGraph_fderiv_injective j q hu)
    (normal_rawGraph_perp p x hx j hq hu hxu) hvperp hvunit
  change ((spacetime p).met x).g (chartAt E4 x x) (normal p x) v<0
  exact hvfuture

/-- A pointwise necessary condition for any time-oriented initial-data isometry:
the actual metric/Ricci and actual tangent maps are preserved. It does not
assume preservation of normal or of normalRicci as a hidden conclusion. -/
theorem parameter_eq_of_actual_initial_isometry_data
    (p q : ℝ) (x y : Carrier) (hx : x∈initialCarrier) (hy : y∈initialCarrier)
    (jx jy : Fin 4) {sx sy : ℝ} (hsx : sx^2=1) (hsy : sy^2=1)
    {ux uy : E3} (hux : ux∈SphereChart.D) (huy : uy∈SphereChart.D)
    (hxx : rawGraph jx sx ux=(x:E4)) (hyy : rawGraph jy sy uy=(y:E4))
    (A : E4 ≃L[ℝ] E4)
    (hmetric : ∀ v w : E4,((spacetime q).met y).g (chartAt E4 y y) (A v) (A w)=
      ((spacetime p).met x).g (chartAt E4 x x) v w)
    (hRicci : ∀ v w : E4,((spacetime q).met y).ricci (chartAt E4 y y) (A v) (A w)=
      ((spacetime p).met x).ricci (chartAt E4 x x) v w)
    (htangent : ∀ w : E3,∃ z : E3,
      A (fderiv ℝ (rawGraph jx sx) ux z)=fderiv ℝ (rawGraph jy sy) uy w)
    (hfuture : (spacetime q).IsFutureVec y (A (normal p x))) : p=q := by
  have hnormal : A (normal p x)=normal q y := by
    apply normal_unique_rawGraph q y hy jy hsy huy hyy
    · intro w
      obtain ⟨z,hz⟩ := htangent w
      rw [← hz,hmetric]
      exact normal_rawGraph_perp p x hx jx hsx hux hxx z
    · rw [hmetric]
      exact normal_norm p x hx
    · exact hfuture
  have hval : normalRicci q y=normalRicci p x := by
    unfold normalRicci
    rw [← hnormal,hRicci]
  rw [normalRicci_exact q y hy,normalRicci_exact p x hx] at hval
  have he : Real.exp (-2*q)=Real.exp (-2*p) := by linarith
  have hh := Real.exp_injective he
  linarith

end RadialWarp.G2Homothety
end SingularityLab.Geometry
