import SingularityLab.Geometry.C2ExpDomain
import SingularityLab.Geometry.C2AlongFrame
import SingularityLab.Geometry.C2HPDefs

/-!
First literal cone-geometry bridge: an EXPLICIT
angular family of actual initial-value geodesics has actual Jacobi angular
fields on the whole actual maximal domain, with J(0)=0 and D J(0)=screen.
No Jacobi field or its initial data is stored as a provider. No completeness,
curvature, reconvergence, theta, compactness or HP conclusion is assumed.
Gram area/log-area/vertex/first-caustic bridges are NOT proved in this module.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The explicit quadratic angular parametrization in a null frame. -/
noncomputable def c2PointConeDirection (k l : E) (f : Fin 2 → E) (w : Fin 2 → ℝ) : E :=
  k + ∑ j, w j • f j + ((∑ j, w j ^ 2) / 2) • l

theorem c2PointConeDirection_zero (k l : E) (f : Fin 2 → E) :
    c2PointConeDirection k l f 0 = k := by simp [c2PointConeDirection]

theorem c2PointConeDirection_single (k l : E) (f : Fin 2 → E)
    (j : Fin 2) (s : ℝ) :
    c2PointConeDirection k l f (Pi.single j s) = k + s • f j + (s ^ 2 / 2) • l := by
  fin_cases j <;> simp [c2PointConeDirection, Pi.single_apply]

theorem contDiff_c2PointConeDirection (k l : E) (f : Fin 2 → E) :
    ContDiff ℝ (⊤ : ℕ∞) (c2PointConeDirection k l f) := by
  unfold c2PointConeDirection
  fun_prop

theorem hasDerivAt_c2PointConeDirection_single (k l : E) (f : Fin 2 → E) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => c2PointConeDirection k l f (Pi.single j s)) (f j) 0 := by
  have h : HasDerivAt (fun s : ℝ => k + s • f j + (s ^ 2 / 2) • l)
      ((1 : ℝ) • f j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (f j)).const_add k).add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).smul_const l)
  have hv : (1 : ℝ) • f j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l = f j := by norm_num
  rw [hv] at h
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => c2PointConeDirection_single k l f j s)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Purely algebraic actual initial null frame, not a Jacobi/focusing field. -/
structure C2PointConeFrame (p : X) (k l : E) (f : Fin 2 → E) : Prop where
  null_k : (S.met p).g (chartAt E p p) k k = 0
  null_l : (S.met p).g (chartAt E p p) l l = 0
  cross : (S.met p).g (chartAt E p p) k l = -1
  perp_k : ∀ j, (S.met p).g (chartAt E p p) k (f j) = 0
  perp_l : ∀ j, (S.met p).g (chartAt E p p) l (f j) = 0
  orthonormal : ∀ i j, (S.met p).g (chartAt E p p) (f i) (f j) = if i = j then 1 else 0

variable {S}

theorem exists_c2PointConeFrame (hdim : Module.finrank ℝ E = 4)
    {p : X} {k : E} (hnull : (S.met p).g (chartAt E p p) k k = 0) (hk : k ≠ 0) :
    ∃ (l : E) (f : Fin 2 → E), S.C2PointConeFrame p k l f := by
  obtain ⟨l, f, hll, hkl, hkf, hlf, hff⟩ :=
    FormAlg.exists_null_frame ((S.met p).lorentz _ (S.met_mem_U p))
      hnull hk (show Module.finrank ℝ E = 2 + 1 + 1 by omega)
  exact ⟨l, f, ⟨hnull, hll, hkl, hkf, hlf, hff⟩⟩

/-- Every direction in this explicit angular family is ACTUALLY null. -/
theorem C2PointConeFrame.direction_null {p : X} {k l : E} {f : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l f) (w : Fin 2 → ℝ) :
    (S.met p).g (chartAt E p p) (c2PointConeDirection k l f w)
      (c2PointConeDirection k l f w) = 0 := by
  have hU := S.met_mem_U p
  have hsym : ∀ u v, (S.met p).g (chartAt E p p) u v =
      (S.met p).g (chartAt E p p) v u := fun u v => (S.met p).symm hU u v
  have hkk := hF.null_k
  have hll := hF.null_l
  have hkl := hF.cross
  have hlk : (S.met p).g (chartAt E p p) l k = -1 := by rw [hsym]; exact hkl
  have hkf := hF.perp_k
  have hfk : ∀ j, (S.met p).g (chartAt E p p) (f j) k = 0 := fun j => by rw [hsym]; exact hkf j
  have hlf := hF.perp_l
  have hfl : ∀ j, (S.met p).g (chartAt E p p) (f j) l = 0 := fun j => by rw [hsym]; exact hlf j
  have h00 : (S.met p).g (chartAt E p p) (f 0) (f 0) = 1 := by simpa using hF.orthonormal 0 0
  have h11 : (S.met p).g (chartAt E p p) (f 1) (f 1) = 1 := by simpa using hF.orthonormal 1 1
  have h01 : (S.met p).g (chartAt E p p) (f 0) (f 1) = 0 := by simpa using hF.orthonormal 0 1
  have h10 : (S.met p).g (chartAt E p p) (f 1) (f 0) = 0 := by simpa using hF.orthonormal 1 0
  simp only [c2PointConeDirection, Fin.sum_univ_two, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hkk, hll, hkl, hlk, hkf, hfk, hlf, hfl, h00, h11, h01, h10]
  ring

/-- The entire explicit angular family is genuinely future near its central
future direction, by the ACTUAL fixed-vertex time pairing. -/
theorem C2PointConeFrame.direction_cone_eventually {p : X} {k l : E} {f : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l f) (hk : S.C2ConeAt p k) :
    ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), S.C2ConeAt p (c2PointConeDirection k l f w) := by
  have hc : Continuous (fun w => (S.met p).g (chartAt E p p)
      (S.timeVecC2 p) (c2PointConeDirection k l f w)) :=
    ((S.met p).g (chartAt E p p) (S.timeVecC2 p)).continuous.comp
      (contDiff_c2PointConeDirection k l f).continuous
  have h0 : (S.met p).g (chartAt E p p) (S.timeVecC2 p)
      (c2PointConeDirection k l f 0) < 0 := by
    rw [c2PointConeDirection_zero]
    exact hk.2.2
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with w hw
  refine ⟨fun hz => ?_, (hF.direction_null w).le, hw⟩
  rw [hz, map_zero] at hw
  exact lt_irrefl _ hw

variable (S)

/-- EXPLICIT actual initial-value family; famC is the already-constructed
actual maxGeo, not a supplied ODE/geodesic family. -/
noncomputable def c2PointConeFamily (p : X) (k l : E) (f : Fin 2 → E)
    (w : Fin 2 → ℝ) : ℝ → X :=
  S.famC (chartAt E p) 0 (chartAt E p p, c2PointConeDirection k l f w)

/-- Its actual angular derivative, not an arbitrarily chosen Jacobi field. -/
noncomputable def c2PointConeAngularJ (p : X) (k l : E) (f : Fin 2 → E)
    (j : Fin 2) : ℝ → E :=
  varField (fun s : ℝ => S.c2PointConeFamily p k l f (Pi.single j s))

variable {S}

/-- Literal initial vector equality in the preferred chart proves equality
with the actual maxGeo, including its arbitrary total extension values. -/
theorem c2_famC_preferred_point (p : X) (v : E) :
    S.famC (chartAt E p) 0 (chartAt E p p, v) = S.maxGeo p v 0 := by
  change S.maxGeo ((chartAt E p).symm (chartAt E p p))
    (trD (chartAt E p) (chartAt E ((chartAt E p).symm (chartAt E p p)))
      ((chartAt E p).symm (chartAt E p p)) v) 0 = S.maxGeo p v 0
  rw [(chartAt E p).left_inv (mem_chart_source E p), trD_self (mem_chart_source E p)]
  rfl

theorem c2PointConeFamily_eq_maxGeo (p : X) (k l : E) (f : Fin 2 → E) (w : Fin 2 → ℝ) :
    S.c2PointConeFamily p k l f w = S.maxGeo p (c2PointConeDirection k l f w) 0 :=
  c2_famC_preferred_point _ _

theorem c2PointConeFamily_zero (p : X) (k l : E) (f : Fin 2 → E) :
    S.c2PointConeFamily p k l f 0 = S.maxGeo p k 0 := by
  rw [c2PointConeFamily_eq_maxGeo, c2PointConeDirection_zero]

/-- At EVERY actual legal time of the central maxGeo, its actual family has
an actual C1 local-flow representative, supplied by proved flow propagation. -/
theorem c2PointCone_locRep (p : X) (k : E) {t : ℝ} (ht : t ∈ S.maxDom p k 0) :
    S.LocRep (chartAt E p) 0 t (chartAt E p p, k) := by
  obtain ⟨h0, hp, hv, hm, _⟩ := S.maxGeo_spec p k 0
  have hs : S.maxGeo p k 0 0 ∈ (chartAt E p).source := by
    rw [hp]
    exact mem_chart_source E p
  have hder : deriv (fun r => chartAt E p (S.maxGeo p k 0 r)) 0 = k := by
    simpa only [vel, hp] using hv
  have h := (S.locRep_along (chart_mem_atlas E p) hm.1 h0 hs).2 t ht
  rw [hp, hder] at h
  exact h

/-- The angular derivative is an ACTUAL Jacobi field on the ENTIRE actual
maximal domain. Its initial data are computed from the actual phase endpoint
map, not postulated. This assertion does not require any null/frame hypothesis. -/
theorem c2PointConeAngularJ_jacobi (p : X) (k l : E) (f : Fin 2 → E) (j : Fin 2) :
    S.IsJacobiAlong (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l f j) (S.maxDom p k 0) ∧
      S.c2PointConeAngularJ p k l f j 0 = 0 ∧
      S.covDA (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l f j) 0 = f j := by
  let e : OpenPartialHomeomorph X E := chartAt E p
  let zc : ℝ → E × E := fun s => (e p, c2PointConeDirection k l f (Pi.single j s))
  have he : e ∈ atlas E X := chart_mem_atlas E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hz0 : zc 0 = (e p, k) := by simp [zc, c2PointConeDirection_zero]
  have hzc : ContDiffOn ℝ 1 zc (Ioo (-1 : ℝ) 1) := by
    have heq : zc = fun s : ℝ => (e p, k + s • f j + (s ^ 2 / 2) • l) :=
      funext fun s => congrArg (fun v : E => (e p, v)) (c2PointConeDirection_single k l f j s)
    rw [heq]
    exact (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => (e p, k + s • f j + (s ^ 2 / 2) • l))).contDiffOn
  have hdzc : deriv zc 0 = (0, f j) :=
    ((hasDerivAt_const (0 : ℝ) (e p)).prodMk
      (hasDerivAt_c2PointConeDirection_single k l f j)).deriv
  have hG : S.famC e 0 (e p, k) = S.maxGeo p k 0 := c2_famC_preferred_point p k
  have hJ : (varField (fun s => S.famC e 0 (zc s))) = S.c2PointConeAngularJ p k l f j := rfl
  have h0 : (0 : ℝ) ∈ S.maxDom p k 0 := (S.maxGeo_spec p k 0).1
  have hG0 : S.famC e 0 (e p, k) 0 = p := by rw [hG]; exact (S.maxGeo_spec p k 0).2.1
  have hsrc0 : S.famC e 0 (e p, k) 0 ∈ e.source := by rw [hG0]; exact hp
  have hY0 : fderiv ℝ (fun q => phaseRead e (S.famC e 0) q 0) (e p, k) =
      ContinuousLinearMap.id ℝ (E × E) :=
    fderiv_eq_id_of_eqOn (e.open_target.prod isOpen_univ)
      (fun q hq => phaseRead_famC_init he hq.1) ⟨e.map_source hp, mem_univ _⟩
  have hPR0 : phaseRead e (S.famC e 0) (e p, k) 0 = (e p, k) :=
    phaseRead_famC_init he (e.map_source hp)
  have hvar0 := (c2PointCone_locRep p k h0).variation he hsrc0 (by norm_num : (0 : ℝ) < 1) hzc hz0
  have hjac : S.IsJacobiAlong (S.famC e 0 (e p, k))
      (varField (fun s => S.famC e 0 (zc s))) (S.maxDom p k 0) := by
    intro t ht
    exact ((c2PointCone_locRep p k ht).variation (chart_mem_atlas E _)
      (mem_chart_source E _) (by norm_num : (0 : ℝ) < 1) hzc hz0).1
  have hrepJ0 : rep e (S.famC e 0 (e p, k))
      (varField (fun s => S.famC e 0 (zc s))) 0 = 0 := by
    have h := hvar0.2.2.1
    rw [hdzc, hY0] at h
    exact h.trans (by simp)
  have hrepDJ0 : rep e (S.famC e 0 (e p, k))
      (S.covDA (S.famC e 0 (e p, k)) (varField (fun s => S.famC e 0 (zc s)))) 0 = f j := by
    have h := hvar0.2.2.2
    rw [hdzc, hY0, hPR0] at h
    exact h.trans (by simp)
  have hrep0 : ∀ V : ℝ → E, rep e (S.famC e 0 (e p, k)) V 0 = V 0 := by
    intro V
    simp only [rep, hG0]
    rw [trD_self hp]
    rfl
  rw [hrep0] at hrepJ0 hrepDJ0
  rw [hG] at hjac hrepDJ0
  rw [hJ] at hjac hrepJ0 hrepDJ0
  exact ⟨hjac, hrepJ0, hrepDJ0⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
