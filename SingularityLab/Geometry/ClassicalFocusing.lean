import SingularityLab.Geometry.Completeness
import SingularityLab.Geometry.NullFocal
import SingularityLab.Geometry.HyperFocalAlong
import SingularityLab.Geometry.AverageConvergence

/-!
# SG-04 A: Ricci convergence + curvature genericity on complete causal geodesics ⇒ conjugate points

Conventions (fixed in SG-02, `Geometry/Curvature.lean`): signature `(−,+,+,+)`,
`R(u,v)w = ∇_u∇_v w − ∇_v∇_u w − ∇_{[u,v]}w` (`LorentzMetric.riem`), `Rm(u,v,w,z) = g(R(u,v)w,z)`,
`Ric(v,w) = tr(u ↦ R(u,v)w)` (`LorentzMetric.ricci`).  The tidal operator along a geodesic with
tangent `T` is `u ↦ R(u,T)T`, with matrix `K_{ij} = g(e_i, R(e_j,T)T)` in a parallel frame
(`tidalA`) and `tr K = Ric(T,T)` (`tidalA_trace_timelike`, `tidalA_trace_null`).

## Conditions

* `RicciConvergence`: `Ric(v,v) ≥ 0` for every non-zero causal `v` (HP 1970 (3.4); with the
  signature `(+,−,−,−)` and the curvature sign of HP this is written `R_{ab}K^aK^b ≤ 0` there, the
  curvature conventions entering both sides; we use our own fixed conventions throughout).
* `IsGenericAt x T` (HP 1970 (3.10)/(3.11)): the tensor
  `T_{[a} R_{b]cd[e} T_{f]} T^c T^d` is not identically zero.  In our conventions we write
  `R_{bcde}T^cT^d` as the tidal form `ρ_T(b,e) = Rm(b,T,T,e) = g(R(b,T)T,e)`
  (`LorentzMetric.tidalForm`).  The placements actually related to it by proved symmetries are
  `Rm(e,T,T,b)` (equal, `tidalForm_symm`), `Rm(T,b,e,T)` (equal, `Rm_antisymm₁₂`/`Rm_antisymm₃₄`)
  and `Rm(T,b,T,e)`, `Rm(b,T,e,T)` (equal to `−ρ_T`); none of these changes the condition.  (Putting
  both `T`'s into one antisymmetric pair gives zero; such placements are not HP's and are not used.)
  `genTensor x T a b c d = t(a)ρ(b,c)t(d) − t(b)ρ(a,c)t(d) − t(a)ρ(b,d)t(c) + t(b)ρ(a,d)t(c)`
  (`t = g(T,·)`; four times the antisymmetrisation).
* `CausalGeneric`: every maximal causal geodesic (non-zero future causal velocity) has a parameter
  at which `IsGenericAt` holds.

Genericity is **not** an energy condition and not `Ric(T,T) > 0`: by `isGenericVec_iff` it says
that the transverse tidal form `ρ_T` restricted to `T^⊥` (for null `T` it descends to `T^⊥/ℝT`)
is non-zero; this may come entirely from the Weyl part.  It is invariant under `T ↦ cT`
(`isGenericVec_smul`) and frame independent; in a parallel timelike or null (screen) frame it is
equivalent to `K ≠ 0` (`exists_tidalForm_ne_zero_timelike/null`, `tidalA_ne_zero_of_generic_*`).

## Main result

`allCausalGeodesicsConjugate_of_complete`: causal geodesic completeness, Ricci convergence and
genericity imply `AllCausalGeodesicsConjugate` (the SG-03 input of the abstract HP theorem).  No
initial expansion, no focusing congruence and no conjugate point are assumed.  Proof: with no
conjugate pair on the complete geodesic, every point-source Jacobi tensor is non-degenerate, so
every index form on every interval is non-negative (`index_nonneg_point_source`, SG-02); by
`MatrixODE.tidal_eq_zero_of_index_nonneg` the tidal matrix vanishes identically, contradicting
genericity.  Timelike geodesics are first reparametrised to unit speed (conjugate pairs and
genericity transfer).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E) {x : E}

/-- Tidal form `ρ_T(a,b) = Rm(a,T,T,b) = g(R(a,T)T, b)`. -/
noncomputable def tidalForm (x T a b : E) : ℝ := M.Rm x a T T b

/-- **HP genericity tensor** `T_{[a} R_{b]cd[e} T_{f]} T^c T^d` (times 4), with
`R_{bcde}T^cT^d = ρ_T(b,e)`. -/
noncomputable def genTensor (x T a b c d : E) : ℝ :=
  M.g x T a * M.tidalForm x T b c * M.g x T d - M.g x T b * M.tidalForm x T a c * M.g x T d -
    M.g x T a * M.tidalForm x T b d * M.g x T c + M.g x T b * M.tidalForm x T a d * M.g x T c

/-- **Generic vector** (HP 1970 (3.10)): the genericity tensor is not identically zero. -/
def IsGenericVec (x T : E) : Prop := ∃ a b c d : E, M.genTensor x T a b c d ≠ 0

theorem riem_add_left (u u' v w : E) :
    M.riem x (u + u') v w = M.riem x u v w + M.riem x u' v w :=
  (M.riemOp x v w).map_add u u'

theorem riem_smul_left (c : ℝ) (u v w : E) : M.riem x (c • u) v w = c • M.riem x u v w :=
  (M.riemOp x v w).map_smul c u

theorem tidalForm_add_left (T a a' b : E) :
    M.tidalForm x T (a + a') b = M.tidalForm x T a b + M.tidalForm x T a' b := by
  simp only [tidalForm, Rm, riem_add_left, map_add, _root_.add_apply]

theorem tidalForm_smul_left (T a b : E) (c : ℝ) :
    M.tidalForm x T (c • a) b = c * M.tidalForm x T a b := by
  simp only [tidalForm, Rm, riem_smul_left, map_smul, _root_.smul_apply, smul_eq_mul]

theorem tidalForm_sub_left (T a a' b : E) :
    M.tidalForm x T (a - a') b = M.tidalForm x T a b - M.tidalForm x T a' b := by
  have := M.tidalForm_add_left (x := x) T (a - a') a' b
  rw [sub_add_cancel] at this; linarith

theorem tidalForm_add_right (T a b b' : E) :
    M.tidalForm x T a (b + b') = M.tidalForm x T a b + M.tidalForm x T a b' := by
  simp only [tidalForm, Rm, map_add]

theorem tidalForm_smul_right (T a b : E) (c : ℝ) :
    M.tidalForm x T a (c • b) = c * M.tidalForm x T a b := by
  simp only [tidalForm, Rm, map_smul, smul_eq_mul]

theorem tidalForm_sub_right (T a b b' : E) :
    M.tidalForm x T a (b - b') = M.tidalForm x T a b - M.tidalForm x T a b' := by
  simp only [tidalForm, Rm, map_sub]

theorem tidalForm_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) (T b : E) :
    M.tidalForm x T (∑ i ∈ s, c i • v i) b = ∑ i ∈ s, c i * M.tidalForm x T (v i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := M.tidalForm_smul_left (x := x) T 0 b 0
    simpa using this
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, tidalForm_add_left, tidalForm_smul_left, ih]

theorem tidalForm_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → E) (T a : E) :
    M.tidalForm x T a (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * M.tidalForm x T a (v i) := by
  simp only [tidalForm, Rm, map_sum, map_smul, smul_eq_mul]

/-- `ρ_T(T, ·) = 0`. -/
theorem tidalForm_self_left (T b : E) : M.tidalForm x T T b = 0 := by
  simp [tidalForm, Rm, M.riem_self]

/-- `ρ_T(·, T) = 0`. -/
theorem tidalForm_self_right (hx : x ∈ M.U) (T a : E) : M.tidalForm x T a T = 0 := by
  have := M.Rm_antisymm₃₄ hx a T T T
  simp only [tidalForm]; linarith

/-- `ρ_T` is symmetric. -/
theorem tidalForm_symm (hx : x ∈ M.U) (T a b : E) : M.tidalForm x T a b = M.tidalForm x T b a := by
  simp only [tidalForm]
  rw [M.Rm_pair hx, M.Rm_antisymm₁₂, M.Rm_antisymm₃₄ hx b T a T, neg_neg]

/-- Scaling the tangent: `genTensor_{cT} = c⁴ genTensor_T`. -/
theorem genTensor_smul (T a b c d : E) (k : ℝ) :
    M.genTensor x (k • T) a b c d = k ^ 4 * M.genTensor x T a b c d := by
  have hρ : ∀ u v, M.tidalForm x (k • T) u v = k ^ 2 * M.tidalForm x T u v := fun u v => by
    simp only [tidalForm, Rm, riem_smul_smul, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [genTensor, hρ, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem isGenericVec_smul {T : E} {k : ℝ} (hk : k ≠ 0) :
    M.IsGenericVec x (k • T) ↔ M.IsGenericVec x T := by
  simp only [IsGenericVec, genTensor_smul]
  constructor
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, fun h0 => h (by rw [h0, mul_zero])⟩
  · rintro ⟨a, b, c, d, h⟩; exact ⟨a, b, c, d, mul_ne_zero (pow_ne_zero 4 hk) h⟩

theorem exists_g_eq_one (hx : x ∈ M.U) {T : E} (hT : T ≠ 0) : ∃ a, M.g x T a = 1 := by
  by_contra h
  push Not at h
  apply hT
  refine (M.lorentz x hx).eq_zero_of_forall fun w => ?_
  by_contra hw
  apply h ((M.g x T w)⁻¹ • w)
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]

/-- **Genericity is the non-vanishing of the transverse tidal form.** -/
theorem isGenericVec_iff (hx : x ∈ M.U) {T : E} (hT : T ≠ 0) :
    M.IsGenericVec x T ↔ ∃ v w, M.g x T v = 0 ∧ M.g x T w = 0 ∧ M.tidalForm x T v w ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := M.exists_g_eq_one hx hT
  constructor
  · rintro ⟨a, b, c, d, hne⟩
    by_contra hno
    push Not at hno
    apply hne
    -- decomposition of `ρ_T` along `a₀`
    have hdec : ∀ y z, M.tidalForm x T y z = M.g x T z * M.tidalForm x T y a₀ +
        M.g x T y * M.tidalForm x T a₀ z - M.g x T y * M.g x T z * M.tidalForm x T a₀ a₀ := by
      intro y z
      set y' := y - M.g x T y • a₀
      set z' := z - M.g x T z • a₀
      have hy' : M.g x T y' = 0 := by simp [y', ha₀]
      have hz' : M.g x T z' = 0 := by simp [z', ha₀]
      have h0 := hno y' z' hy' hz'
      have ey : y = y' + M.g x T y • a₀ := by simp [y']
      have ez : z = z' + M.g x T z • a₀ := by simp [z']
      have e1 : M.tidalForm x T y z = M.tidalForm x T y' z' + M.g x T z * M.tidalForm x T y' a₀ +
          M.g x T y * M.tidalForm x T a₀ z' +
          M.g x T y * M.g x T z * M.tidalForm x T a₀ a₀ := by
        conv_lhs => rw [ey, ez]
        rw [tidalForm_add_left, tidalForm_add_right, tidalForm_add_right, tidalForm_smul_left,
          tidalForm_smul_left, tidalForm_smul_right, tidalForm_smul_right]
        ring
      have e2 : M.tidalForm x T y' a₀ = M.tidalForm x T y a₀ -
          M.g x T y * M.tidalForm x T a₀ a₀ := by
        simp only [y', tidalForm_sub_left, tidalForm_smul_left]
      have e3 : M.tidalForm x T a₀ z' = M.tidalForm x T a₀ z -
          M.g x T z * M.tidalForm x T a₀ a₀ := by
        simp only [z', tidalForm_sub_right, tidalForm_smul_right]
      rw [e1, h0, e2, e3]
      ring
    simp only [genTensor]
    rw [hdec b c, hdec a c, hdec b d, hdec a d]
    ring
  · rintro ⟨v, w, hv, hw, hne⟩
    refine ⟨a₀, v, w, a₀, ?_⟩
    simp only [genTensor, ha₀, hv, hw]
    simpa using hne

/-- In a timelike orthonormal frame, genericity gives a non-zero tidal entry. -/
theorem exists_tidalForm_ne_zero_timelike {d : ℕ} (hx : x ∈ M.U) {T : E} {e : Fin d → E}
    (hT : M.g x T T = -1) (hTe : ∀ i, M.g x T (e i) = 0)
    (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1) (hg : M.IsGenericVec x T) :
    ∃ i j, M.tidalForm x T (e i) (e j) ≠ 0 := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  obtain ⟨v, w, hv, hw, hne⟩ := (M.isGenericVec_iff hx hT0).1 hg
  by_contra hno
  push Not at hno
  apply hne
  rw [M.timelike_expand hx hT hTe hee hdim hv, M.timelike_expand hx hT hTe hee hdim hw,
    tidalForm_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [tidalForm_sum_right, Finset.sum_eq_zero fun j _ => by rw [hno i j, mul_zero], mul_zero]

/-- In a null frame `(k, l, e)`, genericity gives a non-zero screen tidal entry. -/
theorem exists_tidalForm_ne_zero_null {d : ℕ} (hx : x ∈ M.U) {k l : E} {e : Fin d → E}
    (hk : M.g x k k = 0) (hl : M.g x l l = 0) (hkl : M.g x k l = -1) (hke : ∀ i, M.g x k (e i) = 0)
    (hle : ∀ i, M.g x l (e i) = 0) (hee : ∀ i j, M.g x (e i) (e j) = if i = j then 1 else 0)
    (hdim : Module.finrank ℝ E = d + 1 + 1) (hg : M.IsGenericVec x k) :
    ∃ i j, M.tidalForm x k (e i) (e j) ≠ 0 := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hkl
  obtain ⟨v, w, hv, hw, hne⟩ := (M.isGenericVec_iff hx hk0).1 hg
  by_contra hno
  push Not at hno
  apply hne
  rw [M.null_expand hx hk hl hkl hke hle hee hdim hv, M.null_expand hx hk hl hkl hke hle hee hdim hw,
    tidalForm_add_left, tidalForm_smul_left, tidalForm_self_left, mul_zero, zero_add,
    tidalForm_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [tidalForm_add_right, tidalForm_smul_right, tidalForm_self_right M hx, mul_zero, zero_add,
    tidalForm_sum_right, Finset.sum_eq_zero fun j _ => by rw [hno i j, mul_zero], mul_zero]

theorem riemOp_comb (x v τ : E) (c : ℝ) :
    M.riemOp x (v + c • τ) (v + c • τ) = M.riemOp x v v + c • M.riemOp x v τ +
      c • M.riemOp x τ v + (c * c) • M.riemOp x τ τ := by
  ext u
  simp only [riemOp_apply, LinearMap.add_apply, LinearMap.smul_apply, riem, map_add, map_smul,
    _root_.add_apply, _root_.smul_apply]
  module

theorem ricci_comb (x v τ : E) (c : ℝ) :
    M.ricci x (v + c • τ) (v + c • τ) = M.ricci x v v + c * (M.ricci x v τ + M.ricci x τ v) +
      c ^ 2 * M.ricci x τ τ := by
  simp only [ricci, riemOp_comb, map_add, map_smul, smul_eq_mul]
  ring

end LorentzMetric

/-- If `A + cB + c²C ≥ 0` for every `c > 0`, then `A ≥ 0`. -/
theorem nonneg_of_quadratic_pos {A B C : ℝ} (h : ∀ c : ℝ, 0 < c → 0 ≤ A + c * B + c ^ 2 * C) :
    0 ≤ A := by
  by_contra hA
  push Not at hA
  set c : ℝ := min 1 (-A / (2 * (|B| + |C| + 1)))
  have hden : 0 < 2 * (|B| + |C| + 1) := by positivity
  have hc : 0 < c := lt_min one_pos (div_pos (by linarith) hden)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ -A / (2 * (|B| + |C| + 1)) := min_le_right _ _
  have hB : c * B ≤ c * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hc.le
  have hC : c ^ 2 * C ≤ c * |C| := by
    have : c ^ 2 ≤ c := by nlinarith
    calc c ^ 2 * C ≤ c ^ 2 * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg c)
      _ ≤ c * |C| := mul_le_mul_of_nonneg_right this (abs_nonneg C)
  have hsum : c * (|B| + |C| + 1) ≤ -A / 2 := by
    rw [le_div_iff₀ hden] at hc2
    linarith
  have := h c hc
  nlinarith [abs_nonneg B, abs_nonneg C]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Ricci (timelike and null) convergence condition**: `Ric(v,v) ≥ 0` for every non-zero
future causal vector (equivalently every non-zero causal vector, `Ric` being quadratic). -/
def RicciConvergence : Prop :=
  ∀ (x : X) (v : E), S.CCone x v → 0 ≤ (S.met x).ricci (chartAt E x x) v v

/-- **Curvature genericity at a point and direction** (HP 1970 (3.10)), read in the preferred
chart. -/
def IsGenericAt (x : X) (v : E) : Prop := (S.met x).IsGenericVec (chartAt E x x) v

/-- **Generic condition along every causal geodesic** (HP 1970 (3.22)): every maximal geodesic
with non-zero future causal velocity contains a point where it is generic. -/
def CausalGeneric : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.CCone (G t) (vel G t)) → ∃ t ∈ D, S.IsGenericAt (G t) (vel G t)

/-- **Timelike convergence condition** (HP 1970 (3.4)): `Ric(v,v) ≥ 0` for every future
timelike `v`. -/
def TimelikeRicciConvergence : Prop :=
  ∀ (x : X) (v : E), S.TCone x v → 0 ≤ (S.met x).ricci (chartAt E x x) v v

variable {S}

theorem tCone_timeAt (x : X) : S.TCone x (S.timeAt x) := by
  have h := S.timeField_timelike (chartAt E x) (chart_mem_atlas E x) (chartAt E x x)
    ((chartAt E x).map_source (mem_chart_source E x))
  exact ⟨h, h⟩

/-- **The null convergence condition follows from the timelike one by a limiting argument**
(HP 1970 (3.9) from (3.4)), so `RicciConvergence` is equivalent to HP's (3.4). -/
theorem ricciConvergence_iff_timelike : S.RicciConvergence ↔ S.TimelikeRicciConvergence := by
  refine ⟨fun h x v hv => h x v ⟨fun h0 => by
      have := hv.1; rw [h0, map_zero] at this; exact lt_irrefl _ this,
      hv.1.le, hv.2⟩,
    fun h x v hv => ?_⟩
  set M := S.met x
  set y := chartAt E x x
  set τ := S.timeAt x
  have hτ := tCone_timeAt (S := S) x
  refine nonneg_of_quadratic_pos (B := M.ricci y v τ + M.ricci y τ v) (C := M.ricci y τ τ)
    fun c hc => ?_
  rw [← M.ricci_comb]
  refine h x _ ⟨?_, ?_⟩
  · have hsy : M.g y v τ = M.g y τ v := M.symm (S.met_mem_U x) v τ
    have : M.g y (v + c • τ) (v + c • τ) = M.g y v v + 2 * c * M.g y τ v + c ^ 2 * M.g y τ τ := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [hsy]; ring
    rw [this]
    have h1 := hv.2.1
    have h2 : M.g y τ v < 0 := hv.2.2
    have h3 : M.g y τ τ < 0 := hτ.1
    nlinarith
  · show M.g y τ (v + c • τ) < 0
    simp only [map_add, map_smul, smul_eq_mul]
    have h2 : M.g y τ v < 0 := hv.2.2
    have h3 : M.g y τ τ < 0 := hτ.1
    nlinarith

theorem isGenericAt_smul {x : X} {v : E} {k : ℝ} (hk : k ≠ 0) :
    S.IsGenericAt x (k • v) ↔ S.IsGenericAt x v :=
  LorentzMetric.isGenericVec_smul _ hk

/-! ### SG-05: comparison with the null / averaged conditions (`Geometry/AverageConvergence`) -/

/-- Ricci convergence implies the null convergence condition. -/
theorem RicciConvergence.nullRicciConvergence (h : S.RicciConvergence) :
    S.NullRicciConvergence := fun x v hv _ => h x v hv

/-- Ricci convergence implies the timelike plateau-average condition (pointwise `Ric(G',G') ≥ 0`
along every future-timelike geodesic, then `plateauAverageNonneg_of_nonneg`). -/
theorem RicciConvergence.timelikePlateauAverage (h : S.RicciConvergence) :
    S.TimelikePlateauAverage := fun _ _ hT =>
  MatrixODE.plateauAverageNonneg_of_nonneg fun t => h _ _ ⟨fun h0 => by
    have := (hT t).1; rw [h0, map_zero] at this; exact lt_irrefl _ this, (hT t).1.le, (hT t).2⟩

/-- **SG-05 comparison**: `RicciConvergence ⟹ NullRicciConvergence ∧ TimelikePlateauAverage`. -/
theorem RicciConvergence.null_and_average (h : S.RicciConvergence) :
    S.NullRicciConvergence ∧ S.TimelikePlateauAverage :=
  ⟨h.nullRicciConvergence, h.timelikePlateauAverage⟩

/-- The timelike convergence condition gives the same conclusion (via the SG-04 continuity
bridge `ricciConvergence_iff_timelike`). -/
theorem TimelikeRicciConvergence.null_and_average (h : S.TimelikeRicciConvergence) :
    S.NullRicciConvergence ∧ S.TimelikePlateauAverage :=
  (ricciConvergence_iff_timelike.2 h).null_and_average

variable {d : ℕ}

theorem tidalA_eq_tidalForm {γ : ℝ → X} {e : Fin d → ℝ → E} (t : ℝ) (i j : Fin d) :
    S.tidalA γ e t i j = (S.met (γ t)).tidalForm (chartAt E (γ t) (γ t)) (vel γ t) (e j t) (e i t) := by
  simp only [tidalA, gA, riemA, LorentzMetric.tidalForm, LorentzMetric.Rm]
  exact (S.met (γ t)).symm (S.met_mem_U (γ t)) _ _

/-- Genericity along a timelike frame gives a non-zero tidal matrix. -/
theorem tidalA_ne_zero_of_generic_timelike {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsTimelikeFrameAlong γ e I) (hdim : Module.finrank ℝ E = d + 1) {t : ℝ} (ht : t ∈ I)
    (hg : S.IsGenericAt (γ t) (vel γ t)) : S.tidalA γ e t ≠ 0 := by
  obtain ⟨i, j, hij⟩ := (S.met (γ t)).exists_tidalForm_ne_zero_timelike (S.met_mem_U (γ t))
    (e := fun i => e i t) (hF.unit t ht) (hF.perp t ht) (hF.orthonormal t ht) hdim hg
  intro h0
  apply hij
  have := congrFun (congrFun h0 j) i
  rwa [tidalA_eq_tidalForm] at this

/-- Genericity along a null frame gives a non-zero screen tidal matrix. -/
theorem tidalA_ne_zero_of_generic_null {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ}
    (hF : S.IsNullFrameAlong γ l e I) (hdim : Module.finrank ℝ E = d + 1 + 1) {t : ℝ} (ht : t ∈ I)
    (hg : S.IsGenericAt (γ t) (vel γ t)) : S.tidalA γ e t ≠ 0 := by
  obtain ⟨i, j, hij⟩ := (S.met (γ t)).exists_tidalForm_ne_zero_null (S.met_mem_U (γ t))
    (e := fun i => e i t) (hF.null t ht) (hF.null_l t ht) (hF.cross t ht) (hF.perp_k t ht)
    (hF.perp_l t ht) (hF.orthonormal t ht) hdim hg
  intro h0
  apply hij
  have := congrFun (congrFun h0 j) i
  rwa [tidalA_eq_tidalForm] at this

theorem rep_zero_fun (e : OpenPartialHomeomorph X E) (γ : ℝ → X) :
    rep e γ (fun _ => (0 : E)) = fun _ => 0 := funext fun r => by simp [rep]

/-- **Tidal vanishing on a complete timelike geodesic without conjugate points, under the
plateau-average condition** (SG-05): `Ric(γ',γ')` need not be pointwise non-negative. -/
theorem tidalA_eq_zero_timelike_avg {γ : ℝ → X} {e : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e univ) (hdim : Module.finrank ℝ E = d + 1)
    (hav : MatrixODE.PlateauAverageNonneg (S.ricA γ))
    (hno : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b) (t : ℝ) :
    S.tidalA γ e t = 0 := by
  have hγ := hF.geod
  have hcov0 : S.covDA γ (fun _ => (0 : E)) = fun _ => 0 := funext fun _ => S.covDA_zero
  have hKc : Continuous (S.tidalA γ e) := continuous_iff_continuousAt.2 fun t =>
    (S.index_frame_timelike_local hF hdim (V := fun _ => 0) (mem_univ t) (by simp [gA])
      (by simp [gA, hcov0]) (by rw [rep_zero_fun]; exact differentiableAt_const _)
      (by rw [hcov0, rep_zero_fun]; exact continuousAt_const)).1
  have hKs : ∀ t, (S.tidalA γ e t)ᵀ = S.tidalA γ e t := fun t => by
    ext i j
    simp only [Matrix.transpose_apply, tidalA_eq_tidalForm]
    exact (S.met (γ t)).tidalForm_symm (S.met_mem_U (γ t)) _ _ _
  have htr : (fun t => (S.tidalA γ e t).trace) = S.ricA γ := funext fun t =>
    S.tidalA_trace_timelike hF hdim (mem_univ t)
  refine tidal_eq_zero_of_index_avg hKc hKs (htr ▸ hav)
    (fun a b hab V V' hV hV'c hVa hVb => ?_) t
  choose J hJ using fun j => S.exists_jacobiAlong hγ (mem_univ a) 0 (e j a)
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, (hJ j).2.1]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, (hJ j).2.2]]
    exact hF.perp a (mem_univ a) j
  obtain ⟨hA, hP, hK⟩ := S.timelike_matrix_data_along hF hdim (fun j => (hJ j).1) (mem_univ a)
    hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a (mem_univ a))
    (fun j => (hJ j).2.1) (fun j => (hJ j).2.2)
  refine index_nonneg_point_source isOpen_univ isPreconnected_univ hab (subset_univ _) hA hP hK
    (fun t _ => hKc.continuousAt) hAa hPa (fun s hs hdet => ?_) hV hV'c hVa hVb
  exact hno a s hs.1 (S.conjugate_of_det_zero_along hF hdim (fun j => (hJ j).1) (mem_univ a)
    (mem_univ s) hs.1 (fun j => (hJ j).2.1) (fun j => (hJ j).2.2) hdet)

/-- **Tidal vanishing on a complete timelike geodesic without conjugate points** (SG-04 form,
type unchanged): a corollary of `tidalA_eq_zero_timelike_avg`. -/
theorem tidalA_eq_zero_timelike {γ : ℝ → X} {e : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e univ) (hdim : Module.finrank ℝ E = d + 1)
    (hric : ∀ t, 0 ≤ S.ricA γ t) (hno : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b) (t : ℝ) :
    S.tidalA γ e t = 0 :=
  S.tidalA_eq_zero_timelike_avg hF hdim (MatrixODE.plateauAverageNonneg_of_nonneg hric) hno t

/-- **Tidal vanishing on a complete null geodesic without conjugate points** (screen frame). -/
theorem tidalA_eq_zero_null {γ : ℝ → X} {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e univ) (hric : ∀ t, 0 ≤ S.ricA γ t)
    (hno : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b) (t : ℝ) : S.tidalA γ e t = 0 := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  have hγ := hF.geod
  have hcov0 : S.covDA γ (fun _ => (0 : E)) = fun _ => 0 := funext fun _ => S.covDA_zero
  have hKc : Continuous (S.tidalA γ e) := continuous_iff_continuousAt.2 fun t =>
    (S.index_frame_null_local hγ hF (V := fun _ => 0) (mem_univ t) (by simp [gA])
      (by simp [gA, hcov0]) (by rw [rep_zero_fun]; exact differentiableAt_const _)
      (by rw [hcov0, rep_zero_fun]; exact continuousAt_const)).1
  have hKs : ∀ t, (S.tidalA γ e t)ᵀ = S.tidalA γ e t := fun t => by
    ext i j
    simp only [Matrix.transpose_apply, tidalA_eq_tidalForm]
    exact (S.met (γ t)).tidalForm_symm (S.met_mem_U (γ t)) _ _ _
  have htr : ∀ t, 0 ≤ (S.tidalA γ e t).trace := fun t => by
    rw [S.tidalA_trace_null hF hdim (mem_univ t)]; exact hric t
  refine tidal_eq_zero_of_index_nonneg hKc hKs htr (fun a b hab V V' hV hV'c hVa hVb => ?_) t
  choose J hJ using fun j => S.exists_jacobiAlong hγ (mem_univ a) 0 (e j a)
  have hp0 : ∀ j, S.gA γ (vel γ) (J j) a = 0 := fun j => by simp [gA, (hJ j).2.1]
  have hp1 : ∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) a = 0 := fun j => by
    rw [show S.gA γ (vel γ) (S.covDA γ (J j)) a = S.gA γ (vel γ) (e j) a by simp [gA, (hJ j).2.2]]
    exact hF.perp_k a (mem_univ a) j
  obtain ⟨hA, hP, hK⟩ := S.null_matrix_data_along hF hdim (fun j => (hJ j).1) (mem_univ a) hp0 hp1
  obtain ⟨hAa, hPa⟩ := S.point_source_matricesA (hF.orthonormal a (mem_univ a))
    (fun j => (hJ j).2.1) (fun j => (hJ j).2.2)
  refine index_nonneg_point_source isOpen_univ isPreconnected_univ hab (subset_univ _) hA hP hK
    (fun t _ => hKc.continuousAt) hAa hPa (fun s hs hdet => ?_) hV hV'c hVa hVb
  exact hno a s hs.1 (S.conjugate_of_det_zero_null_along hF hdim (fun j => (hJ j).1) (mem_univ a)
    (mem_univ s) hs.1 (fun j => (hJ j).2.1) (fun j => (hJ j).2.2) hdet)

/-- **SG-05 B: full-line focusing under NCC and the timelike plateau-average condition.**
Causal geodesic completeness, the null convergence condition (pointwise, null vectors only), the
timelike plateau-average condition and curvature genericity along every causal geodesic imply
`AllCausalGeodesicsConjugate`.  Timelike branch: unit-speed reparametrisation (itself a complete
future-timelike geodesic, so `havg` applies to it directly) and `tidalA_eq_zero_timelike_avg`;
null branch: pointwise NCC along the geodesic and `tidalA_eq_zero_null`.  No full Ricci
convergence, initial expansion or conjugate point is assumed. -/
theorem allCausalGeodesicsConjugate_of_avg (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric) :
    S.AllCausalGeodesicsConjugate := by
  intro G D hG hC
  have hD : D = univ := hcomp G D hG hC
  subst hD
  obtain ⟨t₁, -, hgt⟩ := hgen G univ hG hC
  by_contra hno
  push Not at hno
  have hno' : ∀ a b, a < b → ¬ S.IsConjugateAlong G univ a b := fun a b hab h =>
    hno a (mem_univ a) b (mem_univ b) hab h
  have hγ := hG.1
  have hconst : ∀ t, S.gA G (vel G) (vel G) t = S.gA G (vel G) (vel G) t₁ := fun t =>
    hγ.gA_vel_const S (mem_univ t) (mem_univ t₁)
  have hle : S.gA G (vel G) (vel G) t₁ ≤ 0 := (hC t₁ (mem_univ _)).2.1
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- timelike: unit-speed reparametrisation `G' s = G (μ⁻¹ s)`
    have hdim : Module.finrank ℝ E = 3 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    set q := S.gA G (vel G) (vel G) t₁
    set μ := Real.sqrt (-q)
    have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
    have hμ2 : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
    set G' : ℝ → X := fun s => G (μ⁻¹ * s)
    have hG' : S.IsSpacetimeGeodesic G' univ := by
      have := hγ.comp_mul S (inv_ne_zero hμ.ne'); rwa [preimage_univ] at this
    have hvel' : ∀ s, vel (E := E) G' s = μ⁻¹ • vel G (μ⁻¹ * s) := fun s => vel_comp_mul G μ⁻¹ s
    have hunit : S.gA G' (vel G') (vel G') 0 = -1 := by
      have h0 : G' 0 = G 0 := by simp [G']
      have hc0 := hconst 0
      simp only [gA] at hc0 ⊢
      rw [hvel', mul_zero, h0, map_smul, map_smul, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, hc0]
      field_simp
      nlinarith
    obtain ⟨e, hF⟩ := S.exists_timelikeFrameAlong hG' hdim (mem_univ 0) hunit
    have hav' : MatrixODE.PlateauAverageNonneg (S.ricA G') := by
      refine havg G' hG' fun t => ?_
      have hneg : S.gA G (vel G) (vel G) (μ⁻¹ * t) < 0 := by rw [hconst]; exact hlt
      rw [hvel']
      exact TCone.smul S (inv_pos.2 hμ) ⟨hneg, (hC _ (mem_univ _)).2.2⟩
    have hno'' : ∀ a b, a < b → ¬ S.IsConjugateAlong G' univ a b := by
      intro a b hab hconj
      obtain ⟨-, -, -, -, J, hJ, hJa, hDJa, hJb⟩ := hconj
      have hGG : (fun s => G' (μ * s)) = G := funext fun s => by
        simp only [G']; rw [inv_mul_cancel_left₀ hμ.ne']
      have hJ' := IsJacobiAlong.comp_mul S hJ μ
      rw [hGG, preimage_univ] at hJ'
      have hcov := S.covDA_comp_mul G' J μ (μ⁻¹ * a)
      rw [hGG, mul_inv_cancel_left₀ hμ.ne'] at hcov
      refine hno' (μ⁻¹ * a) (μ⁻¹ * b) (mul_lt_mul_of_pos_left hab (inv_pos.2 hμ))
        ⟨hγ, mem_univ _, mem_univ _, mul_lt_mul_of_pos_left hab (inv_pos.2 hμ),
          fun s => J (μ * s), hJ', ?_, ?_, ?_⟩
      · simp only [mul_inv_cancel_left₀ hμ.ne', hJa]
      · rw [hcov]; exact smul_ne_zero hμ.ne' hDJa
      · simp only [mul_inv_cancel_left₀ hμ.ne', hJb]
    have hK := S.tidalA_eq_zero_timelike_avg hF hdim hav' hno'' (μ * t₁)
    have hgen' : S.IsGenericAt (G' (μ * t₁)) (vel G' (μ * t₁)) := by
      have e1 : μ⁻¹ * (μ * t₁) = t₁ := by field_simp
      rw [hvel', e1, isGenericAt_smul (inv_ne_zero hμ.ne')]
      simp only [G', e1]
      exact hgt
    exact S.tidalA_ne_zero_of_generic_timelike hF hdim (mem_univ _) hgen' hK
  · -- null
    have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
    obtain ⟨l, e, hF⟩ := S.exists_nullFrameAlong hγ hdim (mem_univ t₁) heq
      (hC t₁ (mem_univ _)).1
    have hK := S.tidalA_eq_zero_null hF (fun t => hncc _ _ (hC t (mem_univ t))
      (by have := hconst t; simp only [gA] at this heq; rw [this, heq])) hno' t₁
    exact S.tidalA_ne_zero_of_generic_null hF hdim (mem_univ _) hgt hK

/-- **SG-04 A: classical full-line focusing** (type unchanged).  Causal geodesic completeness,
the Ricci convergence condition and curvature genericity along every causal geodesic imply that
every maximal non-trivial causal geodesic contains a pair of conjugate points (HP condition (2),
`AllCausalGeodesicsConjugate`).  Now a corollary of `allCausalGeodesicsConjugate_of_avg` via
`RicciConvergence.null_and_average`. -/
theorem allCausalGeodesicsConjugate_of_complete (hcomp : S.IsCausallyComplete)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) : S.AllCausalGeodesicsConjugate :=
  allCausalGeodesicsConjugate_of_avg hcomp hric.nullRicciConvergence hric.timelikePlateauAverage
    hgen

/-- Strong causality under NCC and the timelike plateau-average condition (via HP (2.10),
SG-03); no external strong-causality or global-hyperbolicity hypothesis. -/
theorem stronglyCausal_of_avg (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hncc : S.NullRicciConvergence) (havg : S.TimelikePlateauAverage) (hgen : S.CausalGeneric)
    (p : X) : S.StronglyCausalAt p :=
  stronglyCausal_of_HP hchr (allCausalGeodesicsConjugate_of_avg hcomp hncc havg hgen) p

/-- Strong causality from the classical hypotheses (via HP (2.10), SG-03). -/
theorem stronglyCausal_of_classical (hchr : S.IsChronological) (hcomp : S.IsCausallyComplete)
    (hric : S.RicciConvergence) (hgen : S.CausalGeneric) (p : X) : S.StronglyCausalAt p :=
  stronglyCausal_of_HP hchr (allCausalGeodesicsConjugate_of_complete hcomp hric hgen) p

end LorentzSpacetime

end SingularityLab.Geometry
