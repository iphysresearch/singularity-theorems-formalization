import SingularityLab.Geometry.GeodesicFamilyP
import SingularityLab.Geometry.ChartCausal
import SingularityLab.Geometry.CausalCurve

/-!
# SG-12 A: the actual point-source null cone family, its angular derivatives and its area

This file contains the **transparent definitions** of SG-12 and the variation-level facts.  Nothing
here mentions reconvergence, conjugate points, curvature conditions, causality conditions,
genericity or completeness.

## Construction

Fix a point `p`, a null vector `k` at `p` (preferred chart at `p`) and a **legal initial null frame**
`(l₀, f₀)` (`IsConeFrame`): `g(k,k) = g(l₀,l₀) = 0`, `g(k,l₀) = −1`, `f₀ ⊥ k, l₀` orthonormal.
For `w : Fin 2 → ℝ` the **cone direction**

`k_F(w) = k + Σ_j w_j f₀_j + (Σ_j w_j²/2) l₀`

is null for every `w` (`coneDir_null`), and the **actual point-cone family** is

`Ψ_F(w,t) = geodAt p (k_F(w)) t`  (`coneFamily`),

the maximal geodesics from `p` in the directions `k_F(w)`.  The **angular derivative**

`J_j(t) = ∂_s|₀ Ψ_F(s e_j, t)`  (`coneJ`, the `varField` of the `j`-th coordinate slice)

is read in the preferred chart at `Ψ_F(0,t) = geodAt p k t`.  The **Gram matrix** of the actual
angular derivatives, `B_ij(t) = g(J_i(t), J_j(t))` along `G = geodAt p k`, gives the **area density**
`a(t) = √det B(t)` per unit of normalised initial screen coordinates (`coneArea`), and the
**expansion** is `Θ(t) = (log a)'(t)` (`coneTheta`).  `coneTheta` is a total function (Lean's
`deriv`/`log` defaults); it is a geometric expansion **only at regular points** `t ∈ D`, `a(t) > 0`,
where SG-12 proves a genuine `HasDerivAt` (`PointConeArea`).

`AreaReconvergingWith p k l₀ f₀`: the actual point cone, in the frame `(l₀, f₀)`, changes from
diverging to converging **before its first caustic**: there are `0 < a < b`, `b ∈ D`, with
`a(s) > 0` for all `0 < s ≤ b` (all in `D`), `Θ(a) > 0` and `Θ(b) < 0`.  `AreaReconvergingDir p k`:
this holds for some legal frame (SG-12 proves frame independence and existence of legal frames).
The cone versions quantify over all future null directions; the past one is the time reverse.

None of these definitions calls `IsReconvergingDir`, `IsConjugateAlong` or any HP conclusion.

## Variation-level facts proved here

* `exists_coneFrame`: legal frames exist for every non-zero null `k` (Lorentz linear algebra);
* `coneDir_zero`, `coneDir_null`, `eventually_cCone_coneDir`: `k_F(0) = k`, `k_F(w)` is null, and
  future causal near `w = 0`;
* `coneFamily_goodPt`: every `(0,t)`, `t ∈ D`, is a good point of the two-parameter family (open
  family domain, `C^∞` in a chart) — no completeness, no uniform time box;
* `coneJ_jacobi`: `J_j` is a Jacobi field on the whole maximal domain with `J_j(0) = 0`,
  `D_tJ_j(0) = f₀_j` (from `geodFamily_jacobi`; nothing is chosen);
* `rep_coneJ_chart`: in any atlas chart around `G(t)` the angular derivative is the chart
  derivative of the slice (coordinate compatibility).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- **Cone direction** `k_F(w) = k + Σ_j w_j f₀_j + (Σ_j w_j²/2) l₀`. -/
noncomputable def coneDir (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ) : E :=
  k + ∑ j, w j • f₀ j + ((∑ j, w j ^ 2) / 2) • l₀

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Legal normalised initial null frame** `(k, l₀, f₀)` at `p` (preferred chart at `p`). -/
structure IsConeFrame (p : X) (k l₀ : E) (f₀ : Fin 2 → E) : Prop where
  null_k : (S.met p).g (chartAt E p p) k k = 0
  null_l : (S.met p).g (chartAt E p p) l₀ l₀ = 0
  cross : (S.met p).g (chartAt E p p) k l₀ = -1
  perp_k : ∀ j, (S.met p).g (chartAt E p p) k (f₀ j) = 0
  perp_l : ∀ j, (S.met p).g (chartAt E p p) l₀ (f₀ j) = 0
  orthonormal : ∀ i j, (S.met p).g (chartAt E p p) (f₀ i) (f₀ j) = if i = j then 1 else 0

/-- **The actual point-cone family** `Ψ_F(w,t) = geodAt p (k_F(w)) t`. -/
noncomputable def coneFamily (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (q : (Fin 2 → ℝ) × ℝ) : X :=
  S.geodAt p (coneDir k l₀ f₀ q.1) q.2

/-- The `j`-th coordinate slice `(s,t) ↦ Ψ_F(s e_j, t)`. -/
noncomputable def coneSlice (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) (q : ℝ × ℝ) : X :=
  S.coneFamily p k l₀ f₀ (Pi.single j q.1, q.2)

/-- **The actual angular derivative** `J_j(t) = ∂_s|₀ Ψ_F(s e_j, t)` (preferred chart at
`Ψ_F(0,t)`). -/
noncomputable def coneJ (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) : ℝ → E :=
  varField (S.coneSlice p k l₀ f₀ j)

/-- **Gram matrix** `B_ij(t) = g(J_i(t), J_j(t))` along `G = geodAt p k`. -/
noncomputable def coneGram (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => S.gA (S.geodAt p k) (S.coneJ p k l₀ f₀ i) (S.coneJ p k l₀ f₀ j) t

/-- **Cross-sectional area density** `a(t) = √det B(t)`. -/
noncomputable def coneArea (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  Real.sqrt (S.coneGram p k l₀ f₀ t).det

/-- **Expansion** `Θ(t) = (log a)'(t)` (geometric only at regular points `t ∈ D`, `a(t) > 0`). -/
noncomputable def coneTheta (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (S.coneArea p k l₀ f₀ s)) t

/-- **Area reconvergence before the first caustic**, in the frame `(l₀, f₀)`. -/
def AreaReconvergingWith (p : X) (k l₀ : E) (f₀ : Fin 2 → E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ∈ S.geodDom p k ∧
    (∀ s, 0 < s → s ≤ b → s ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ s) ∧
    0 < S.coneTheta p k l₀ f₀ a ∧ S.coneTheta p k l₀ f₀ b < 0

/-- **Area reconvergence of the light cone of `p` in the direction `k`**: for some legal frame. -/
def AreaReconvergingDir (p : X) (k : E) : Prop :=
  ∃ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ ∧ S.AreaReconvergingWith p k l₀ f₀

/-- **Future area-reconverging light cone at `p`**: every future null direction. -/
def IsFutureAreaReconvergingCone (p : X) : Prop :=
  ∀ k : E, S.CCone p k → (S.met p).g (chartAt E p p) k k = 0 → S.AreaReconvergingDir p k

/-- **Past area-reconverging light cone at `p`** (time reverse; the parameter grows to the past). -/
def IsPastAreaReconvergingCone (p : X) : Prop := S.rev.IsFutureAreaReconvergingCone p

/-! ### Variation-level facts -/

variable {S}

theorem _root_.SingularityLab.Geometry.coneDir_zero (k l₀ : E) (f₀ : Fin 2 → E) :
    coneDir k l₀ f₀ 0 = k := by
  simp [coneDir]

theorem _root_.SingularityLab.Geometry.coneDir_single (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2)
    (s : ℝ) : coneDir k l₀ f₀ (Pi.single j s) = k + s • f₀ j + (s ^ 2 / 2) • l₀ := by
  fin_cases j <;> simp [coneDir, Pi.single_apply]

theorem _root_.SingularityLab.Geometry.contDiff_coneDir (k l₀ : E) (f₀ : Fin 2 → E) :
    ContDiff ℝ (⊤ : ℕ∞) (coneDir k l₀ f₀) := by
  unfold coneDir
  fun_prop

theorem _root_.SingularityLab.Geometry.trD_coneDir {e : OpenPartialHomeomorph X E} {p : X}
    (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ) :
    trD (chartAt E p) e p (coneDir k l₀ f₀ w) =
      coneDir (trD (chartAt E p) e p k) (trD (chartAt E p) e p l₀)
        (fun j => trD (chartAt E p) e p (f₀ j)) w := by
  simp [coneDir, map_add, map_smul]

/-- **Legal frames exist** for every non-zero null `k` (Lorentz linear algebra at `p`). -/
theorem exists_coneFrame {p : X} {k : E} (hnull : (S.met p).g (chartAt E p p) k k = 0)
    (hk0 : k ≠ 0) : ∃ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ := by
  have hdim : Module.finrank ℝ E = 2 + 1 + 1 := (Fact.out : Module.finrank ℝ E = 4)
  obtain ⟨l₀, f₀, hll, hkl, hkf, hlf, hff⟩ :=
    (S.met p).exists_null_frame_at (S.met_mem_U p) hnull hk0 hdim
  exact ⟨l₀, f₀, ⟨hnull, hll, hkl, hkf, hlf, hff⟩⟩

/-- **`k_F(w)` is null for every `w`.** -/
theorem IsConeFrame.coneDir_null {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (w : Fin 2 → ℝ) :
    (S.met p).g (chartAt E p p) (coneDir k l₀ f₀ w) (coneDir k l₀ f₀ w) = 0 := by
  have hU := S.met_mem_U p
  have hsym : ∀ u v, (S.met p).g (chartAt E p p) u v = (S.met p).g (chartAt E p p) v u :=
    fun u v => (S.met p).symm hU u v
  have hkk := hF.null_k
  have hll := hF.null_l
  have hkl := hF.cross
  have hlk : (S.met p).g (chartAt E p p) l₀ k = -1 := by rw [hsym]; exact hkl
  have hkf := hF.perp_k
  have hfk : ∀ j, (S.met p).g (chartAt E p p) (f₀ j) k = 0 := fun j => by rw [hsym]; exact hkf j
  have hlf := hF.perp_l
  have hfl : ∀ j, (S.met p).g (chartAt E p p) (f₀ j) l₀ = 0 := fun j => by
    rw [hsym]; exact hlf j
  have h00 : (S.met p).g (chartAt E p p) (f₀ 0) (f₀ 0) = 1 := by simpa using hF.orthonormal 0 0
  have h11 : (S.met p).g (chartAt E p p) (f₀ 1) (f₀ 1) = 1 := by simpa using hF.orthonormal 1 1
  have h01 : (S.met p).g (chartAt E p p) (f₀ 0) (f₀ 1) = 0 := by simpa using hF.orthonormal 0 1
  have h10 : (S.met p).g (chartAt E p p) (f₀ 1) (f₀ 0) = 0 := by simpa using hF.orthonormal 1 0
  simp only [coneDir, Fin.sum_univ_two, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hkk, hll, hkl, hlk, hkf, hfk, hlf, hfl, h00,
    h11, h01, h10]
  ring

/-- **`k_F(w)` is future causal near `w = 0`.** -/
theorem IsConeFrame.eventually_cCone {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hk : S.CCone p k) :
    ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), S.CCone p (coneDir k l₀ f₀ w) := by
  have hc : Continuous fun w => (S.met p).g (chartAt E p p) (S.timeAt p) (coneDir k l₀ f₀ w) :=
    ((S.met p).g (chartAt E p p) (S.timeAt p)).continuous.comp
      (contDiff_coneDir k l₀ f₀).continuous
  have h0 : (S.met p).g (chartAt E p p) (S.timeAt p) (coneDir k l₀ f₀ 0) < 0 := by
    rw [coneDir_zero]; exact hk.2.2
  filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with w hw
  refine ⟨fun h0 => ?_, (hF.coneDir_null w).le, hw⟩
  rw [h0, map_zero] at hw
  exact lt_irrefl _ hw

/-- Chart data of the two-parameter family in the preferred chart at `p`. -/
theorem dataPP_cone (p : X) (k l₀ : E) (f₀ : Fin 2 → E) :
    dataPP (chartAt E p) (fun w : Fin 2 → ℝ => (chartAt E p p, coneDir k l₀ f₀ w)) =
      fun _ => p :=
  funext fun _ => (chartAt E p).left_inv (mem_chart_source E p)

theorem dataVP_cone (p : X) (k l₀ : E) (f₀ : Fin 2 → E) :
    dataVP (chartAt E p) (fun w : Fin 2 → ℝ => (chartAt E p p, coneDir k l₀ f₀ w)) =
      coneDir k l₀ f₀ := by
  funext w
  simp only [dataVP, dataPP_cone]
  rw [trD_self (mem_chart_source E p)]
  rfl

/-- **Good points on the whole maximal domain**: every `(0,t)`, `t ∈ D`, has an open family
neighbourhood on which the family is defined and `C^∞` in an atlas chart. -/
theorem coneFamily_goodPt (S : LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) :
    ∀ t ∈ S.geodDom p k, S.GoodPtP (fun _ : Fin 2 → ℝ => p) (coneDir k l₀ f₀) (0, t) := by
  have h := S.geodFamilyP_good (chart_mem_atlas E p) (z := fun w : Fin 2 → ℝ =>
    (chartAt E p p, coneDir k l₀ f₀ w)) isOpen_univ (mem_univ 0)
    (contDiffOn_const.prodMk (contDiff_coneDir k l₀ f₀).contDiffOn)
    (fun _ _ => (chartAt E p).map_source (mem_chart_source E p))
  rw [dataPP_cone, dataVP_cone, coneDir_zero] at h
  exact h

/-- One-parameter chart data of the `j`-th slice. -/
theorem dataP_slice (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    dataP (chartAt E p) (fun s : ℝ => (chartAt E p p, coneDir k l₀ f₀ (Pi.single j s))) =
      fun _ => p :=
  funext fun _ => (chartAt E p).left_inv (mem_chart_source E p)

theorem dataV_slice (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    dataV (chartAt E p) (fun s : ℝ => (chartAt E p p, coneDir k l₀ f₀ (Pi.single j s))) =
      fun s => coneDir k l₀ f₀ (Pi.single j s) := by
  funext s
  simp only [dataV, dataP_slice]
  rw [trD_self (mem_chart_source E p)]
  rfl

theorem contDiff_slice_data (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => (chartAt E p p, coneDir k l₀ f₀ (Pi.single j s))) univ :=
  contDiffOn_const.prodMk (by
    rw [show (fun s : ℝ => coneDir k l₀ f₀ (Pi.single j s)) =
      fun s => k + s • f₀ j + (s ^ 2 / 2) • l₀ from funext (coneDir_single k l₀ f₀ j)]
    exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => k + s • f₀ j + (s ^ 2 / 2) • l₀).contDiffOn)

theorem slice_family_eq (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    (fun q : ℝ × ℝ => S.geodAt
        (dataP (chartAt E p) (fun s : ℝ => (chartAt E p p, coneDir k l₀ f₀ (Pi.single j s))) q.1)
        (dataV (chartAt E p) (fun s : ℝ => (chartAt E p p, coneDir k l₀ f₀ (Pi.single j s))) q.1)
        q.2) = S.coneSlice p k l₀ f₀ j := by
  rw [dataP_slice, dataV_slice]
  rfl

theorem coneSlice_zero (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) (t : ℝ) :
    S.coneSlice p k l₀ f₀ j (0, t) = S.geodAt p k t := by
  simp only [coneSlice, coneFamily, Pi.single_zero, coneDir_zero]

/-- The slice family has good points on the whole maximal domain (one parameter). -/
theorem coneSlice_goodPt (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    ∀ t ∈ S.geodDom p k, S.GoodPt (fun _ => p) (fun s => coneDir k l₀ f₀ (Pi.single j s)) (0, t) := by
  have h := S.geodFamily_good (chart_mem_atlas E p) isOpen_univ (mem_univ 0)
    (contDiff_slice_data p k l₀ f₀ j)
    (fun _ _ => (chartAt E p).map_source (mem_chart_source E p))
  rw [dataP_slice, dataV_slice] at h
  simp only [Pi.single_zero, coneDir_zero] at h
  exact h

theorem hasDerivAt_coneDir_single (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => coneDir k l₀ f₀ (Pi.single j s)) (f₀ j) 0 := by
  have h : HasDerivAt (fun s : ℝ => k + s • f₀ j + (s ^ 2 / 2) • l₀)
      ((1 : ℝ) • f₀ j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l₀) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (f₀ j)).const_add k).add
      (((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).smul_const l₀)
  have hv : (1 : ℝ) • f₀ j + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) / 2) • l₀ = f₀ j := by norm_num
  rw [hv] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  exact coneDir_single k l₀ f₀ j s

/-- **The angular derivative is a Jacobi field on the whole maximal domain** with point-source
initial data `J_j(0) = 0`, `D_tJ_j(0) = f₀_j` (`geodFamily_jacobi`; no Jacobi field is chosen). -/
theorem coneJ_jacobi (S : LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E)
    (j : Fin 2) :
    S.IsJacobiAlong (S.geodAt p k) (S.coneJ p k l₀ f₀ j) (S.geodDom p k) ∧
      S.coneJ p k l₀ f₀ j 0 = 0 ∧ S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j) 0 = f₀ j := by
  obtain ⟨hJ, h0, h1⟩ := S.geodFamily_jacobi (chart_mem_atlas E p) isOpen_univ (mem_univ 0)
    (contDiff_slice_data p k l₀ f₀ j)
    (fun _ _ => (chartAt E p).map_source (mem_chart_source E p))
  rw [slice_family_eq] at hJ h0 h1
  rw [dataP_slice, dataV_slice] at hJ h0 h1
  simp only [Pi.single_zero, coneDir_zero] at hJ h0 h1
  have hG0 : S.geodAt p k 0 = p := (S.geodAt_spec p k).2.1
  refine ⟨hJ, ?_, ?_⟩
  · have : rep (chartAt E p) (S.geodAt p k) (S.coneJ p k l₀ f₀ j) 0 = S.coneJ p k l₀ f₀ j 0 := by
      simp only [rep, hG0]
      rw [trD_self (mem_chart_source E p)]
      rfl
    rw [← this]
    exact h0.trans (by simp)
  · have : rep (chartAt E p) (S.geodAt p k) (S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j)) 0 =
        S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j) 0 := by
      simp only [rep, hG0]
      rw [trD_self (mem_chart_source E p)]
      rfl
    rw [← this]
    refine h1.trans ?_
    simp only [LorentzMetric.covD, deriv_const', map_zero, zero_apply,
      add_zero]
    exact (hasDerivAt_coneDir_single k l₀ f₀ j).deriv

/-- The slice through `(0,t)`, `t ∈ D`, is a differentiable curve at `s = 0`, with values in any
chart around `G(t)` near `s = 0`. -/
theorem coneSlice_curveDiffAt {p : X} {k l₀ : E} {f₀ : Fin 2 → E} (j : Fin 2) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    CurveDiffAt (E := E) (fun s => S.coneSlice p k l₀ f₀ j (s, t)) 0 := by
  obtain ⟨e, he, W, hW, hqW, hmem, hsm⟩ := S.coneSlice_goodPt p k l₀ f₀ j t ht
  have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => e (S.geodAt p (coneDir k l₀ f₀
      (Pi.single j q.1)) q.2)) (0, t) :=
    (hsm.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp)
  have hsd := hasDerivAt_slice_fst hFd
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ((s, t) : ℝ × ℝ) ∈ W :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds hqW)
  have hcont : ContinuousAt (fun s => S.coneSlice p k l₀ f₀ j (s, t)) 0 := by
    have h1 : ContinuousAt (fun s => e.symm (e (S.geodAt p (coneDir k l₀ f₀
        (Pi.single j s)) t))) 0 :=
      ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (e.map_source (hmem _ hqW).2))
        hsd.continuousAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    exact (e.left_inv (hmem _ hs).2).symm
  exact curveDiffAt_of_chart hcont he (hmem _ hqW).2 hsd.differentiableAt

/-- **Coordinate compatibility of the angular derivative**: in any atlas chart around `G(t)`,
the chart representative of `J_j(t)` is the chart derivative of the slice. -/
theorem rep_coneJ_chart {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {t : ℝ} (ht : t ∈ S.geodDom p k) (hte : S.geodAt p k t ∈ e.source)
    (j : Fin 2) :
    rep e (S.geodAt p k) (S.coneJ p k l₀ f₀ j) t =
      deriv (fun s => e (S.coneSlice p k l₀ f₀ j (s, t))) 0 := by
  have hcd := S.coneSlice_curveDiffAt (l₀ := l₀) (f₀ := f₀) j ht
  have h0 := S.coneSlice_zero p k l₀ f₀ j t
  have hte' : (fun s => S.coneSlice p k l₀ f₀ j (s, t)) 0 ∈ e.source := by
    simp only [h0]; exact hte
  rw [deriv_chart hcd he hte']
  simp only [rep, coneJ, varField, h0]

/-- **Chart independence of the initial data**: writing `k, l₀, f₀` in any atlas chart `e` at
`p` and building the family from these chart data gives the same family. -/
theorem coneFamily_chart_data (S : LorentzSpacetime E X) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source) (k l₀ : E) (f₀ : Fin 2 → E) :
    (fun q : (Fin 2 → ℝ) × ℝ =>
        S.geodAt (dataPP e (fun w => (e p, trD (chartAt E p) e p (coneDir k l₀ f₀ w))) q.1)
          (dataVP e (fun w => (e p, trD (chartAt E p) e p (coneDir k l₀ f₀ w))) q.1) q.2) =
      S.coneFamily p k l₀ f₀ := by
  have hP : ∀ w, dataPP e (fun w => (e p, trD (chartAt E p) e p (coneDir k l₀ f₀ w))) w = p :=
    fun _ => e.left_inv hp
  funext q
  simp only [coneFamily, dataVP, hP]
  rw [trD_inv (chart_mem_atlas E p) he (mem_chart_source E p) hp]

end LorentzSpacetime

end SingularityLab.Geometry
