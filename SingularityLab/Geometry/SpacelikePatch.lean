import SingularityLab.Geometry.FocalExit

/-!
# SG-04 B: embedded spacelike submanifold patches

`SpacelikePatch S Sg F`: a local parametrisation of a subset `Sg ⊆ X` by an open set `V` of a
parameter space `F`, read in a fixed atlas chart `e`: a smooth map `φ : V → e.target` with
spacelike induced metric (`g(Dφ u, Dφ u) > 0` for `u ≠ 0`, hence an immersion), whose image is
`Sg ∩ U` for an open `U ⊆ X`, and which is a homeomorphism onto its image (continuous left inverse
`ψ` on `φ(V)`).  A boundaryless embedded spacelike submanifold of dimension `dim F` is a set
covered by such patches (`IsSpacelikeSubmanifold`); `dim F = 2` gives the surfaces of the trapped
surface condition, `dim F = 3` spacelike hypersurfaces.

Local tools proved here:

* `lcChartOf`: local causal charts in any prescribed atlas chart;
* `UNData.hasFDerivAt_Φ_diag`: `DΦ(x₀,x₀)(a,b) = b − a` for the inverse exponential of the uniform
  normal data (used for first-order arguments near the surface);
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}

/-- **Derivative of the uniform inverse exponential on the diagonal**: `DΦ(x₀,x₀)(a,b) = b − a`. -/
theorem UNData.hasFDerivAt_Φ_diag {x₀ : E} (D : M.UNData x₀) :
    HasFDerivAt (fun q : E × E => D.Φ q.1 q.2)
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x₀, x₀) := by
  have hx₀ : x₀ ∈ Metric.ball x₀ D.r := Metric.mem_ball_self D.r_pos
  have hxU : x₀ ∈ M.U := D.mem_U (D.ball_r_sub hx₀)
  have hd := ((D.contDiffAt_Φ hx₀ hx₀).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun q : E × E => D.Φ q.1 q.2) (x₀, x₀)
  have h1 : ∀ v, L (v, v) = 0 := by
    intro v
    have hdiag : HasFDerivAt (fun x => D.Φ x x)
        (L.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) x₀ :=
      HasFDerivAt.comp (g := fun q : E × E => D.Φ q.1 q.2) (f := fun x : E => (x, x)) x₀ hd
        ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_id x₀))
    have hzero : (fun x => D.Φ x x) =ᶠ[𝓝 x₀] fun _ => (0 : E) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀) fun x hx => D.Φ_self hx
    have h0 : HasFDerivAt (fun x => D.Φ x x) (0 : E →L[ℝ] E) x₀ :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x₀).congr_of_eventuallyEq hzero
    have := congrArg (fun T : E →L[ℝ] E => T v) (hdiag.unique h0)
    simpa using this
  have h2 : ∀ w, L (0, w) = w := by
    intro w
    have hsl : HasFDerivAt (fun y => D.Φ x₀ y) (L.comp (ContinuousLinearMap.inr ℝ E E)) x₀ :=
      HasFDerivAt.comp (g := fun q : E × E => D.Φ q.1 q.2) (f := fun y : E => (x₀, y)) x₀ hd
        ((hasFDerivAt_const x₀ x₀).prodMk (hasFDerivAt_id x₀))
    have hexp : (fun y => M.expC x₀ (D.Φ x₀ y)) =ᶠ[𝓝 x₀] id :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx₀) fun y hy => D.exp_Φ x₀ hx₀ y hy
    have hfl : ((1 : ℝ), (x₀, D.Φ x₀ x₀)) ∈ M.flowDom := D.flowDom_Φ hx₀ hx₀
    have hE := (differentiableAt_expC_right hfl).hasFDerivAt
    have hcomp := hE.comp x₀ hsl
    have hid := (hasFDerivAt_id (𝕜 := ℝ) x₀).congr_of_eventuallyEq hexp
    have := congrArg (fun T : E →L[ℝ] E => T w) (hcomp.unique hid)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, D.Φ_self hx₀,
      fderiv_expC_zero hxU, ContinuousLinearMap.id_apply] at this
    exact this
  have hL : L = ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    have hab : ((a, b) : E × E) = (a, a) + (0, b - a) := by simp
    rw [hab, map_add, h1, h2]
    simp
  rw [← hL]; exact hd

end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- **Embedded spacelike patch** of `Sg ⊆ X` with parameter space `F`, read in an atlas chart. -/
structure SpacelikePatch (Sg : Set X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  e : OpenPartialHomeomorph X E
  he : e ∈ atlas E X
  V : Set F
  isOpen_V : IsOpen V
  φ : F → E
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  mem_target : ∀ y ∈ V, φ y ∈ e.target
  spacelike : ∀ y ∈ V, ∀ u : F, u ≠ 0 →
    0 < (S.metric e he).g (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y u)
  U : Set X
  isOpen_U : IsOpen U
  image : Sg ∩ U = e.symm '' (φ '' V)
  ψ : E → F
  cont_ψ : ContinuousOn ψ (φ '' V)
  left_inv : ∀ y ∈ V, ψ (φ y) = y

/-- **Boundaryless embedded spacelike submanifold** modelled on `F`: every point has a patch. -/
def IsSpacelikeSubmanifold (Sg : Set X) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Prop :=
  ∀ x ∈ Sg, ∃ P : S.SpacelikePatch Sg F, x ∈ P.U

variable {S}

namespace SpacelikePatch

variable {Sg : Set X} (P : S.SpacelikePatch Sg F)

theorem mem_Sg {y : F} (hy : y ∈ P.V) : P.e.symm (P.φ y) ∈ Sg := by
  have : P.e.symm (P.φ y) ∈ Sg ∩ P.U := by rw [P.image]; exact ⟨P.φ y, ⟨y, hy, rfl⟩, rfl⟩
  exact this.1

theorem mem_U {y : F} (hy : y ∈ P.V) : P.e.symm (P.φ y) ∈ P.U := by
  have : P.e.symm (P.φ y) ∈ Sg ∩ P.U := by rw [P.image]; exact ⟨P.φ y, ⟨y, hy, rfl⟩, rfl⟩
  exact this.2

theorem mem_source {y : F} (hy : y ∈ P.V) : P.e.symm (P.φ y) ∈ P.e.source :=
  P.e.map_target (P.mem_target y hy)

theorem e_symm {y : F} (hy : y ∈ P.V) : P.e (P.e.symm (P.φ y)) = P.φ y :=
  P.e.right_inv (P.mem_target y hy)

/-- Every point of `Sg ∩ U` is `e⁻¹(φ(y))` for the parameter `y = ψ(e x)`. -/
theorem param {x : X} (hx : x ∈ Sg) (hxU : x ∈ P.U) :
    P.ψ (P.e x) ∈ P.V ∧ P.e.symm (P.φ (P.ψ (P.e x))) = x ∧ P.φ (P.ψ (P.e x)) = P.e x := by
  have : x ∈ P.e.symm '' (P.φ '' P.V) := by rw [← P.image]; exact ⟨hx, hxU⟩
  obtain ⟨w, ⟨y, hy, rfl⟩, rfl⟩ := this
  rw [P.e_symm hy, P.left_inv y hy]
  exact ⟨hy, rfl, rfl⟩

theorem mem_U_metric {y : F} (hy : y ∈ P.V) : P.φ y ∈ (S.metric P.e P.he).U := by
  rw [S.domain]; exact P.mem_target y hy

end SpacelikePatch

theorem exists_lcChart_data {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) : ∃ D : (S.metric e he).UNData (e p),
      ∀ y ∈ Metric.ball (e p) D.r, S.ChartT e he y (S.timeField e he (e p)) := by
  have hpt : e p ∈ e.target := e.map_source hp
  have hU : e p ∈ (S.metric e he).U := by rw [S.domain]; exact hpt
  obtain ⟨D₀⟩ := LorentzMetric.exists_UNData hU
  set T₀ := S.timeField e he (e p)
  have hT₀ : S.ChartT e he (e p) T₀ := ⟨timeField_neg hpt, timeField_neg hpt⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_chartT he) (e p, T₀) ⟨hpt, hT₀⟩
  set r' := min D₀.r ε
  have hr' : 0 < r' := lt_min D₀.r_pos hε
  refine ⟨D₀.shrink r' hr' (min_le_left _ _), fun y hy => ?_⟩
  have : (y, T₀) ∈ Metric.ball (e p, T₀) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt ((Metric.mem_ball.1 hy).trans_le (min_le_right _ _)) hε
  exact (hball this).2

/-- **A local causal chart in a prescribed atlas chart** (`(lcChartOf he hp).e = e` by
definition). -/
noncomputable def lcChartOf {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) : S.LCChart p :=
  ⟨e, he, hp, Classical.choose (S.exists_lcChart_data he hp),
    Classical.choose_spec (S.exists_lcChart_data he hp)⟩

end LorentzSpacetime

end SingularityLab.Geometry
