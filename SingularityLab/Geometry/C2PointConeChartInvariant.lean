import SingularityLab.Geometry.C2PointConeFrameInvariant

/-!
Actual coordinate interpretation of the angular
cone derivatives and Gram area. The exact same physical angular family is
constructed from transported initial data in every atlas chart. At every
ACTUAL legal time, Gram entries are the chart metric paired with real chart
derivatives of its angular slices. No global chart/source assumption is made.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology ContinuousLinearMap MatrixODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Pure linear covariance of the explicit angular direction map. -/
theorem trD_c2PointConeDirection {e : OpenPartialHomeomorph X E} {p : X}
    (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ) :
    trD (chartAt E p) e p (c2PointConeDirection k l₀ f₀ w) =
      c2PointConeDirection (trD (chartAt E p) e p k) (trD (chartAt E p) e p l₀)
        (fun j => trD (chartAt E p) e p (f₀ j)) w := by
  simp [c2PointConeDirection, map_add, map_smul]

namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Actual initial-data covariance: even the chosen maximal family is literally
the same after transporting the input vector by the true chart derivative. -/
theorem c2PointConeFamily_chart_data {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {p : X} (hp : p ∈ e.source)
    (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ) :
    S.famC e 0 (e p,
      c2PointConeDirection (trD (chartAt E p) e p k) (trD (chartAt E p) e p l₀)
        (fun j => trD (chartAt E p) e p (f₀ j)) w) =
      S.c2PointConeFamily p k l₀ f₀ w := by
  have hd : c2PointConeDirection (trD (chartAt E p) e p k)
      (trD (chartAt E p) e p l₀) (fun j => trD (chartAt E p) e p (f₀ j)) w =
      trD (chartAt E p) e p (c2PointConeDirection k l₀ f₀ w) :=
    (trD_c2PointConeDirection k l₀ f₀ w).symm
  rw [c2PointConeFamily_eq_maxGeo]
  change S.maxGeo (e.symm (e p)) (trD e (chartAt E (e.symm (e p))) (e.symm (e p))
    (c2PointConeDirection (trD (chartAt E p) e p k) (trD (chartAt E p) e p l₀)
      (fun j => trD (chartAt E p) e p (f₀ j)) w)) 0 = _
  rw [e.left_inv hp, hd,
    trD_inv (chart_mem_atlas E p) he (mem_chart_source E p) hp]

/-- Every fixed-time angular slice is an ACTUAL differentiable manifold curve
at the central ray, for every time in the actual maximal domain. -/
theorem c2PointConeAngularSlice_curveDiffAt {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (j : Fin 2) {t : ℝ} (ht : t ∈ S.maxDom p k 0) :
    CurveDiffAt (E := E) (fun s : ℝ => S.c2PointConeFamily p k l₀ f₀ (Pi.single j s) t) 0 := by
  let e₀ : OpenPartialHomeomorph X E := chartAt E p
  let zc : ℝ → E × E := fun s => (e₀ p, c2PointConeDirection k l₀ f₀ (Pi.single j s))
  let γ : ℝ → X := fun s => S.c2PointConeFamily p k l₀ f₀ (Pi.single j s) t
  let e : OpenPartialHomeomorph X E := chartAt E (S.maxGeo p k 0 t)
  have h0 : zc 0 = (e₀ p, k) := by simp [zc, c2PointConeDirection_zero]
  have hzc : ContDiff ℝ 1 zc := by
    have heq : zc = fun s : ℝ => (e₀ p, k + s • f₀ j + (s ^ 2 / 2) • l₀) :=
      funext fun s => congrArg (fun v : E => (e₀ p, v))
        (c2PointConeDirection_single k l₀ f₀ j s)
    rw [heq]
    fun_prop
  have hbase : S.famC e₀ 0 (e₀ p, k) = S.maxGeo p k 0 := c2_famC_preferred_point p k
  have hγ0 : γ 0 = S.maxGeo p k 0 t := by
    change S.c2PointConeFamily p k l₀ f₀ (Pi.single j 0) t = _
    rw [Pi.single_zero, c2PointConeFamily_zero]
  have hL : S.LocRep e₀ 0 t (e₀ p, k) := c2PointCone_locRep p k ht
  have hsrc : S.famC e₀ 0 (e₀ p, k) t ∈ e.source := by
    rw [hbase]
    exact mem_chart_source E _
  have hc : ContinuousAt γ 0 := by
    change ContinuousAt (fun s => S.famC e₀ 0 (zc s) t) 0
    exact hL.continuousAt_slice.comp_of_eq hzc.continuous.continuousAt h0
  have hvar := hL.variation (chart_mem_atlas E _) hsrc
    (by norm_num : (0 : ℝ) < 1) hzc.contDiffOn h0
  have hchart := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 hvar.2.1
  have hd : DifferentiableAt ℝ (fun s => e (γ s)) 0 := hchart.differentiableAt
  have hs : γ 0 ∈ e.source := by rw [hγ0]; exact mem_chart_source E _
  exact curveDiffAt_of_chart hc (chart_mem_atlas E _) hs hd

/-- True chart representative of the actual angular derivative equals the real
chart derivative of the actual angular slice. -/
theorem rep_c2PointConeAngularJ_chart {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hte : S.maxGeo p k 0 t ∈ e.source) (j : Fin 2) :
    rep e (S.maxGeo p k 0) (S.c2PointConeAngularJ p k l₀ f₀ j) t =
      deriv (fun s : ℝ => e (S.c2PointConeFamily p k l₀ f₀ (Pi.single j s) t)) 0 := by
  have hcd := c2PointConeAngularSlice_curveDiffAt (S := S) (l₀ := l₀) (f₀ := f₀) j ht
  have h0 : S.c2PointConeFamily p k l₀ f₀ (Pi.single j 0) t = S.maxGeo p k 0 t := by
    rw [Pi.single_zero, c2PointConeFamily_zero]
  have hsrc : (fun s : ℝ => S.c2PointConeFamily p k l₀ f₀ (Pi.single j s) t) 0 ∈ e.source := by
    change S.c2PointConeFamily p k l₀ f₀ (Pi.single j 0) t ∈ e.source
    rw [h0]
    exact hte
  rw [deriv_chart hcd he hsrc]
  simp only [rep, c2PointConeAngularJ, varField, h0]

/-- In ANY actual atlas chart around this legal ray point, its cone Gram matrix
is the true chart metric of the actual angular chart derivatives. -/
theorem c2PointConeGram_chart {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ}
    (ht : t ∈ S.maxDom p k 0) (hte : S.maxGeo p k 0 t ∈ e.source) (i j : Fin 2) :
    S.c2PointConeGram p k l₀ f₀ t i j =
      (S.metric e he).g (e (S.maxGeo p k 0 t))
        (deriv (fun s : ℝ => e (S.c2PointConeFamily p k l₀ f₀ (Pi.single i s) t)) 0)
        (deriv (fun s : ℝ => e (S.c2PointConeFamily p k l₀ f₀ (Pi.single j s) t)) 0) := by
  rw [c2PointConeGram, S.gA_chart he hte,
    rep_c2PointConeAngularJ_chart he ht hte i, rep_c2PointConeAngularJ_chart he ht hte j]

end LorentzSpacetimeC2
end SingularityLab.Geometry
