import SingularityLab.Geometry.C2ExpDomain

/-!
# SG-26 M2: the two-point `C¹` local inverse of the actual endpoint map (§5)

On the common actual domain of M1 the two-point map `endPair (x,v) = (x, expRead x v)` is actual
`C¹` with the actual shear derivative at `(x₀, 0)` (an actual continuous linear equivalence).
Mathlib's `C¹` inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) gives an
actual local homeomorphism `P` equal to `endPair` on its source; the actual fibre derivative
`D_v expRead` is continuous and equals `id` at `(x₀, 0)`, so it is an actual continuous linear
equivalence on a smaller product ball (openness of invertible maps).  The log is the transparent
projection `Φ x y = (P.symm (x, y)).2`; its `C¹` regularity is `contDiffAt_symm` at points with
an actual invertible derivative (`endPair_equiv`), its diagonal derivative is
`hasFDerivAt_symm` at the actual shear, and the local uniqueness range is `P.left_inv`.
Nothing about `Φ`, the radii or invertibility is assumed.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two-point derivative `(ξ, η) ↦ (ξ, A(ξ, η))` with invertible fibre part `A ∘ inr` is an
actual continuous linear equivalence. -/
theorem prod_fst_equiv (A : E × E →L[ℝ] E) (L : E ≃L[ℝ] E)
    (hL : (L : E →L[ℝ] E) = A.comp (ContinuousLinearMap.inr ℝ E E)) :
    ∃ M : (E × E) ≃L[ℝ] (E × E),
      (M : E × E →L[ℝ] E × E) = (ContinuousLinearMap.fst ℝ E E).prod A := by
  have hsplit : ∀ a b : E, A (a, b) = A (a, 0) + L b := fun a b => by
    have hb : L b = A (0, b) := by
      have h := congrArg (fun f : E →L[ℝ] E => f b) hL
      simpa using h

    rw [hb, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ E E).prod A)
    ((ContinuousLinearMap.fst ℝ E E).prod ((L.symm : E →L[ℝ] E).comp
      (ContinuousLinearMap.snd ℝ E E - A.comp ((ContinuousLinearMap.inl ℝ E E).comp
        (ContinuousLinearMap.fst ℝ E E))))) (fun w => ?_) (fun w => ?_), rfl⟩
  · show ((w.1, L.symm (A (w.1, w.2) - A (w.1, 0))) : E × E) = w
    rw [hsplit w.1 w.2, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  · show ((w.1, A (w.1, L.symm (w.2 - A (w.1, 0)))) : E × E) = w
    rw [hsplit, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable {S : LorentzSpacetimeC2 E X}

/-- **§5 core**: one tube radius `ρ`, a radius `r` and the projected IFT log `Φ` with all
`ExpLogProps`. -/
theorem exists_log {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) :
    ∃ (ρ r : ℝ) (Φ : E → E → E), 0 < ρ ∧ Metric.ball (e p) ρ ⊆ e.target ∧
      (∀ x ∈ Metric.ball (e p) ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ∀ t ∈ Icc (-1 : ℝ) 2,
        S.LocRep e 0 t (x, v) ∧ S.famC e 0 (x, v) t ∈ e.source) ∧
      SG26Spec.ExpLogProps S e (e p) ρ r Φ := by
  obtain ⟨ρ₀, hρ₀, htar₀, hT₀⟩ := exists_tube_ball (S := S) he hp
  set x₀ := e p with hx₀
  have hD₀ := domainProps_of_tube (S := S) he htar₀ hT₀
  have hZ₀ := zeroProps_of_tube (S := S) he htar₀ hT₀ hρ₀
  obtain ⟨Lsh, hLsh, hLshs⟩ := hZ₀.2
  have hB₀o : IsOpen (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hz₀ : ((x₀, 0) : E × E) ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀ :=
    ⟨Metric.mem_ball_self hρ₀, Metric.mem_ball_self hρ₀⟩
  have hRC : ContDiffOn ℝ 1 (fun z : E × E => S.expRead e z.1 z.2)
      (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) := hD₀.2.2.2.2
  have hFC : ContDiffOn ℝ 1 (S.endPair e) (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    contDiffOn_fst.prodMk hRC
  have hJd : ∀ z ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀,
      HasFDerivAt (fun z : E × E => S.expRead e z.1 z.2)
        (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z) z := fun z hz =>
    ((hRC.contDiffAt (hB₀o.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hF' : HasFDerivAt (S.endPair e) (Lsh : E × E →L[ℝ] E × E) (x₀, 0) := by
    rw [hLsh]
    exact (hZ₀.1 x₀ (Metric.mem_ball_self hρ₀)).2.2.2.2
  have hstrict : HasStrictFDerivAt (S.endPair e) (Lsh : E × E →L[ℝ] E × E) (x₀, 0) :=
    (hFC.contDiffAt (hB₀o.mem_nhds hz₀)).hasStrictFDerivAt' hF' one_ne_zero
  set P := hstrict.toOpenPartialHomeomorph (S.endPair e) with hP
  have hPF : (P : E × E → E × E) = S.endPair e := hstrict.toOpenPartialHomeomorph_coe
  have hz₀P : ((x₀, 0) : E × E) ∈ P.source := hstrict.mem_toOpenPartialHomeomorph_source
  -- the actual fibre derivative
  have hDc : ContinuousOn (fun z : E × E =>
      (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ E E))
      (Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).continuous.comp_continuousOn
      (hRC.continuousOn_fderiv_of_isOpen hB₀o le_rfl)
  have hDz₀ : (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) (x₀, 0)).comp
      (ContinuousLinearMap.inr ℝ E E) = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    rw [(hZ₀.1 x₀ (Metric.mem_ball_self hρ₀)).2.2.1.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    simp
  set N₁ : Set (E × E) := P.source ∩ ((Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀) ∩
    (fun z : E × E => (fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) z).comp
      (ContinuousLinearMap.inr ℝ E E)) ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) with hN₁
  have hN₁o : IsOpen N₁ :=
    P.open_source.inter (hDc.isOpen_inter_preimage hB₀o ContinuousLinearEquiv.isOpen)
  have hz₀N₁ : ((x₀, 0) : E × E) ∈ N₁ := ⟨hz₀P, hz₀, ContinuousLinearEquiv.refl ℝ E, hDz₀.symm⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hN₁o _ hz₀N₁
  set ρ := min ε ρ₀ with hρ_def
  have hρ : 0 < ρ := lt_min hε hρ₀
  have hρρ₀ : ρ ≤ ρ₀ := min_le_right _ _
  have hprod : ∀ x ∈ Metric.ball x₀ ρ, ∀ v ∈ Metric.ball (0 : E) ρ, ((x, v) : E × E) ∈ N₁ := by
    intro x hx v hv
    apply hεN
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.1 hv) (min_le_left _ _))
  have hfib : ∀ x ∈ Metric.ball x₀ ρ₀, ∀ v ∈ Metric.ball (0 : E) ρ₀,
      HasFDerivAt (S.expRead e x) ((fderiv ℝ (fun z : E × E => S.expRead e z.1 z.2) (x, v)).comp
        (ContinuousLinearMap.inr ℝ E E)) v := by
    intro x hx v hv
    have hin : HasFDerivAt (fun w : E => ((x, w) : E × E)) (ContinuousLinearMap.inr ℝ E E) v :=
      (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
    exact HasFDerivAt.comp (g := fun z : E × E => S.expRead e z.1 z.2) v (hJd (x, v) ⟨hx, hv⟩) hin
  -- the target neighbourhood
  have hx₀b : x₀ ∈ Metric.ball x₀ ρ₀ := Metric.mem_ball_self hρ₀
  have hFz₀ : S.endPair e (x₀, 0) = (x₀, x₀) := by
    show ((x₀, S.expRead e x₀ 0) : E × E) = (x₀, x₀)
    rw [(hZ₀.1 x₀ hx₀b).2.1]
  have hPs₀ : P.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hFz₀, ← hPF]
    exact P.left_inv hz₀P
  have hN₂o : IsOpen (P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ)) :=
    P.isOpen_inter_preimage_symm (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hx₀N₂ : ((x₀, x₀) : E × E) ∈ P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ
      Metric.ball (0 : E) ρ) := by
    refine ⟨?_, ?_⟩
    · rw [← hFz₀, ← hPF]
      exact P.map_source hz₀P
    · rw [mem_preimage, hPs₀]
      exact ⟨Metric.mem_ball_self hρ, Metric.mem_ball_self hρ⟩
  obtain ⟨ε₂, hε₂, hε₂N⟩ := Metric.isOpen_iff.1 hN₂o _ hx₀N₂
  set r := min ε₂ ρ with hr_def
  have hr : 0 < r := lt_min hε₂ hρ
  have hrρ : r ≤ ρ := min_le_right _ _
  have htarg : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ((x, y) : E × E) ∈ P.target ∩ P.symm ⁻¹' (Metric.ball x₀ ρ ×ˢ Metric.ball (0 : E) ρ) := by
    intro x hx y hy
    apply hε₂N
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_left _ _))
  have hsymm : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      P.symm (x, y) = (x, (P.symm (x, y)).2) ∧ S.expRead e x (P.symm (x, y)).2 = y ∧
        (P.symm (x, y)).2 ∈ Metric.ball (0 : E) ρ := by
    intro x hx y hy
    obtain ⟨hT, hB⟩ := htarg x hx y hy
    have hR := P.right_inv hT
    rw [hPF] at hR
    have h1 : (P.symm (x, y)).1 = x := congrArg Prod.fst hR
    have h2 : S.expRead e (P.symm (x, y)).1 (P.symm (x, y)).2 = y := congrArg Prod.snd hR
    rw [h1] at h2
    exact ⟨Prod.ext h1 rfl, h2, hB.2⟩
  have hball : ∀ {x : E}, x ∈ Metric.ball x₀ ρ → x ∈ Metric.ball x₀ ρ₀ :=
    fun hx => Metric.ball_subset_ball hρρ₀ hx
  have hball0 : ∀ {v : E}, v ∈ Metric.ball (0 : E) ρ → v ∈ Metric.ball (0 : E) ρ₀ :=
    fun hv => Metric.ball_subset_ball hρρ₀ hv
  have hballr : ∀ {x : E}, x ∈ Metric.ball x₀ r → x ∈ Metric.ball x₀ ρ :=
    fun hx => Metric.ball_subset_ball hrρ hx
  refine ⟨ρ, r, fun x y => (P.symm (x, y)).2, hρ, fun y hy => htar₀ (hball hy),
    fun x hx v hv t ht => hT₀ x (hball hx) v (hball0 hv) t ht, hr, hrρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- fibre injectivity and actual invertible fibre derivative
    intro x hx
    refine ⟨fun v hv v' hv' heq => ?_, fun v hv => ?_⟩
    · have hPeq : P (x, v) = P (x, v') := by
        rw [hPF]
        show ((x, S.expRead e x v) : E × E) = (x, S.expRead e x v')
        rw [heq]
      exact congrArg Prod.snd (P.injOn (hprod x hx v hv).1 (hprod x hx v' hv').1 hPeq)
    · have hd := hfib x (hball hx) v (hball0 hv)
      refine ⟨by rw [hd.fderiv]; exact hd, ?_⟩
      obtain ⟨L, hL⟩ := (hprod x hx v hv).2.2
      exact ⟨L, hL.trans hd.fderiv.symm⟩
  · -- the log reads back the actual endpoint
    intro x hx y hy
    obtain ⟨-, h2, h3⟩ := hsymm x hx y hy
    refine ⟨h3, h2, ?_⟩
    have hsrc : S.expPoint e x (P.symm (x, y)).2 ∈ e.source :=
      (hT₀ x (hball (hballr hx)) _ (hball0 h3) 1 ⟨by norm_num, by norm_num⟩).2
    calc S.expPoint e x (P.symm (x, y)).2
        = e.symm (e (S.expPoint e x (P.symm (x, y)).2)) := (e.left_inv hsrc).symm
      _ = e.symm y := by
        show e.symm (S.expRead e x (P.symm (x, y)).2) = e.symm y
        rw [h2]
  · -- joint `C¹`
    intro w hw
    obtain ⟨hT, hB⟩ := htarg w.1 hw.1 w.2 hw.2
    have ha : P.symm w ∈ Metric.ball x₀ ρ₀ ×ˢ Metric.ball (0 : E) ρ₀ :=
      ⟨hball hB.1, hball0 hB.2⟩
    obtain ⟨L, hL⟩ := (hprod (P.symm w).1 hB.1 (P.symm w).2 hB.2).2.2
    obtain ⟨M, hM⟩ := prod_fst_equiv _ L hL
    have hFd : HasFDerivAt P (M : E × E →L[ℝ] E × E) (P.symm w) := by
      rw [hPF, hM]
      exact hasFDerivAt_fst.prodMk (hJd (P.symm w) ha)
    have hFc : ContDiffAt ℝ 1 P (P.symm w) := by
      rw [hPF]
      exact hFC.contDiffAt (hB₀o.mem_nhds ha)
    exact (contDiffAt_snd.comp w (P.contDiffAt_symm hT hFd hFc)).contDiffWithinAt
  · -- `Φ x x = 0`
    intro x hx
    have hsrc : ((x, 0) : E × E) ∈ P.source :=
      (hprod x (hballr hx) 0 (Metric.mem_ball_self hρ)).1
    have hF : P (x, 0) = (x, x) := by
      rw [hPF]
      show ((x, S.expRead e x 0) : E × E) = (x, x)
      rw [(hZ₀.1 x (hball (hballr hx))).2.1]
    show (P.symm (x, x)).2 = 0
    rw [← hF, P.left_inv hsrc]
  · -- explicit local uniqueness range
    intro x hx v hv hrv
    have hsrc : ((x, v) : E × E) ∈ P.source := (hprod x (hballr hx) v hv).1
    have hF : P (x, v) = (x, S.expRead e x v) := by rw [hPF]; rfl
    show (P.symm (x, S.expRead e x v)).2 = v
    rw [← hF, P.left_inv hsrc]
  · -- diagonal derivatives
    intro x hx
    have hT := (htarg x hx x hx).1
    have hsrc : ((x, 0) : E × E) ∈ P.source :=
      (hprod x (hballr hx) 0 (Metric.mem_ball_self hρ)).1
    have hF : P (x, 0) = (x, x) := by
      rw [hPF]
      show ((x, S.expRead e x 0) : E × E) = (x, x)
      rw [(hZ₀.1 x (hball (hballr hx))).2.1]
    have hPx : P.symm (x, x) = (x, 0) := by rw [← hF, P.left_inv hsrc]
    have hFd : HasFDerivAt P (Lsh : E × E →L[ℝ] E × E) (P.symm (x, x)) := by
      rw [hPx, hPF, hLsh]
      exact (hZ₀.1 x (hball (hballr hx))).2.2.2.2
    have hsd := (P.hasFDerivAt_symm hT hFd).snd
    have hΦd : HasFDerivAt (fun w : E × E => (P.symm (w.1, w.2)).2)
        (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E) (x, x) := by
      refine hsd.congr_fderiv (ContinuousLinearMap.ext fun w : E × E => ?_)
      show (Lsh.symm w).2 = w.2 - w.1
      rw [hLshs]
    refine ⟨hΦd, ?_⟩
    have hin : HasFDerivAt (fun y : E => ((x, y) : E × E)) (ContinuousLinearMap.inr ℝ E E) x :=
      (hasFDerivAt_const x x).prodMk (hasFDerivAt_id x)
    have hc := HasFDerivAt.comp (g := fun w : E × E => (P.symm (w.1, w.2)).2) x hΦd hin
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun w : E => ?_)
    simp

/-- **§5 root**: the two-point `C¹` local inverse on the same actual domain. -/
theorem expTwoPointLog (S : LorentzSpacetimeC2 E X) : SG26Spec.ExpTwoPointLog S := by
  intro e he p hp
  obtain ⟨ρ, r, Φ, hρ, htar, hT, hlog⟩ := exists_log (S := S) he hp
  exact ⟨ρ, 1 / 2, r, Φ, hρ, by norm_num, domainProps_of_tube he htar hT,
    zeroProps_of_tube he htar hT hρ, hlog⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
