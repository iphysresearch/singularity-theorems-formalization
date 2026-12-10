import SingularityLab.Geometry.SG35Spec
import SingularityLab.Analysis.ParamIntegralS

/-!
# SG-35 (V): pure chart computations for the head piece (actual `C²` chart metric)

For one actual `C²` chart metric `M` (`LorentzMetricC2`): the pointwise second variation identity

  `½ ∂_s² g(∂_tΦ, ∂_tΦ)|_{s=0} = g(D_tV, D_tV) − g(R(V,T)T, V) + (g(A, T))′`

for an explicit chart family `Φ(s,t) = G(t) + s V(t) + (1 − t/τ) K₀(s) + (t/τ) K₁(s)` along a chart
geodesic `G` (`T = G′`, `A = Φ_ss + Γ(V,V)`), proved from metric compatibility, its derivative
(`compat_deriv`, which uses `D²g`, available since `g` is `C²`), torsion freedom, the symmetry of
`DΓ` and the metric antisymmetry of the curvature.  No geodesic condition enters the pointwise
identity; the geodesic equation is used only for the derivative of `g(A, T)`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace LorentzMetricC2

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : LorentzMetricC2 E) {x : E}

/-- **Pointwise second variation algebra** (no geodesic condition). -/
theorem sg35_second_var_algebra (hx : x ∈ M.U) (T V V' κ κ' : E) :
    (1 / 2) * (fderiv ℝ (fderiv ℝ M.g) x V V T T + fderiv ℝ M.g x κ T T +
      4 * fderiv ℝ M.g x V V' T + 2 * M.g x κ' T + 2 * M.g x V' V') =
    (M.g x (V' + M.Γ x T V) (V' + M.Γ x T V) - M.g x (M.riem x V T T) V) +
      (fderiv ℝ M.g x T (κ + M.Γ x V V) T +
        M.g x (κ' + fderiv ℝ M.Γ x T V V + M.Γ x V' V + M.Γ x V V') T -
        M.g x (κ + M.Γ x V V) (M.Γ x T T)) := by
  have cd := M.compat_deriv hx V V T T
  have ca := M.compat hx V (M.Γ x V T) T
  have cb := M.compat hx V T (M.Γ x V T)
  have cκ := M.compat hx κ T T
  have cV := M.compat hx V V' T
  have cA := M.compat hx T (κ + M.Γ x V V) T
  have ra := M.g_riem_antisymm hx V T T V
  simp only [riem, map_add, map_sub, _root_.add_apply, _root_.sub_apply] at ra ⊢
  simp only [map_add, _root_.add_apply] at cA
  rw [M.Γ_symm hx T V] at *
  rw [M.Γ_symm hx V' V] at *
  rw [M.Γ_symm hx κ T] at cκ
  rw [M.DΓ_symm hx V T V] at ra
  have hs : ∀ u v : E, M.g x u v = M.g x v u := M.symm hx
  simp only [hs] at cd ca cb cκ cV cA ra ⊢
  linear_combination (1 / 2 : ℝ) * cd + ca / 2 + cb / 2 + cκ / 2 + 2 * cV - cA + ra

/-! ### `s`-derivatives of the energy density along curves of the chart -/

theorem sg35_hasDerivAt_gUU {p u : ℝ → E} {p' u' : E} {s : ℝ} (hx : p s ∈ M.U)
    (hp : HasDerivAt p p' s) (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r => M.g (p r) (u r) (u r))
      (fderiv ℝ M.g (p s) p' (u s) (u s) + 2 * M.g (p s) u' (u s)) s := by
  have hg : HasDerivAt (fun r => M.g (p r)) (fderiv ℝ M.g (p s) p') s :=
    (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt s hp
  have h := (hg.clm_apply hu).clm_apply hu
  refine h.congr_deriv ?_
  simp only [_root_.add_apply]
  rw [M.symm hx (u s) u']
  ring

theorem sg35_hasDerivAt_e1 {p q u v : ℝ → E} {p' q' u' v' : E} {s : ℝ} (hx : p s ∈ M.U)
    (hp : HasDerivAt p p' s) (hq : HasDerivAt q q' s) (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => fderiv ℝ M.g (p r) (q r) (u r) (u r) + 2 * M.g (p r) (v r) (u r))
      (fderiv ℝ (fderiv ℝ M.g) (p s) p' (q s) (u s) (u s) + fderiv ℝ M.g (p s) q' (u s) (u s) +
        2 * fderiv ℝ M.g (p s) (q s) u' (u s) +
        2 * (fderiv ℝ M.g (p s) p' (v s) (u s) + M.g (p s) v' (u s) + M.g (p s) (v s) u')) s := by
  have hDg : HasDerivAt (fun r => fderiv ℝ M.g (p r)) (fderiv ℝ (fderiv ℝ M.g) (p s) p') s :=
    ((M.contDiffAt_fderiv_g hx).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hp
  have hg : HasDerivAt (fun r => M.g (p r)) (fderiv ℝ M.g (p s) p') s :=
    (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt s hp
  have h1 := ((hDg.clm_apply hq).clm_apply hu).clm_apply hu
  have h2 := ((hg.clm_apply hv).clm_apply hu).const_mul 2
  refine (h1.add h2).congr_deriv ?_
  simp only [_root_.add_apply]
  rw [M.Dg_symm hx (q s) (u s) u']
  ring

end LorentzMetricC2

namespace SG35Chart

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart family `Φ(s,t) = G(t) + s V(t) + (1 − t/τ) K₀(s) + (t/τ) K₁(s)`. -/
noncomputable def phi (G V K₀ K₁ : ℝ → E) (τ s t : ℝ) : E :=
  G t + s • V t + (1 - t / τ) • K₀ s + (t / τ) • K₁ s

/-- Its `t`-velocity `T(t) + s V′(t) + (K₁(s) − K₀(s))/τ`. -/
noncomputable def uvel (T V' K₀ K₁ : ℝ → E) (τ s t : ℝ) : E :=
  T t + s • V' t + (1 / τ) • (K₁ s - K₀ s)

theorem hasDerivAt_phi_t {G T V V' K₀ K₁ : ℝ → E} {τ s t : ℝ} (hG : HasDerivAt G (T t) t)
    (hV : HasDerivAt V (V' t) t) :
    HasDerivAt (fun r => phi G V K₀ K₁ τ s r) (uvel T V' K₀ K₁ τ s t) t := by
  have h3 : HasDerivAt (fun r : ℝ => (1 - r / τ) • K₀ s) ((-(1 / τ)) • K₀ s) t := by
    have := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const (K₀ s)
    exact this.congr_deriv (by simp)
  have h4 : HasDerivAt (fun r : ℝ => (r / τ) • K₁ s) ((1 / τ) • K₁ s) t := by
    have := ((hasDerivAt_id t).div_const τ).smul_const (K₁ s)
    exact this.congr_deriv (by simp)
  refine (((hG.add (hV.const_smul s)).add h3).add h4).congr_deriv ?_
  simp only [uvel, smul_sub, neg_smul]
  abel

/-- A box around `{0} × [0, τ]` inside an open set of `ℝ × ℝ`. -/
theorem exists_box {O : Set (ℝ × ℝ)} (hO : IsOpen O) {τ : ℝ} (hτ : 0 ≤ τ)
    (hK : ∀ t ∈ Icc 0 τ, ((0 : ℝ), t) ∈ O) :
    ∃ δ > 0, ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), (s, t) ∈ O := by
  have hc : IsCompact ({(0 : ℝ)} ×ˢ Icc 0 τ) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hO (by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_singleton_iff] at ha
    subst ha
    exact hK b hb)
  refine ⟨δ, hδ, fun s hs t ht => hsub ?_⟩
  set t' := max 0 (min t τ)
  have ht' : t' ∈ Icc 0 τ := ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩
  refine Metric.mem_cthickening_of_dist_le (s, t) (0, t') δ _ ⟨rfl, ht'⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · simpa [abs_le] using hs
  · rw [abs_le]
    constructor
    · have : t' ≤ max 0 t := max_le_max le_rfl (min_le_left _ _)
      rcases le_total 0 t with h | h
      · rw [max_eq_right h] at this; linarith
      · rw [max_eq_left h] at this; linarith [ht.1]
    · have : min 0 t ≤ t' := by
        rcases le_total t τ with h | h
        · simp only [t', min_eq_left h]; exact min_le_max
        · simp only [t', min_eq_right h]
          exact le_trans (min_le_left _ _) (le_max_left _ _)
      rcases le_total 0 t with h | h
      · rw [min_eq_left h] at this
        rcases le_total t τ with h' | h'
        · simp only [t', min_eq_left h', max_eq_right h]; linarith
        · simp only [t', min_eq_right h', max_eq_right hτ]; linarith [ht.2]
      · rw [min_eq_right h] at this; linarith

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
/-- **The head piece in one chart**: energy first and second variation with boundary terms. -/
theorem head_chart (M : LorentzMetricC2 E) {G T V V' K₀ K₁ K₀' K₁' K₀'' K₁'' : ℝ → E}
    {τ a₀ b₀ ρ : ℝ} (hτ : 0 < τ) (ha : a₀ < 0) (hb : τ < b₀) (hρ : 0 < ρ)
    (hGU : ∀ t ∈ Ioo a₀ b₀, G t ∈ M.U)
    (hG : ∀ t ∈ Ioo a₀ b₀, HasDerivAt G (T t) t)
    (hT : ∀ t ∈ Ioo a₀ b₀, HasDerivAt T (-M.Γ (G t) (T t) (T t)) t)
    (hV : ∀ t ∈ Ioo a₀ b₀, HasDerivAt V (V' t) t) (hV' : ContinuousOn V' (Ioo a₀ b₀))
    (hK₀ : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀ (K₀' s) s)
    (hK₀' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₀' (K₀'' s) s) (hK₀'' : ContinuousOn K₀'' (Ioo (-ρ) ρ))
    (hK₁ : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁ (K₁' s) s)
    (hK₁' : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt K₁' (K₁'' s) s) (hK₁'' : ContinuousOn K₁'' (Ioo (-ρ) ρ))
    (h00 : K₀ 0 = 0) (h01 : K₀' 0 = 0) (h10 : K₁ 0 = 0) (h11 : K₁' 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧
      (∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), t ∈ Ioo a₀ b₀ ∧ phi G V K₀ K₁ τ s t ∈ M.U) ∧
      (∃ E₁ : ℝ → ℝ,
        (∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun r => (1 / 2) * ∫ t in (0 : ℝ)..τ,
          M.g (phi G V K₀ K₁ τ r t) (uvel T V' K₀ K₁ τ r t) (uvel T V' K₀ K₁ τ r t)) (E₁ s) s) ∧
        E₁ 0 = M.g (G τ) (V τ) (T τ) - M.g (G 0) (V 0) (T 0) ∧
        HasDerivAt E₁ ((∫ t in (0 : ℝ)..τ,
            (M.g (G t) (V' t + M.Γ (G t) (T t) (V t)) (V' t + M.Γ (G t) (T t) (V t)) -
              M.g (G t) (M.riem (G t) (V t) (T t) (T t)) (V t))) +
          M.g (G τ) (K₁'' 0 + M.Γ (G τ) (V τ) (V τ)) (T τ) -
          M.g (G 0) (K₀'' 0 + M.Γ (G 0) (V 0) (V 0)) (T 0)) 0) ∧
      (∀ s ∈ Icc (-δ) δ, ContinuousOn (fun t => M.g (phi G V K₀ K₁ τ s t)
        (uvel T V' K₀ K₁ τ s t) (uvel T V' K₀ K₁ τ s t)) (Icc 0 τ)) := by
  -- continuity of the ingredients
  have cG : ContinuousOn G (Ioo a₀ b₀) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have cT : ContinuousOn T (Ioo a₀ b₀) := fun t ht => (hT t ht).continuousAt.continuousWithinAt
  have cV : ContinuousOn V (Ioo a₀ b₀) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have cK₀ : ContinuousOn K₀ (Ioo (-ρ) ρ) := fun s hs => (hK₀ s hs).continuousAt.continuousWithinAt
  have cK₁ : ContinuousOn K₁ (Ioo (-ρ) ρ) := fun s hs => (hK₁ s hs).continuousAt.continuousWithinAt
  have cK₀' : ContinuousOn K₀' (Ioo (-ρ) ρ) := fun s hs =>
    (hK₀' s hs).continuousAt.continuousWithinAt
  have cK₁' : ContinuousOn K₁' (Ioo (-ρ) ρ) := fun s hs =>
    (hK₁' s hs).continuousAt.continuousWithinAt
  set W₀ : Set (ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ Ioo a₀ b₀ with hW₀
  have hW₀o : IsOpen W₀ := isOpen_Ioo.prod isOpen_Ioo
  have snd' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo a₀ b₀) →
      ContinuousOn (fun q : ℝ × ℝ => f q.2) W₀ := fun hf =>
    hf.comp continuousOn_snd fun q hq => hq.2
  have fst' : ∀ {f : ℝ → E}, ContinuousOn f (Ioo (-ρ) ρ) →
      ContinuousOn (fun q : ℝ × ℝ => f q.1) W₀ := fun hf =>
    hf.comp continuousOn_fst fun q hq => hq.1
  have cfst : ContinuousOn (fun q : ℝ × ℝ => q.1) W₀ := continuousOn_fst
  have csnd : ContinuousOn (fun q : ℝ × ℝ => q.2) W₀ := continuousOn_snd
  have cΦ : ContinuousOn (fun q : ℝ × ℝ => phi G V K₀ K₁ τ q.1 q.2) W₀ := by
    simp only [phi]
    exact (((snd' cG).add (cfst.smul (snd' cV))).add
      ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' cK₀))).add
      ((csnd.div_const τ).smul (fst' cK₁))
  -- the box
  set O : Set (ℝ × ℝ) := W₀ ∩ (fun q : ℝ × ℝ => phi G V K₀ K₁ τ q.1 q.2) ⁻¹' M.U with hO
  have hOo : IsOpen O := cΦ.isOpen_inter_preimage hW₀o M.isOpen_U
  have hK0 : ∀ t ∈ Icc 0 τ, ((0 : ℝ), t) ∈ O := fun t ht => by
    have ht' : t ∈ Ioo a₀ b₀ := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    refine ⟨⟨⟨by linarith, hρ⟩, ht'⟩, ?_⟩
    show phi G V K₀ K₁ τ 0 t ∈ M.U
    simp only [phi, h00, h10, zero_smul, smul_zero, add_zero]
    exact hGU t ht'
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_box hOo hτ.le hK0
  set δ := min δ₀ (ρ / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hboxδ : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) (τ + δ), (s, t) ∈ O := fun s hs t ht =>
    hbox s ⟨le_trans (neg_le_neg (min_le_left _ _)) hs.1, le_trans hs.2 (min_le_left _ _)⟩ t
      ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
        le_trans ht.2 (by linarith [min_le_left δ₀ (ρ / 2)])⟩
  refine ⟨δ, hδ, hδρ, fun s hs t ht => ⟨(hboxδ s hs t ht).1.2, (hboxδ s hs t ht).2⟩, ?_⟩
  -- the derived families
  set Φ : ℝ → ℝ → E := phi G V K₀ K₁ τ with hΦdef
  set U : ℝ → ℝ → E := uvel T V' K₀ K₁ τ with hUdef
  set Φs : ℝ → ℝ → E := fun s t => V t + (1 - t / τ) • K₀' s + (t / τ) • K₁' s with hΦsdef
  set Φss : ℝ → ℝ → E := fun s t => (1 - t / τ) • K₀'' s + (t / τ) • K₁'' s with hΦssdef
  set Us : ℝ → ℝ → E := fun s t => V' t + (1 / τ) • (K₁' s - K₀' s) with hUsdef
  set Uss : ℝ → ℝ → E := fun s t => (1 / τ) • (K₁'' s - K₀'' s) with hUssdef
  set B : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc 0 τ with hBdef
  have hBW : B ⊆ W₀ := fun q hq => (hboxδ q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).1
  have hBU : ∀ q ∈ B, Φ q.1 q.2 ∈ M.U := fun q hq =>
    (hboxδ q.1 hq.1 q.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
  have hsρ : ∀ s ∈ Ioo (-δ) δ, s ∈ Ioo (-ρ) ρ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htI : ∀ t ∈ Icc 0 τ, t ∈ Ioo a₀ b₀ := fun t ht =>
    ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  -- continuity on the box
  have cU : ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) W₀ := by
    simp only [hUdef, uvel]
    exact ((snd' cT).add (cfst.smul (snd' hV'))).add (continuousOn_const.smul
      ((fst' cK₁).sub (fst' cK₀)))
  have cΦs : ContinuousOn (fun q : ℝ × ℝ => Φs q.1 q.2) W₀ := by
    simp only [hΦsdef]
    exact ((snd' cV).add ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' cK₀'))).add
      ((csnd.div_const τ).smul (fst' cK₁'))
  have cΦss : ContinuousOn (fun q : ℝ × ℝ => Φss q.1 q.2) W₀ := by
    simp only [hΦssdef]
    exact ((continuousOn_const.sub (csnd.div_const τ)).smul (fst' hK₀'')).add
      ((csnd.div_const τ).smul (fst' hK₁''))
  have cUs : ContinuousOn (fun q : ℝ × ℝ => Us q.1 q.2) W₀ := by
    simp only [hUsdef]
    exact (snd' hV').add (continuousOn_const.smul ((fst' cK₁').sub (fst' cK₀')))
  have cUss : ContinuousOn (fun q : ℝ × ℝ => Uss q.1 q.2) W₀ := by
    simp only [hUssdef]
    exact continuousOn_const.smul ((fst' hK₁'').sub (fst' hK₀''))
  have cg : ContinuousOn M.g M.U := M.c2.continuousOn
  have cDg : ContinuousOn (fderiv ℝ M.g) M.U := M.contDiffOn_fderiv_g.continuousOn
  have cD2g : ContinuousOn (fderiv ℝ (fderiv ℝ M.g)) M.U :=
    M.contDiffOn_fderiv_g.continuousOn_fderiv_of_isOpen M.isOpen_U le_rfl
  have cgB := cg.comp (cΦ.mono hBW) hBU
  have cDgB := cDg.comp (cΦ.mono hBW) hBU
  have cD2gB := cD2g.comp (cΦ.mono hBW) hBU
  set e : ℝ × ℝ → ℝ := fun q => M.g (Φ q.1 q.2) (U q.1 q.2) (U q.1 q.2) with hedef
  set e₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
    2 * M.g (Φ q.1 q.2) (Us q.1 q.2) (U q.1 q.2) with he₁def
  set e₂ : ℝ × ℝ → ℝ := fun q =>
    fderiv ℝ (fderiv ℝ M.g) (Φ q.1 q.2) (Φs q.1 q.2) (Φs q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
      fderiv ℝ M.g (Φ q.1 q.2) (Φss q.1 q.2) (U q.1 q.2) (U q.1 q.2) +
      2 * fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (Us q.1 q.2) (U q.1 q.2) +
      2 * (fderiv ℝ M.g (Φ q.1 q.2) (Φs q.1 q.2) (Us q.1 q.2) (U q.1 q.2) +
        M.g (Φ q.1 q.2) (Uss q.1 q.2) (U q.1 q.2) + M.g (Φ q.1 q.2) (Us q.1 q.2) (Us q.1 q.2))
    with he₂def
  have ce : ContinuousOn e B := (cgB.clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)
  have ce₁ : ContinuousOn e₁ B :=
    (((cDgB.clm_apply (cΦs.mono hBW)).clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)).add
      (continuousOn_const.mul ((cgB.clm_apply (cUs.mono hBW)).clm_apply (cU.mono hBW)))
  have ce₂ : ContinuousOn e₂ B := by
    have t1 := (((cD2gB.clm_apply (cΦs.mono hBW)).clm_apply (cΦs.mono hBW)).clm_apply
      (cU.mono hBW)).clm_apply (cU.mono hBW)
    have t2 := ((cDgB.clm_apply (cΦss.mono hBW)).clm_apply (cU.mono hBW)).clm_apply (cU.mono hBW)
    have t3 := ((cDgB.clm_apply (cΦs.mono hBW)).clm_apply (cUs.mono hBW)).clm_apply (cU.mono hBW)
    have t4 := (cgB.clm_apply (cUss.mono hBW)).clm_apply (cU.mono hBW)
    have t5 := (cgB.clm_apply (cUs.mono hBW)).clm_apply (cUs.mono hBW)
    exact ((t1.add t2).add (continuousOn_const.mul t3)).add
      (continuousOn_const.mul ((t3.add t4).add t5))
  -- `s`-derivatives
  have dΦ : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Φ r t) (Φs s t) s := fun s hs t => by
    have h := ((((hasDerivAt_id s).smul_const (V t)).const_add (G t)).add
      ((hK₀ s (hsρ s hs)).const_smul (1 - t / τ))).add ((hK₁ s (hsρ s hs)).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦsdef])
  have dΦs : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Φs r t) (Φss s t) s :=
    fun s hs t => by
    have h := (((hK₀' s (hsρ s hs)).const_smul (1 - t / τ)).const_add (V t)).add
      ((hK₁' s (hsρ s hs)).const_smul (t / τ))
    exact h.congr_deriv (by simp [hΦssdef])
  have dU : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => U r t) (Us s t) s := fun s hs t => by
    have h := (((hasDerivAt_id s).smul_const (V' t)).const_add (T t)).add
      (((hK₁ s (hsρ s hs)).sub (hK₀ s (hsρ s hs))).const_smul (1 / τ))
    exact h.congr_deriv (by simp [hUsdef])
  have dUs : ∀ s ∈ Ioo (-δ) δ, ∀ t : ℝ, HasDerivAt (fun r => Us r t) (Uss s t) s :=
    fun s hs t => by
    have h := ((((hK₁' s (hsρ s hs)).sub (hK₀' s (hsρ s hs))).const_smul (1 / τ))).const_add (V' t)
    exact h.congr_deriv (by simp [hUssdef])
  have hmemU : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, Φ s t ∈ M.U := fun s hs t ht =>
    hBU (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩
  have de : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, HasDerivAt (fun r => e (r, t)) (e₁ (s, t)) s :=
    fun s hs t ht => M.sg35_hasDerivAt_gUU (hmemU s hs t ht) (dΦ s hs t) (dU s hs t)
  have de₁ : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 τ, HasDerivAt (fun r => e₁ (r, t)) (e₂ (s, t)) s :=
    fun s hs t ht => M.sg35_hasDerivAt_e1 (hmemU s hs t ht) (dΦ s hs t) (dΦs s hs t) (dU s hs t)
      (dUs s hs t)
  set E₁ : ℝ → ℝ := fun s => (1 / 2) * ∫ t in (0 : ℝ)..τ, e₁ (s, t) with hE₁def
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  -- values at `s = 0`
  have hτ0 : τ ≠ 0 := hτ.ne'
  have v0 : ∀ t, Φ 0 t = G t ∧ Φs 0 t = V t ∧ U 0 t = T t ∧ Us 0 t = V' t := fun t => by
    simp [hΦdef, hΦsdef, hUdef, hUsdef, phi, uvel, h00, h01, h10, h11]
  have cIcc : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f B →
      ContinuousOn (fun t => f (0, t)) (Icc 0 τ) := fun hf =>
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨⟨by linarith, hδ.le⟩, ht⟩
  set I := Ioo a₀ b₀ with hIdef
  have hIcc : Icc 0 τ ⊆ I := fun t ht => htI t ht
  have cgG : ContinuousOn (fun t => M.g (G t)) I := cg.comp cG hGU
  have cDgG : ContinuousOn (fun t => fderiv ℝ M.g (G t)) I := cDg.comp cG hGU
  have cΓG : ContinuousOn (fun t => M.Γ (G t)) I := M.contDiffOn_Γ.continuousOn.comp cG hGU
  have cDΓG : ContinuousOn (fun t => fderiv ℝ M.Γ (G t)) I := M.continuousOn_fderiv_Γ.comp cG hGU
  refine ⟨⟨E₁, fun s hs => ?_, ?_, ?_⟩, fun s hs => ?_⟩
  · exact (Analysis.hasDerivAt_integral_of_sDeriv hτ.le ce ce₁ de hs).const_mul (1 / 2)
  · -- first variation
    set f : ℝ → ℝ := fun t => M.g (G t) (V t) (T t) with hfdef
    have hf : ∀ t ∈ Icc 0 τ, HasDerivAt f ((1 / 2) * e₁ (0, t)) t := fun t ht => by
      have hx := hGU t (htI t ht)
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        (M.differentiableAt_g hx).hasFDerivAt.comp_hasDerivAt t (hG t (htI t ht))
      refine ((hg.clm_apply (hV t (htI t ht))).clm_apply (hT t (htI t ht))).congr_deriv ?_
      obtain ⟨a1, a2, a3, a4⟩ := v0 t
      simp only [he₁def, a1, a2, a3, a4, _root_.add_apply, map_neg]
      have c1 := M.compat hx (V t) (T t) (T t)
      have c2 := M.compat hx (T t) (V t) (T t)
      rw [M.Γ_symm hx (T t) (V t)] at c2
      have s1 := M.symm hx (T t) (M.Γ (G t) (V t) (T t))
      linear_combination c2 - c1 / 2 - s1 / 2
    have hint : IntervalIntegrable (fun t => (1 / 2) * e₁ (0, t)) MeasureTheory.volume 0 τ :=
      (continuousOn_const.mul (cIcc ce₁)).intervalIntegrable_of_Icc hτ.le
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hf t (by rwa [uIcc_of_le hτ.le] at ht)) hint
    simp only [hE₁def]
    rw [← intervalIntegral.integral_const_mul, this]
  · -- second variation
    set κ : ℝ → E := fun t => Φss 0 t with hκdef
    set A : ℝ → E := fun t => κ t + M.Γ (G t) (V t) (V t) with hAdef
    set A' : ℝ → E := fun t => Uss 0 t + fderiv ℝ M.Γ (G t) (T t) (V t) (V t) +
      M.Γ (G t) (V' t) (V t) + M.Γ (G t) (V t) (V' t) with hA'def
    set h : ℝ → ℝ := fun t => M.g (G t) (A t) (T t) with hhdef
    set h' : ℝ → ℝ := fun t => fderiv ℝ M.g (G t) (T t) (A t) (T t) + M.g (G t) (A' t) (T t) +
      M.g (G t) (A t) (-M.Γ (G t) (T t) (T t)) with hh'def
    have dκ : ∀ t, HasDerivAt κ (Uss 0 t) t := fun t => by
      have h3 := (((hasDerivAt_id t).div_const τ).const_sub 1).smul_const (K₀'' 0)
      have h4 := ((hasDerivAt_id t).div_const τ).smul_const (K₁'' 0)
      refine (h3.add h4).congr_deriv ?_
      simp only [hUssdef, smul_sub, neg_smul]
      simp
      abel
    have dA : ∀ t ∈ I, HasDerivAt A (A' t) t := fun t ht => by
      have hΓ : HasDerivAt (fun r => M.Γ (G r)) (fderiv ℝ M.Γ (G t) (T t)) t :=
        (M.differentiableAt_Γ (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
      refine ((dκ t).add ((hΓ.clm_apply (hV t ht)).clm_apply (hV t ht))).congr_deriv ?_
      simp only [hA'def, _root_.add_apply]
      abel
    have dh : ∀ t ∈ I, HasDerivAt h (h' t) t := fun t ht => by
      have hg : HasDerivAt (fun r => M.g (G r)) (fderiv ℝ M.g (G t) (T t)) t :=
        (M.differentiableAt_g (hGU t ht)).hasFDerivAt.comp_hasDerivAt t (hG t ht)
      refine ((hg.clm_apply (dA t ht)).clm_apply (hT t ht)).congr_deriv ?_
      simp only [hh'def, _root_.add_apply]
    have cκ : ContinuousOn κ I := fun t _ => (dκ t).continuousAt.continuousWithinAt
    have cA : ContinuousOn A I := cκ.add ((cΓG.clm_apply cV).clm_apply cV)
    have cUss0 : ContinuousOn (fun t => Uss 0 t) I := continuousOn_const
    have cA' : ContinuousOn A' I :=
      ((cUss0.add (((cDΓG.clm_apply cT).clm_apply cV).clm_apply cV)).add
        ((cΓG.clm_apply hV').clm_apply cV)).add ((cΓG.clm_apply cV).clm_apply hV')
    have ch' : ContinuousOn h' I :=
      ((((cDgG.clm_apply cT).clm_apply cA).clm_apply cT).add ((cgG.clm_apply cA').clm_apply cT)).add
        ((cgG.clm_apply cA).clm_apply ((cΓG.clm_apply cT).clm_apply cT).neg)
    have ih' : IntervalIntegrable h' MeasureTheory.volume 0 τ :=
      (ch'.mono hIcc).intervalIntegrable_of_Icc hτ.le
    have ie₂ : IntervalIntegrable (fun t => (1 / 2) * e₂ (0, t)) MeasureTheory.volume 0 τ :=
      (continuousOn_const.mul (cIcc ce₂)).intervalIntegrable_of_Icc hτ.le
    have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => dh t (hIcc (by rwa [uIcc_of_le hτ.le] at ht))) ih'
    have hpt : ∀ t ∈ uIcc 0 τ,
        (M.g (G t) (V' t + M.Γ (G t) (T t) (V t)) (V' t + M.Γ (G t) (T t) (V t)) -
          M.g (G t) (M.riem (G t) (V t) (T t) (T t)) (V t)) = (1 / 2) * e₂ (0, t) - h' t := by
      intro t ht
      rw [uIcc_of_le hτ.le] at ht
      have hx := hGU t (htI t ht)
      have alg := M.sg35_second_var_algebra hx (T t) (V t) (V' t) (κ t) (Uss 0 t)
      obtain ⟨a1, a2, a3, a4⟩ := v0 t
      simp only [he₂def, hh'def, hAdef, hA'def, a1, a2, a3, a4, map_neg]
      simp only [hκdef] at alg
      linear_combination -alg
    have hA0 : A 0 = K₀'' 0 + M.Γ (G 0) (V 0) (V 0) := by
      simp [hAdef, hκdef, hΦssdef]
    have hAτ : A τ = K₁'' 0 + M.Γ (G τ) (V τ) (V τ) := by
      simp [hAdef, hκdef, hΦssdef, div_self hτ0]
    have key := (Analysis.hasDerivAt_integral_of_sDeriv hτ.le ce₁ ce₂ de₁ h0δ).const_mul (1 / 2)
    refine key.congr_deriv ?_
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_sub ie₂ ih', FTC,
      intervalIntegral.integral_const_mul]
    simp only [hhdef, hA0, hAτ]
    ring
  · have hmaps : MapsTo (fun t : ℝ => (s, t)) (Icc 0 τ) B := fun t ht => Set.mk_mem_prod hs ht
    have hcomp : ContinuousOn (fun t => e (s, t)) (Icc 0 τ) :=
      ce.comp (continuousOn_const.prodMk continuousOn_id) hmaps
    exact hcomp

end SG35Chart

end SingularityLab.Geometry
