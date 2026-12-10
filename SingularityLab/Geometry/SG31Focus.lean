import SingularityLab.Geometry.SG31Generic
import SingularityLab.Geometry.SG31Conj
import SingularityLab.Geometry.C2AlongMain
import SingularityLab.MatrixODE.PlateauAverage

/-!
# SG-31 §3 (M1, M2): complete actual `C²` causal geodesics focus under the averaged Ricci
# condition and genericity

Along a complete (`I = ℝ`) actual geodesic with a parallel timelike / null frame, if no point-point
conjugate pair exists then every point-source Jacobi tensor is non-degenerate on `(a, b]`, so every
index form on every finite interval is non-negative (`MatrixODE.index_nonneg_point_source`, with the
actual `A' = P`, `P' = −KA` data of `C2AlongMain.point_source`); with `PlateauAverageNonneg (tr K)`
(`tr K = Ric(γ',γ')`, `tidalA_trace_*`) the frozen matrix theorem
`MatrixODE.tidal_eq_zero_of_index_avg` forces `K ≡ 0`, contradicting genericity at one parameter
(`isGenericAtC2_iff_tidalA_*`).  Timelike geodesics of arbitrary constant negative speed are
first rescaled to unit speed (`SG30Scale.conjugateScaleProps`, `ricA_comp_mul`,
`plateauAverageNonneg_comp_affine_iff`, `isGenericAtC2_smul`).  Closes `C2ActualTimelikeFocusing`
and `C2ActualNullFocusing`.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MatrixODE SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {d : ℕ}

/-- The tidal matrix of a parallel frame is continuous on a complete geodesic. -/
theorem continuous_tidalA_univ {γ : ℝ → X} {e : Fin d → ℝ → E}
    (hγ : S.IsSpacetimeGeodesic γ univ) (he : ∀ i, S.IsParallelAlong γ (e i) univ) :
    Continuous (S.tidalA γ e) := by
  refine continuous_matrix fun i j => ?_
  have := S.continuousOn_tidalA hγ (fun i t ht => (he i t ht).1) i j
  rwa [continuousOn_univ] at this

/-- **Tidal vanishing on a complete timelike geodesic without conjugate points, under the
plateau-average condition** (actual `C²`). -/
theorem tidalA_eq_zero_timelike_avg {γ : ℝ → X} {e : Fin d → ℝ → E}
    (hF : S.IsTimelikeFrameAlong γ e univ) (hdim : Module.finrank ℝ E = d + 1)
    (hav : PlateauAverageNonneg (S.ricA γ))
    (hno : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b) (t : ℝ) :
    S.tidalA γ e t = 0 := by
  have hγ := hF.geod
  have hKc : Continuous (S.tidalA γ e) := S.continuous_tidalA_univ hγ hF.parallel
  have hKs : ∀ t, (S.tidalA γ e t).transpose = S.tidalA γ e t := fun t => S.tidalA_symm γ e t
  have htr : (fun t => (S.tidalA γ e t).trace) = S.ricA γ := funext fun t =>
    S.tidalA_trace_timelike hF hdim (mem_univ t)
  refine tidal_eq_zero_of_index_avg hKc hKs (htr ▸ hav)
    (fun a b hab V V' hV hV'c hVa hVb => ?_) t
  obtain ⟨J, hJ, hJa, hDJa, hAa, hPa, hA, hP, hKsym, -⟩ :=
    (S.point_source).1 d hdim γ univ e hF a (mem_univ a)
  refine index_nonneg_point_source isOpen_univ isPreconnected_univ hab (subset_univ _) hA hP hKsym
    (fun t _ => hKc.continuousAt) hAa hPa (fun s hs hdet => ?_) hV hV'c hVa hVb
  exact hno a s hs.1 (S.conjugate_of_det_zero_along hF hdim hJ (mem_univ a) (mem_univ s) hs.1 hJa
    hDJa hdet)

/-- **Tidal vanishing on a complete null geodesic without screen-nontrivial conjugate fields, under
the plateau-average condition** (actual `C²`, screen frame). -/
theorem tidalA_eq_zero_null_avg {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e univ) (hdim : Module.finrank ℝ E = d + 1 + 1)
    (hav : PlateauAverageNonneg (S.ricA γ))
    (hno : ∀ a b, a < b → ∀ J' : ℝ → E, S.IsJacobiAlong γ J' univ → J' a = 0 → J' b = 0 →
      (∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a) → False) (t : ℝ) :
    S.tidalA γ e t = 0 := by
  have hγ := hF.geod
  have hKc : Continuous (S.tidalA γ e) := S.continuous_tidalA_univ hγ hF.parallel
  have hKs : ∀ t, (S.tidalA γ e t).transpose = S.tidalA γ e t := fun t => S.tidalA_symm γ e t
  have htr : (fun t => (S.tidalA γ e t).trace) = S.ricA γ := funext fun t =>
    S.tidalA_trace_null hF hdim (mem_univ t)
  refine tidal_eq_zero_of_index_avg hKc hKs (htr ▸ hav)
    (fun a b hab V V' hV hV'c hVa hVb => ?_) t
  obtain ⟨J, hJ, hJa, hDJa, hAa, hPa, hA, hP, hKsym, -⟩ :=
    (S.point_source).2 d hdim γ univ l e hF a (mem_univ a)
  refine index_nonneg_point_source isOpen_univ isPreconnected_univ hab (subset_univ _) hA hP hKsym
    (fun t _ => hKc.continuousAt) hAa hPa (fun s hs hdet => ?_) hV hV'c hVa hVb
  obtain ⟨J', hJ', hJ'a, hJ'b, -, -, htan⟩ := S.conjugate_of_det_zero_null_along hF hdim hJ
    (mem_univ a) (mem_univ s) hs.1 hJa hDJa hdet
  exact hno a s hs.1 J' hJ' hJ'a hJ'b htan

/-- A complete geodesic is maximal. -/
theorem isMaximal_of_univ {γ : ℝ → X} (hγ : S.IsSpacetimeGeodesic γ univ) :
    S.IsMaximalSpacetimeGeodesic γ univ :=
  ⟨hγ, fun _ J _ _ _ => subset_univ J⟩

/-- **M1: `C2ActualTimelikeFocusing`.** -/
theorem c2ActualTimelikeFocusing : C2ActualTimelikeFocusing S := by
  intro d hdim γ hγ hneg hav hgen
  obtain ⟨t₁, hgt⟩ := hgen
  refine ⟨S.isMaximal_of_univ hγ, ?_⟩
  by_contra hno
  push Not at hno
  have hno' : ∀ a b, a < b → ¬ S.IsConjugateAlong γ univ a b := fun a b hab h => hno a b hab h
  have hconst : ∀ t, S.gA γ (vel γ) (vel γ) t = S.gA γ (vel γ) (vel γ) 0 := fun t =>
    hγ.gA_vel_const S (mem_univ t) (mem_univ 0)
  set q := S.gA γ (vel γ) (vel γ) 0 with hq
  have hlt : q < 0 := hneg 0
  set μ := Real.sqrt (-q) with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.2 (by linarith)
  have hμ2 : μ ^ 2 = -q := Real.sq_sqrt (by linarith)
  set γ' : ℝ → X := fun s => γ (μ⁻¹ * s) with hγ'def
  have hG' : S.IsSpacetimeGeodesic γ' univ := by
    have h := hγ.comp_affine' (S := S) (inv_ne_zero hμ.ne') 0
    simpa using h
  have hvel' : ∀ s, vel (E := E) γ' s = μ⁻¹ • vel (E := E) γ (μ⁻¹ * s) := fun s => by
    have h := vel_comp_affine_local (E := E) (X := X) γ μ⁻¹ 0 s
    simpa using h
  have hunit : ∀ t, S.gA γ' (vel γ') (vel γ') t = -1 := fun t => by
    have hc := hconst (μ⁻¹ * t)
    simp only [gA] at hc ⊢
    rw [hvel', map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    show μ⁻¹ * (μ⁻¹ * (S.met (γ (μ⁻¹ * t))).g (chartAt E (γ (μ⁻¹ * t)) (γ (μ⁻¹ * t)))
      (vel γ (μ⁻¹ * t)) (vel γ (μ⁻¹ * t))) = -1
    rw [hc]
    field_simp
    nlinarith
  obtain ⟨e₀, hp, ho⟩ := S.timelike_initial_frame hdim γ' 0 (hunit 0)
  obtain ⟨e, hF, -⟩ := S.transport_timelikeFrame hG' (mem_univ 0) (hunit 0) e₀ hp ho
  have hav' : PlateauAverageNonneg (S.ricA γ') := by
    have h := (plateauAverageNonneg_comp_affine_iff (S.ricA γ) (inv_ne_zero hμ.ne') 0).2 hav
    convert h using 1
    funext s
    rw [hγ'def, S.ricA_comp_mul γ μ⁻¹ s]
    simp
  have hno'' : ∀ a b, a < b → ¬ S.IsConjugateAlong γ' univ a b := by
    intro a b hab hconj
    have hGG : (fun s => γ' (μ * s)) = γ := funext fun s => by
      simp only [hγ'def]; rw [inv_mul_cancel_left₀ hμ.ne']
    have h := (S.conjugateScaleProps γ' univ μ hμ hG').2.2.2 a b hconj
    rw [hGG, preimage_univ] at h
    refine hno' (a / μ) (b / μ) ?_ h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hab (inv_pos.2 hμ)
  have hK := S.tidalA_eq_zero_timelike_avg hF hdim hav' hno'' (μ * t₁)
  have hgen' : IsGenericAtC2 S (γ' (μ * t₁)) (vel γ' (μ * t₁)) := by
    have e1 : μ⁻¹ * (μ * t₁) = t₁ := by field_simp
    rw [hvel', e1, S.isGenericAtC2_smul (inv_ne_zero hμ.ne')]
    simp only [hγ'def, e1]
    exact hgt
  exact (S.isGenericAtC2_iff_tidalA_timelike hF hdim (mem_univ _)).1 hgen' hK

/-- **M2: `C2ActualNullFocusing`.** -/
theorem c2ActualNullFocusing : C2ActualNullFocusing S := by
  intro d hdim γ hγ hnull hne hav hgen
  obtain ⟨t₀, hne₀⟩ := hne
  obtain ⟨t₁, hgt⟩ := hgen
  refine ⟨S.isMaximal_of_univ hγ, ?_⟩
  by_contra hno
  obtain ⟨l₀, e₀, hll, hkl, hke, hle, hee⟩ := S.null_initial_frame hdim γ t₀ (hnull t₀) hne₀
  obtain ⟨l, e, hF, -, -, -⟩ :=
    S.transport_nullFrame hγ (mem_univ t₀) (hnull t₀) l₀ e₀ hll hkl hke hle hee
  have hno' : ∀ a b, a < b → ∀ J' : ℝ → E, S.IsJacobiAlong γ J' univ → J' a = 0 → J' b = 0 →
      (∀ μ : ℝ, S.covDA γ J' a ≠ μ • vel γ a) → False := by
    intro a b hab J' hJ' hJ'a hJ'b htan
    apply hno
    have hne' : S.covDA γ J' a ≠ 0 := fun h0 => htan 0 (by rw [h0, zero_smul])
    exact ⟨a, b, hab, ⟨hγ, mem_univ _, mem_univ _, hab, J', hJ', hJ'a, hne', hJ'b⟩, J', hJ',
      hJ'a, hJ'b, htan⟩
  have hK := S.tidalA_eq_zero_null_avg hF hdim hav hno' t₁
  exact (S.isGenericAtC2_iff_tidalA_null hF hdim (mem_univ _)).1 hgt hK

end LorentzSpacetimeC2

end SingularityLab.Geometry
