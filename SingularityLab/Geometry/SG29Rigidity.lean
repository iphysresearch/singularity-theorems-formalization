import SingularityLab.Geometry.SG29Proportional
import SingularityLab.Geometry.C2CompactBase

/-!
# SG-29 §6: the actual affine splice rigidity

Two actual space-time geodesics whose restrictions are actual `C¹` causal pieces with a common
join, both in an open `C`, and whose splice is length-maximal in `C`.  §5 gives `k > 0` with
`vel γ₁ m = k • vel γ₀ m`.  The positive affine reparametrisation `φ(s) = m + (s−m)/k` then makes
`γ₁ ∘ φ` an actual geodesic with the **same** position and preferred velocity at `m` as `γ₀`; the
frozen SG-19 maximal extension takes both to one actual maximal geodesic `Γ` on `J`.  The graph part
`θ(t) = t` (left), `m + k(t−m)` (right) is the inverse of `φ`, so `splice = Γ ∘ θ`, and the actual
length on `[a,T]`, `T = m + k(b−m)`, is the original splice length.

Nothing is claimed about `J` as a whole, and for `k ≠ 1` the original parametrisation is not
claimed to be `C¹` or affine.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}

/-- (arithmetic) the shift as an affine map. -/
theorem geodesicShift_eq (m k s : ℝ) (hk : k ≠ 0) :
    geodesicShift m k s = k⁻¹ * s + (m - k⁻¹ * m) := by
  unfold geodesicShift
  field_simp
  ring

/-- (arithmetic) the shift fixes the join. -/
theorem geodesicShift_self (m k : ℝ) : geodesicShift m k m = m := by
  unfold geodesicShift
  simp

/-- (arithmetic) time beyond the join: `θ(b) = T`. -/
theorem geodesicTheta_eq (m k t : ℝ) (ht : ¬ t ≤ m) : geodesicTheta m k t = m + k * (t - m) :=
  if_neg ht

/-- §6 **actual affine splice rigidity**. -/
theorem geodesicSpliceRigidityProps (S : LorentzSpacetimeC2 E X) :
    GeodesicSpliceRigidityProps S := by
  intro C hC γ₀ I₀ γ₁ I₁ hγ₀ hγ₁ a m b ham hmb hI₀ hI₁ hσ₀ hσ₁ hjoin hC₀ hC₁ hLM
  -- §5: the join velocities are positively proportional
  obtain ⟨k, hkpos, hkvel⟩ :=
    maxForcesProportionalProps S C hC γ₀ γ₁ a m b ham hmb hσ₀ hσ₁ hjoin hC₀ hC₁ hLM
  have hkne : k ≠ 0 := hkpos.ne'
  set c : ℝ := m - k⁻¹ * m with hc
  -- the reparametrised second geodesic
  have hshift_fun : (fun s : ℝ => geodesicShift m k s) = fun s => k⁻¹ * s + c := by
    funext s
    exact geodesicShift_eq m k s hkne
  have hγ₁' : S.IsSpacetimeGeodesic (fun s => γ₁ (geodesicShift m k s))
      ((fun s : ℝ => geodesicShift m k s) ⁻¹' I₁) := by
    have h := IsSpacetimeGeodesic.comp_affine' hγ₁ (l := k⁻¹) (inv_ne_zero hkne) c
    simpa [hshift_fun] using h
  have hmφ : geodesicShift m k m = m := geodesicShift_self m k
  have hmI₁ : m ∈ I₁ := hI₁ ⟨le_refl m, hmb.le⟩
  have hmI₀ : m ∈ I₀ := hI₀ ⟨ham.le, le_refl m⟩
  have hpos : (fun s => γ₁ (geodesicShift m k s)) m = γ₀ m := by
    show γ₁ (geodesicShift m k m) = γ₀ m
    rw [hmφ]
    exact hjoin.symm
  have hvel' : vel (E := E) (fun s => γ₁ (geodesicShift m k s)) m = vel (E := E) γ₀ m := by
    have hfun : (fun s => γ₁ (geodesicShift m k s)) = fun s => γ₁ (k⁻¹ * s + c) := by
      funext s
      rw [geodesicShift_eq m k s hkne]
    have h := vel_comp_affine_local (E := E) (X := X) γ₁ k⁻¹ c m
    have hk' : k⁻¹ * m + c = m := by rw [hc]; ring
    rw [hfun, h, hk', hkvel, smul_smul, inv_mul_cancel₀ hkne, one_smul]
  have hmmem : m ∈ (fun s : ℝ => geodesicShift m k s) ⁻¹' I₁ := by
    show geodesicShift m k m ∈ I₁
    rw [hmφ]; exact hmI₁
  -- the frozen SG-19 maximal extension
  obtain ⟨Γ, J, -, hmJ, hΓm, hΓvel, hΓmax, huniq⟩ :=
    S.exists_maximal_spacetimeGeodesic (γ₀ m) (vel (E := E) γ₀ m) m
  obtain ⟨hI₀J, hEq₀⟩ := huniq γ₀ I₀ hγ₀ hmI₀ rfl rfl
  obtain ⟨hI₁J, hEq₁⟩ := huniq (fun s => γ₁ (geodesicShift m k s))
    ((fun s : ℝ => geodesicShift m k s) ⁻¹' I₁) hγ₁' hmmem hpos hvel'
  -- the image parameters
  set T : ℝ := m + k * (b - m) with hT
  have hφT : geodesicShift m k T = b := by
    unfold geodesicShift
    rw [hT]
    field_simp
    ring
  -- membership of the whole segment `[m,T]` under the shift
  have hTge : m ≤ T := by rw [hT]; nlinarith
  have hφmem : ∀ t ∈ Icc m T, geodesicShift m k t ∈ Icc m b := by
    intro t ht
    unfold geodesicShift
    constructor
    · have : 0 ≤ (t - m) / k := div_nonneg (by linarith [ht.1]) hkpos.le
      linarith
    · have h3 : T - m = k * (b - m) := by rw [hT]; ring
      have h4 : (t - m) / k ≤ (T - m) / k :=
        div_le_div_of_nonneg_right (by linarith [ht.2]) hkpos.le
      have h5 : (T - m) / k = b - m := by
        rw [h3, mul_comm k (b - m), mul_div_assoc, div_self hkne, mul_one]
      linarith [h4, h5]
  have hTJ : T ∈ J := hI₁J (by show geodesicShift m k T ∈ I₁; rw [hφT]; exact hI₁ ⟨hmb.le, le_refl b⟩)
  have haJ : a ∈ J := hI₀J (hI₀ ⟨le_refl a, ham.le⟩)
  -- `[a,T] ⊆ J`
  have haTJ : Icc a T ⊆ J := by
    intro t ht
    by_cases htm : t ≤ m
    · exact hI₀J (hI₀ ⟨ht.1, htm⟩)
    · exact hI₁J (hI₁ (hφmem t ⟨(not_le.1 htm).le, ht.2⟩))
  -- the two actual pieces on the maximal geodesic
  have hEq0' : EqOn Γ γ₀ (Icc a m) := fun t ht => (hEq₀ (hI₀ ht)).symm
  have hEq1' : EqOn Γ (fun s => γ₁ (geodesicShift m k s)) (Icc m T) := by
    intro t ht
    exact (hEq₁ (hI₁ (hφmem t ht))).symm
  -- the reparametrised piece on `[m,T]`
  have hcc' : S.CCPiece (fun s => γ₁ (geodesicShift m k s)) m T := by
    have hl : (0 : ℝ) < k⁻¹ := inv_pos.2 hkpos
    have h := CCPiece.comp_affine (S := S) hσ₁ (l := k⁻¹) (m := c) hl
    have e1 : ((m - c) / k⁻¹) = m := by rw [hc]; field_simp; ring
    have e2 : ((b - c) / k⁻¹) = T := by rw [hc, hT]; field_simp; ring
    rw [e1, e2] at h
    simpa [hshift_fun] using h
  have hPW : S.IsPWFutureCausalC2 Γ a T := by
    have h1 : S.IsPWFutureCausalC2 Γ a m := PWC2.piece γ₀ hσ₀ hEq0'
    have h2 : S.IsPWFutureCausalC2 Γ m T :=
      PWC2.piece (fun s => γ₁ (geodesicShift m k s)) hcc' hEq1'
    exact PWC2.trans h1 h2
  -- length bookkeeping
  have hPT0 : S.properTimeC2 Γ a m = S.properTimeC2 γ₀ a m :=
    properTime_congr_piece ham.le hEq0'
  have hPT1 : S.properTimeC2 Γ m T = S.properTimeC2 γ₁ m b := by
    have hmT : m < T := by rw [hT]; nlinarith
    have hc1 : S.properTimeC2 Γ m T
        = S.properTimeC2 (fun s => γ₁ (geodesicShift m k s)) m T :=
      properTime_congr_piece hmT.le hEq1'
    have hl : (0 : ℝ) < k⁻¹ := inv_pos.2 hkpos
    have e1 : ((m - c) / k⁻¹) = m := by rw [hc]; field_simp; ring
    have e2 : ((b - c) / k⁻¹) = T := by rw [hc, hT]; field_simp; ring
    have h : S.properTimeC2 (fun s => γ₁ (k⁻¹ * s + c)) ((m - c) / k⁻¹) ((b - c) / k⁻¹)
        = S.properTimeC2 γ₁ m b :=
      properTimeC2_comp_affine (S := S) γ₁ hl c m b
    rw [e1, e2] at h
    rw [hc1]
    simpa [hshift_fun] using h
  have hPT : S.properTimeC2 Γ a T
      = S.properTimeC2 γ₀ a m + S.properTimeC2 γ₁ m b := by
    have hsplit := pw_properTime_add (c := Γ) (PWC2.piece γ₀ hσ₀ hEq0')
      (PWC2.piece (fun s => γ₁ (geodesicShift m k s)) hcc' hEq1')
    rw [hsplit, hPT0, hPT1]
  have hSpl : S.properTimeC2 (splice γ₀ γ₁ m) a b
      = S.properTimeC2 γ₀ a m + S.properTimeC2 γ₁ m b :=
    spliceProps S γ₀ γ₁ a m b ham hmb hσ₀ hσ₁ hjoin |>.2.2.2.2.2
  -- containment in `C`
  have hCin : ∀ t ∈ Icc a T, Γ t ∈ C := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [hEq0' ⟨ht.1, htm⟩]
      exact hC₀ t ⟨ht.1, htm⟩
    · rw [hEq1' ⟨(not_le.1 htm).le, ht.2⟩]
      exact hC₁ (geodesicShift m k t) (hφmem t ⟨(not_le.1 htm).le, ht.2⟩)
  -- the graph relation
  have hgraph : ∀ t ∈ Icc a b, splice γ₀ γ₁ m t = Γ (geodesicTheta m k t) := by
    intro t ht
    by_cases htm : t ≤ m
    · rw [splice_of_le htm]
      have hθ : geodesicTheta m k t = t := by
        unfold geodesicTheta
        rw [if_pos htm]
      rw [hθ]
      exact (hEq0' ⟨ht.1, htm⟩).symm
    · have hmt : m < t := not_le.1 htm
      rw [splice_of_gt hmt]
      have hθ : geodesicTheta m k t = m + k * (t - m) := geodesicTheta_eq m k t (not_le.2 hmt)
      rw [hθ]
      have hshift' : geodesicShift m k (m + k * (t - m)) = t := by
        unfold geodesicShift
        field_simp
        ring
      have hmem : geodesicShift m k (m + k * (t - m)) ∈ I₁ := by
        rw [hshift']
        exact hI₁ ⟨hmt.le, ht.2⟩
      have hh := hEq₁ hmem
      simpa [hshift'] using hh
  have hΓT : Γ T = γ₁ b := by
    have hTmem : geodesicShift m k T ∈ I₁ := by
      rw [hφT]
      exact hI₁ ⟨hmb.le, le_refl b⟩
    have hh := hEq₁ hTmem
    change γ₁ (geodesicShift m k T) = Γ T at hh
    rw [hφT] at hh
    exact hh.symm
  exact ⟨k, Γ, J, hkpos, hΓmax, hmJ, hΓm, hΓvel, hI₀J, hI₁J, hEq₀, hEq₁,
    haTJ, (hEq₀ (hI₀ ⟨le_refl a, ham.le⟩)).symm, hΓT, hPW, hCin,
    (hPT.trans hSpl.symm), hgraph⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
