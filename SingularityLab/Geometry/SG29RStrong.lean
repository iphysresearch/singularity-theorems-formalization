import SingularityLab.Geometry.SG29RSpec
import SingularityLab.Geometry.SG29Rigidity

/-!
# SG-29R §1: the strong finite-segment rigidity

One witness from the frozen SG-29 §6 rigidity (`k`, `Γ`, `J`), completed with the finite closeout
fields of `SG29RSpec.RigidityStrongProps`: the same-`k` join velocity relation (read back through the
common geodesic's own germ, not a second separate proportionality witness), the actual single-piece
`CCPiece Γ a T` built from the geodesic's own `C¹`/causality data with the branch split at `m`, the
`LengthMaxIn` transferred from the splice through the original quantifiers and the length equality,
and `Continuous`/`StrictMono` for the affine parameter relation.
-/

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec
  SG28Spec SG29Spec SG29RSpec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- (arithmetic) `θ` as a single continuous formula. -/
theorem geodesicTheta_eq_add (m k t : ℝ) :
    geodesicTheta m k t = t + (k - 1) * max (t - m) 0 := by
  unfold geodesicTheta
  by_cases h : t ≤ m
  · rw [if_pos h, max_eq_right (by linarith)]
    ring
  · rw [if_neg h, max_eq_left (by linarith)]
    ring

/-- `θ` is continuous for every `k`. -/
theorem geodesicTheta_continuous (m k : ℝ) : Continuous (geodesicTheta m k) := by
  have hfun : geodesicTheta m k = fun t => t + (k - 1) * max (t - m) 0 :=
    funext fun t => geodesicTheta_eq_add m k t
  rw [hfun]
  fun_prop

/-- `θ` is strictly increasing for positive `k`. -/
theorem geodesicTheta_strictMono {m k : ℝ} (hk : 0 < k) : StrictMono (geodesicTheta m k) := by
  intro s t hst
  unfold geodesicTheta
  by_cases htm : t ≤ m
  · rw [if_pos htm]
    have hsm : s ≤ m := le_trans hst.le htm
    rw [if_pos hsm]
    exact hst
  · rw [if_neg htm]
    have hmt : m < t := not_le.1 htm
    by_cases hsm : s ≤ m
    · rw [if_pos hsm]
      have hpos : 0 < k * (t - m) := mul_pos hk (by linarith)
      linarith
    · rw [if_neg hsm]
      have hks : 0 < k * (s - m) := mul_pos hk (by linarith [not_le.1 hsm])
      nlinarith

/-- **R1 the strong finite-segment rigidity**, from the frozen SG-29 §6 witness. -/
theorem rigidityStrongProps (S : LorentzSpacetimeC2 E X) : RigidityStrongProps S := by
  intro C hC γ₀ I₀ γ₁ I₁ hγ₀ hγ₁ a m b ham hmb hI₀ hI₁ hσ₀ hσ₁ hjoin hC₀ hC₁ hLM
  obtain ⟨k, Γ, J, hkpos, hΓmax, hmJ, hΓm, hΓvel, hI₀J, hI₁J, hEq₀, hEq₁, hATJ, hΓa, hΓT,
    hPWΓ, hCinΓ, hPT, hgraph⟩ :=
    geodesicSpliceRigidityProps S C hC γ₀ I₀ γ₁ I₁ hγ₀ hγ₁ a m b ham hmb hI₀ hI₁ hσ₀ hσ₁ hjoin
      hC₀ hC₁ hLM
  set T : ℝ := m + k * (b - m) with hT
  have hmT : m < T := by rw [hT]; nlinarith
  have haT : a < T := lt_trans ham hmT
  have hkne : k ≠ 0 := hkpos.ne'
  -- the shift as an affine map, and the open set of parameters mapping into `I₁`
  have hshiftfun : (fun s : ℝ => geodesicShift m k s) = fun s => k⁻¹ * s + (m - k⁻¹ * m) := by
    funext s
    exact geodesicShift_eq m k s hkne
  have hsetmem : m ∈ {s : ℝ | geodesicShift m k s ∈ I₁} := by
    show geodesicShift m k m ∈ I₁
    rw [geodesicShift_self]
    exact hI₁ ⟨le_refl m, hmb.le⟩
  have hsetopen : IsOpen {s : ℝ | geodesicShift m k s ∈ I₁} := by
    have hcont : Continuous (fun s : ℝ => geodesicShift m k s) := by
      rw [hshiftfun]; fun_prop
    exact hγ₁.1.preimage hcont
  -- pointwise affine form of the shifted second geodesic
  have hγ₁fun : (fun s : ℝ => γ₁ (geodesicShift m k s))
      = fun s => γ₁ (k⁻¹ * s + (m - k⁻¹ * m)) := by
    funext s
    rw [geodesicShift_eq m k s hkne]
  -- the same-`k` join velocity relation, read from the common geodesic's own germ at `m`
  have hev1 : (fun s => γ₁ (geodesicShift m k s)) =ᶠ[𝓝 m] Γ :=
    Set.EqOn.eventuallyEq_of_mem hEq₁ (hsetopen.mem_nhds hsetmem)
  have hvelL : vel (E := E) (fun s => γ₁ (geodesicShift m k s)) m
      = k⁻¹ • vel (E := E) γ₁ m := by
    rw [hγ₁fun, vel_comp_affine_local (E := E) (X := X) γ₁ k⁻¹ (m - k⁻¹ * m) m]
    have hk : k⁻¹ * m + (m - k⁻¹ * m) = m := by ring
    rw [hk]
  have hvelEq : k⁻¹ • vel (E := E) γ₁ m = vel (E := E) γ₀ m := by
    rw [← hvelL, vel_congr_curve (E := E) hev1, hΓvel]
  have hvelk : vel (E := E) γ₁ m = k • vel (E := E) γ₀ m := by
    have h := congrArg (fun v => k • v) hvelEq
    simpa [smul_smul, mul_inv_cancel₀ hkne] using h
  -- the geodesic's own causal value at the join, from the first piece
  have hgAm : S.gA Γ (vel Γ) (vel Γ) m ≤ 0 := by
    have h := (hσ₀.2 m ⟨ham.le, le_refl m⟩).2.2.2.1
    simpa [gA, hΓm, hΓvel] using h
  -- `[m,T]` maps into `[m,b]` under the shift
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
  -- R1a: the common geodesic is a single actual nonzero future causal `C¹` piece on `[a,T]`
  have hccΓ : S.CCPiece Γ a T := by
    refine ⟨haT, fun t ht => ?_⟩
    have htJ : t ∈ J := hATJ ht
    have hcont : ContinuousAt Γ t := hΓmax.1.continuousAt S htJ
    have hcd : ContDiffAt ℝ 1 (fun r => chartAt E (Γ t) (Γ r)) t := by
      obtain ⟨ρ, hρ, hKI, hKc⟩ := S.exists_chart_interval hΓmax.1 htJ
      have htK : t ∈ Ioo (t - ρ) (t + ρ) := ⟨by linarith, by linarith⟩
      have hgeo := LorentzSpacetimeC2.IsSpacetimeGeodesic.chart S hΓmax.1
        (chart_mem_atlas E (Γ t)) isOpen_Ioo isPreconnected_Ioo ⟨t, htK⟩ hKI hKc
      exact hgeo.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds htK)
    -- the branchwise actual velocity and future data
    have hbranch :
        (vel (E := E) Γ t = vel (E := E) γ₀ t ∧ S.IsFutureVecC2 (Γ t) (vel Γ t)) ∨
        (vel (E := E) Γ t = k⁻¹ • vel (E := E) γ₁ (geodesicShift m k t) ∧
          S.IsFutureVecC2 (Γ t) (vel Γ t)) := by
      by_cases htm : t ≤ m
      · left
        have htI₀ : t ∈ I₀ := hI₀ ⟨ht.1, htm⟩
        have hev : γ₀ =ᶠ[𝓝 t] Γ :=
          Set.EqOn.eventuallyEq_of_mem hEq₀ (hγ₀.1.mem_nhds htI₀)
        have hΓt : Γ t = γ₀ t := hev.self_of_nhds.symm
        have hvelΓ : vel (E := E) Γ t = vel (E := E) γ₀ t :=
          (vel_congr_curve (E := E) hev).symm
        refine ⟨hvelΓ, ?_⟩
        rw [hΓt, hvelΓ]
        exact (hσ₀.2 t ⟨ht.1, htm⟩).2.2.2.2
      · right
        have hmt : m < t := not_le.1 htm
        have htIcc : t ∈ Icc m T := ⟨hmt.le, ht.2⟩
        have htI₁ : geodesicShift m k t ∈ I₁ := hI₁ (hφmem t htIcc)
        have hev : Γ =ᶠ[𝓝 t] (fun s => γ₁ (geodesicShift m k s)) :=
          (Set.EqOn.eventuallyEq_of_mem hEq₁ (hsetopen.mem_nhds htI₁)).symm
        have hΓt : Γ t = γ₁ (geodesicShift m k t) := hev.self_of_nhds
        have hvelΓ : vel (E := E) Γ t = k⁻¹ • vel (E := E) γ₁ (geodesicShift m k t) := by
          rw [vel_congr_curve (E := E) hev, hγ₁fun,
            vel_comp_affine_local (E := E) (X := X) γ₁ k⁻¹ (m - k⁻¹ * m) t]
          congr 1
          unfold geodesicShift
          ring
        refine ⟨hvelΓ, ?_⟩
        rw [hΓt, hvelΓ]
        show (S.met (γ₁ (geodesicShift m k t))).g
          (chartAt E (γ₁ (geodesicShift m k t)) (γ₁ (geodesicShift m k t)))
          (S.timeVecC2 (γ₁ (geodesicShift m k t)))
          (k⁻¹ • vel (E := E) γ₁ (geodesicShift m k t)) < 0
        rw [ContinuousLinearMap.map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (inv_pos.2 hkpos) ((hσ₁.2 _ (hφmem t htIcc)).2.2.2.2)
    have hne : vel (E := E) Γ t ≠ 0 := by
      by_cases htm : t ≤ m
      · have hev : γ₀ =ᶠ[𝓝 t] Γ :=
          Set.EqOn.eventuallyEq_of_mem hEq₀ (hγ₀.1.mem_nhds (hI₀ ⟨ht.1, htm⟩))
        rw [← vel_congr_curve (E := E) hev]
        exact (hσ₀.2 t ⟨ht.1, htm⟩).2.2.1
      · have hmt : m < t := not_le.1 htm
        have htIcc : t ∈ Icc m T := ⟨hmt.le, ht.2⟩
        have htI₁ : geodesicShift m k t ∈ I₁ := hI₁ (hφmem t htIcc)
        have hev : Γ =ᶠ[𝓝 t] (fun s => γ₁ (geodesicShift m k s)) :=
          (Set.EqOn.eventuallyEq_of_mem hEq₁ (hsetopen.mem_nhds htI₁)).symm
        rw [vel_congr_curve (E := E) hev, hγ₁fun,
          vel_comp_affine_local (E := E) (X := X) γ₁ k⁻¹ (m - k⁻¹ * m) t]
        have hk' : k⁻¹ * t + (m - k⁻¹ * m) = geodesicShift m k t := by
          unfold geodesicShift
          ring
        rw [hk']
        exact smul_ne_zero (inv_ne_zero hkne)
          ((hσ₁.2 _ (hφmem t htIcc)).2.2.1)
    have hgA : S.gA Γ (vel Γ) (vel Γ) t ≤ 0 := by
      rw [hΓmax.1.gA_vel_const S htJ hmJ]
      exact hgAm
    have hfut : S.IsFutureVecC2 (Γ t) (vel Γ t) := by
      rcases hbranch with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · exact h
    exact ⟨hcont, hcd, hne, hgA, hfut⟩
  -- R1b: the maximality quantifiers transferred to the single piece
  have hLMΓ : LengthMaxIn S C Γ a T := by
    refine ⟨hPWΓ, hCinΓ, ?_⟩
    intro d u v hd hdC hdu hdv
    have hsa : splice γ₀ γ₁ m a = γ₀ a := splice_of_le ham.le
    have hsb : splice γ₀ γ₁ m b = γ₁ b := splice_of_gt hmb
    have hdu' : d u = splice γ₀ γ₁ m a := by
      rw [hsa]
      exact hdu.trans hΓa
    have hdv' : d v = splice γ₀ γ₁ m b := by
      rw [hsb]
      exact hdv.trans hΓT
    have hbound := hLM.2.2 d u v hd hdC hdu' hdv'
    rwa [hPT]
  exact ⟨k, Γ, J, hkpos, hΓmax, hmJ, hΓm, hΓvel, hvelk, hI₀J, hI₁J, hEq₀, hEq₁, hATJ,
    hΓa, hΓT, hccΓ, hPWΓ, hCinΓ, hPT, hLMΓ, geodesicTheta_continuous m k,
    geodesicTheta_strictMono hkpos, hgraph⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
