import SingularityLab.Geometry.C2PointConeTrigger
import SingularityLab.Geometry.C2PastConeAreaBridge
import SingularityLab.Geometry.C2FutureNullPlateauBudget
import SingularityLab.Geometry.SG31Budget
import SingularityLab.MatrixODE.PlateauBudget

/-! Actual original-vertex Jacobi focusing from finite curvature budgets, with explicit regular-section normalization. -/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
noncomputable section
namespace SingularityLab.MatrixODE
open Set Matrix

/-- Constant right change of actual Jacobi columns; no value of A is inverted at the vertex. -/
theorem coneRebase_initial {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ)
    (hdet : A.det ≠ 0) :
    A * A⁻¹ = 1 ∧ theta (A * A⁻¹) (P * A⁻¹) = theta A P := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨hAA, ?_⟩
  rw [hAA]
  simp only [theta, expTensor, inv_one, Matrix.mul_one]

/-- Zero Wronskian is preserved by the actual constant right column change. -/
theorem coneRebase_wronskian {d : ℕ} (A P C : Matrix (Fin d) (Fin d) ℝ) :
    wronskian (A*C) (P*C) = C.transpose * wronskian A P * C := by
  simp only [wronskian, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

theorem coneRebase_matrix_system {d : ℕ}
    {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {D : Set ℝ}
    (hA : ∀ t∈D, HasMDerivAt A (P t) t)
    (hP : ∀ t∈D, HasMDerivAt P (-(K t*A t)) t) (C : Matrix (Fin d) (Fin d) ℝ) :
    (∀ t∈D, HasMDerivAt (fun s => A s*C) (P t*C) t) ∧
    (∀ t∈D, HasMDerivAt (fun s => P s*C) (-(K t*(A t*C))) t) := by
  constructor
  · intro t ht
    simpa only [Matrix.mul_zero, add_zero] using (hA t ht).mul (HasMDerivAt.const C t)
  · intro t ht
    simpa only [Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc]
      using (hP t ht).mul (HasMDerivAt.const C t)

end SingularityLab.MatrixODE

namespace SingularityLab.Geometry
open Set Matrix MatrixODE Filter Topology SG31Spec SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

noncomputable def coneRebasedJacobi {d : ℕ} (J : Fin d → ℝ → E)
    (C : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) (t : ℝ) : E :=
  ∑ i, C i j • J i t

/-- The normalized columns are actual Jacobi fields and KEEP their original source zero. -/
theorem coneRebasedJacobi_actual {d : ℕ} {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) {J e : Fin d → ℝ → E}
    (hJ : ∀ j, S.IsJacobiAlong G (J j) D) {a₀ : ℝ} (hJ0 : ∀ j, J j a₀ = 0)
    (C : Matrix (Fin d) (Fin d) ℝ) :
    (∀ j, S.IsJacobiAlong G (coneRebasedJacobi J C j) D) ∧
    (∀ j, coneRebasedJacobi J C j a₀ = 0) ∧
    (∀ t∈D, S.jacobiMatA G e (coneRebasedJacobi J C) t = S.jacobiMatA G e J t*C) ∧
    (∀ t∈D, S.jacobiMatA' G e (coneRebasedJacobi J C) t = S.jacobiMatA' G e J t*C) := by
  have hs (j : Fin d) := IsJacobiAlong.sum S hG Finset.univ (fun i => C i j) (fun i _ => hJ i)
  have hwhole (j : Fin d) : coneRebasedJacobi J C j =
      (fun t => ∑ i, C i j • J i t) := rfl
  have hcov : ∀ j t, t∈D → S.covDA G (coneRebasedJacobi J C j) t =
      ∑ i, C i j • S.covDA G (J i) t := by
    intro j t ht
    rw [hwhole j]
    exact (hs j).2 t ht
  refine ⟨fun j => ?_, fun j => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hwhole j]
    exact (hs j).1
  · simp only [coneRebasedJacobi, hJ0, smul_zero, Finset.sum_const_zero]
  · ext i j
    simp only [jacobiMatA, gA, coneRebasedJacobi, map_sum, map_smul,
      smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ext i j
    simp only [jacobiMatA', gA, hcov j t ht, map_sum, map_smul,
      smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The regular section is normalized by A(t1)⁻¹ while every actual column still vanishes
at the ORIGINAL a0. The log-area expansion is unchanged. -/
theorem coneSource_normalized_at_regular {d : ℕ} {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsSpacetimeGeodesic G D) {J e : Fin d → ℝ → E}
    (hJ : ∀ j, S.IsJacobiAlong G (J j) D) {a₀ t₁ : ℝ}
    (h0 : a₀∈D) (ht₁ : t₁∈D) (hJ0 : ∀ j, J j a₀=0)
    (hdet : (S.jacobiMatA G e J t₁).det ≠ 0) :
    ∃ Jhat : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong G (Jhat j) D) ∧
      (∀ j, Jhat j a₀=0) ∧ S.jacobiMatA G e Jhat t₁=1 ∧
      theta (S.jacobiMatA G e Jhat t₁) (S.jacobiMatA' G e Jhat t₁) =
        theta (S.jacobiMatA G e J t₁) (S.jacobiMatA' G e J t₁) := by
  let C := (S.jacobiMatA G e J t₁)⁻¹
  let Jhat := coneRebasedJacobi J C
  obtain ⟨hhat,hsource,hAhat,hPhat⟩ := S.coneRebasedJacobi_actual hG hJ hJ0 C
  refine ⟨Jhat,hhat,hsource,?_,?_⟩
  · rw [hAhat t₁ ht₁]
    exact (coneRebase_initial _ (S.jacobiMatA' G e J t₁) hdet).1
  · rw [hAhat t₁ ht₁,hPhat t₁ ht₁]
    exact (coneRebase_initial _ (S.jacobiMatA' G e J t₁) hdet).2

/-- Finite-budget criterion on arbitrary actual D. The output is (a0,b), never (t1,b). -/
theorem c2_pointSource_conjugate_of_finite_plateau
    (hdim : Module.finrank ℝ E = 4)
    {G : ℝ → X} {D : Set ℝ} {l : ℝ → E} {e J : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong G l e D) (hJ : ∀ j, S.IsJacobiAlong G (J j) D)
    {a₀ t₁ R : ℝ} (h0 : a₀∈D) (h01 : a₀<t₁) (hR : 0<R)
    (hsub : Icc t₁ (t₁+2*R) ⊆ D)
    (hJ0 : ∀ j, J j a₀=0) (hDJ0 : ∀ j, S.covDA G (J j) a₀=e j a₀)
    (hdet : (S.jacobiMatA G e J t₁).det ≠ 0)
    (hcost : indexCost 2 (S.ricA G) t₁ R <
      -theta (S.jacobiMatA G e J t₁) (S.jacobiMatA' G e J t₁)) :
    ∃ b : ℝ, t₁<b ∧ b≤t₁+2*R ∧ b∈D ∧ S.IsConjugateAlong G D a₀ b := by
  have hdim' : Module.finrank ℝ E = 2+1+1 := by omega
  let A := S.jacobiMatA G e J
  let P := S.jacobiMatA' G e J
  let K := S.tidalA G e
  have hG := hF.geod
  have ht₁ : t₁∈D := hsub ⟨le_rfl, by linarith⟩
  have hp := S.pointSource_perp hG hJ h0 hJ0 hDJ0 (hF.perp_k a₀ h0)
  have hA : ∀ t∈D, HasMDerivAt A (P t) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA hG hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
  have hP : ∀ t∈D, HasMDerivAt P (-(K t*A t)) t := fun t ht =>
    S.hasMDerivAt_jacobiMatA'_null hF hdim' hJ (fun j t ht => (hp j t ht).1) ht
  obtain ⟨hA0,hP0⟩ := S.pointSource_mats (hF.orthonormal a₀ h0) hJ0 hDJ0
  have hW : wronskian (A t₁) (P t₁)=0 :=
    S.wronskian_zero hG h0 hA hP hA0 hP0 ht₁
  have hKc : ContinuousOn K D := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    S.continuousOn_tidalA hG (fun k t ht => (hF.parallel k t ht).1) i j
  have htr : indexCost 2 (fun t => (K t).trace) t₁ R = indexCost 2 (S.ricA G) t₁ R :=
    indexCost_congr hR.le (fun t ht => S.tidalA_trace_null hF hdim' (hsub ht))
  have hc : indexCost 2 (fun t => (K t).trace) t₁ R < -theta (A t₁) (P t₁) := by
    rw [htr]
    exact hcost
  obtain ⟨b,hb,hbR,hAb⟩ := exists_det_zero_of_indexCost hG.1 hG.2.1 hR hsub hA hP
    (fun t _ => S.tidalA_symm G e t)
    (fun t ht => hKc.continuousAt (hG.1.mem_nhds (hsub ht))) hdet hW hc
  have hbD : b∈D := hsub ⟨hb.le,hbR⟩
  obtain ⟨W,hWJ,hWa,hWb,hDW0,_,_⟩ :=
    S.conjugate_of_det_zero_null_along hF hdim' hJ h0 hbD (h01.trans hb) hJ0 hDJ0 hAb
  exact ⟨b,hb,hbR,hbD,hG,h0,hbD,h01.trans hb,W,hWJ,hWa,hDW0,hWb⟩

/-- Completeness is used only INSIDE this reduction to provide D=univ for the budget line. -/
theorem c2_reconverging_source_conjugate_of_plateau
    (hdim : Module.finrank ℝ E = 4) [Fact (Module.finrank ℝ E = 4)]
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget)
    {G : ℝ → X} {D : Set ℝ} {t₁ θ₁ : ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D) (h0 : (0:ℝ)∈D)
    (hC0 : S.C2ConeAt (G 0) (vel (E:=E) G 0))
    (hrec : C2ReconvergingAt S 2 G D t₁ θ₁) :
    ∃ R : ℝ, 0<R ∧ ∃ b : ℝ, t₁<b ∧ b≤t₁+2*R ∧ b∈D ∧
      S.IsConjugateAlong G D 0 b := by
  obtain ⟨l,e,J,hF,hJ,hJ0,hDJ0,ht₁,ht₁0,hdet,hθ,hθneg⟩ := hrec
  have hCD : ∀ t∈D, S.C2ConeAt (G t) (vel (E:=E) G t) :=
    hG.1.future_causal_of_initial h0 hC0.1 hC0.2.1 hC0.2.2
  have hD : D=univ := hcomplete G D hG hCD
  have hmem (t:ℝ) : t∈D := by rw [hD]; exact mem_univ t
  have hgeo : S.IsSpacetimeGeodesic G univ := by simpa only [hD] using hG.1
  have hB := hbudget G hgeo (fun t => hCD t (hmem t))
    (fun t => hF.null t (hmem t)) t₁ θ₁ hθneg
  obtain ⟨R,hR,hcost⟩ := hB
  have hc : indexCost 2 (S.ricA G) t₁ R <
      -theta (S.jacobiMatA G e J t₁) (S.jacobiMatA' G e J t₁) := by
    rw [hθ]
    exact hcost
  obtain ⟨b,hb,hbR,hbD,hconj⟩ := S.c2_pointSource_conjugate_of_finite_plateau hdim
    hF hJ h0 ht₁0 hR (fun t _ => hmem t) hJ0 hDJ0 hdet hc
  exact ⟨R,hR,b,hb,hbR,hbD,hconj⟩

/-- Exact actual area/vertex input supplies the ORIGINAL source-Jacobi family. -/
theorem c2_pointConeArea_conjugate_of_plateau
    [Fact (Module.finrank ℝ E = 4)]
    (hcomplete : S.C2IsCausallyComplete) (hbudget : S.C2FutureNullPlateauBudget)
    {p : X} {k : E} (hk : S.C2ConeAt p k)
    (harea : S.C2PointConeAreaReconvergingDir p k) :
    ∃ b : ℝ, 0<b ∧ b∈S.maxDom p k 0 ∧
      S.IsConjugateAlong (S.maxGeo p k 0) (S.maxDom p k 0) 0 b := by
  obtain ⟨t₁,θ₁,hR⟩ := c2ReconvergingAt_of_pointConeArea harea
  have ht₁ : 0<t₁ := by
    obtain ⟨_,_,_,_,_,_,_,_,ht,_⟩ := hR
    exact ht
  obtain ⟨h0,hp,hv,hm,_⟩ := S.maxGeo_spec p k 0
  have hinit : S.C2ConeAt (S.maxGeo p k 0 0) (vel (E:=E) (S.maxGeo p k 0) 0) := by
    rw [hp,hv]
    exact hk
  obtain ⟨R,hR,b,hb,_,hbD,hconj⟩ := S.c2_reconverging_source_conjugate_of_plateau
    (Fact.out : Module.finrank ℝ E = 4) hcomplete hbudget hm h0 hinit hR
  exact ⟨b,ht₁.trans hb,hbD,hconj⟩

/-- Same G/D conjugacy is metric-only: time orientation does not move the source. -/
theorem conePlateau_rev_conjugate_iff {G : ℝ → X} {D : Set ℝ} {a b : ℝ} :
    (revC2 S).IsConjugateAlong G D a b ↔ S.IsConjugateAlong G D a b := Iff.rfl

/-- ALL original future v are retained; their tested past rays are the SAME original -v maxGeo/D. -/
theorem C2PastConeAreaReconvergence.source_conjugate_of_plateau
    [Fact (Module.finrank ℝ E = 4)] {p : X} (harea : S.C2PastConeAreaReconvergence p)
    (hcomplete : S.C2IsCausallyComplete) (hbudget : (revC2 S).C2FutureNullPlateauBudget)
    (v : E) (hv : S.C2ConeAt p v)
    (hnull : (S.met p).g (chartAt E p p) v v=0) :
    ∃ b : ℝ, 0<b ∧ b∈S.maxDom p (-v) 0 ∧
      S.IsConjugateAlong (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) 0 b := by
  obtain ⟨t₁,θ₁,hR⟩ := (harea.toReconverging (Fact.out : Module.finrank ℝ E=4)) v hv hnull
  have ht₁ : 0<t₁ := by
    obtain ⟨_,_,_,_,_,_,_,_,ht,_⟩ := hR
    exact ht
  obtain ⟨h0,hp,hvel,hm,_⟩ := S.maxGeo_spec p (-v) 0
  have hmax : (revC2 S).IsMaximalSpacetimeGeodesic
      (S.maxGeo p (-v) 0) (S.maxDom p (-v) 0) := revC2_isMaximalSpacetimeGeodesic.mpr hm
  have hinit : (revC2 S).C2ConeAt (S.maxGeo p (-v) 0 0)
      (vel (E:=E) (S.maxGeo p (-v) 0) 0) := by
    rw [hp,hvel]
    exact revC2_cone_neg hv
  obtain ⟨R,hR,b,hb,_,hbD,hconj⟩ :=
    (revC2 S).c2_reconverging_source_conjugate_of_plateau
      (Fact.out : Module.finrank ℝ E=4) hcomplete.reverse_c2 hbudget hmax h0 hinit
      (revC2_reconvergingAt.mpr hR)
  exact ⟨b,ht₁.trans hb,hbD,(S.conePlateau_rev_conjugate_iff).mp hconj⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
