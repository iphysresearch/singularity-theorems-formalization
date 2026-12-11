import SingularityLab.Geometry.C2FiniteCanonicalCompatibility
import SingularityLab.Geometry.C2PostFocalAssemblyHelpers

/-!
Actual finite corrected mismatch and exact final physical node.
All hypotheses are the actual equality/regularity conclusions already constructed from SG39,
the actual null frame and the genuine strict atlas grids. No TLPiece/Chron provider.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

namespace SingularityLab.Geometry

open Set Filter Topology Asymptotics SG35Spec SG40Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Every canonical correction mismatch is actually o(s²), from the actual raw joining,
actual raw C⁰ and the already-proved same-global-ν/same-physical-partner equalities. -/
theorem c2_finite_corrected_mismatch_isLittleO {N : ℕ} {γ : ℝ → X} {n : ℝ → E}
    {ν : ℝ → ℝ} {Le : ℕ → ℝ → E} {νe : ℕ → ℝ → ℝ} {T : ℕ → ℝ}
    {e : ℕ → OpenPartialHomeomorph X E} {R : ℕ → ℝ → ℝ → X}
    (hstep : ∀ i < N, T i < T (i + 1)) (he : ∀ i < N, e i ∈ atlas E X)
    (hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source)
    (hLe : ∀ i < N, EqOn (Le i) (rep (e i) γ n) (Icc (T i) (T (i + 1))))
    (hνe : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1))))
    (hbase : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), (R i) 0 =ᶠ[𝓝 t] γ)
    (hrawcont : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)),
      ContinuousAt (fun p : ℝ × ℝ => R i p.1 p.2) (0, t))
    (hrawjoin : ∀ i : ℕ, 0 < i → i < N → ∀ᶠ s in 𝓝 (0 : ℝ),
      R (i - 1) s (T i) = R i s (T i)) :
    let C := fun i => chartCorr (e i) (R i) (νe i) (Le i)
    ∀ i : ℕ, 0 < i → i < N →
      c2JunctionMismatch (e i) (C (i - 1)) (C i) (T i) =o[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 2) := by
  dsimp only
  intro i hi0 hiN
  have hp : i - 1 < N := by omega
  have hpi : i - 1 + 1 = i := by omega
  have ha : T i ∈ Icc (T i) (T (i + 1)) := ⟨le_rfl, (hstep i hiN).le⟩
  have hb : T i ∈ Icc (T (i - 1)) (T (i - 1 + 1)) := by
    rw [hpi]
    exact ⟨by simpa only [hpi] using (hstep (i - 1) hp).le, le_rfl⟩
  have hv := c2_finite_canonical_junction_values hstep he hsrc hLe hνe i hi0 hiN
  have hcont : ContinuousAt (fun s : ℝ => R (i - 1) s (T i)) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => R (i - 1) p.1 p.2)
      (f := fun s : ℝ => (s, T i)) (hrawcont (i - 1) hp (T i) hb)
      (show ContinuousAt (fun s : ℝ => (s, T i)) 0 from
        continuousAt_id.prodMk continuousAt_const)
  exact c2_raw_chartCorr_junction_isLittleO
    (FL := R (i - 1)) (FR := R i) (νL := νe (i - 1)) (νR := νe i)
    (VL := Le (i - 1)) (VR := Le i) (x := γ (T i)) (a := T i)
    (he (i - 1) hp) (he i hiN)
    (hsrc (i - 1) hp (T i) hb) (hsrc i hiN (T i) ha)
    hcont (hbase (i - 1) hp (T i) hb).self_of_nhds (hrawjoin i hi0 hiN) hv.1 hv.2

/-- The final canonical node is EXACTLY the specified physical endpoint for ALL s.
This uses νe_last(b)=ν(b)=0 and actual chart source; no endpoint approximation remains. -/
theorem c2_final_canonical_node_eq {N : ℕ} (hN : 0 < N)
    {γ : ℝ → X} {ν : ℝ → ℝ} {Le : ℕ → ℝ → E} {νe : ℕ → ℝ → ℝ}
    {T : ℕ → ℝ} {e : ℕ → OpenPartialHomeomorph X E} {R : ℕ → ℝ → ℝ → X} {b : ℝ}
    (hstep : ∀ i < N, T i < T (i + 1)) (hTN : T N = b) (hνb : ν b = 0)
    (hsrc : ∀ i < N, ∀ t ∈ Icc (T i) (T (i + 1)), γ t ∈ (e i).source)
    (hνe : ∀ i < N, EqOn (νe i) ν (Icc (T i) (T (i + 1))))
    (hrawlast : ∀ s : ℝ, R (N - 1) s b = γ b) :
    let C := fun i => chartCorr (e i) (R i) (νe i) (Le i)
    ∀ s : ℝ, c2CanonicalCellNode C T s N = γ b := by
  dsimp only
  have hlast : N - 1 < N := by omega
  have hpred : N - 1 + 1 = N := by omega
  have hb : b ∈ Icc (T (N - 1)) (T (N - 1 + 1)) := by
    rw [hpred, hTN]
    exact ⟨by simpa only [hpred, hTN] using (hstep (N - 1) hlast).le, le_rfl⟩
  have hνlast : νe (N - 1) b = 0 := ((hνe (N - 1) hlast) hb).trans hνb
  have hsrcb := hsrc (N - 1) hlast b hb
  intro s
  have hNz : N ≠ 0 := by omega
  simp only [c2CanonicalCellNode, if_neg hNz, hTN, chartCorr, hνlast,
    mul_zero, zero_smul, add_zero, hrawlast s]
  exact (e (N - 1)).left_inv hsrcb

end SingularityLab.Geometry
