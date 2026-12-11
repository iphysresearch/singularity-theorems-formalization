import SingularityLab.Geometry.C2AlongFrame

/-!
# SG-20 core: summary theorems of the general `C²` geodesic-deviation theory

Each theorem below packages production results of `C2AlongLocal`, `LorentzFrameAlg`, `C2Along`
and `C2AlongFrame` with exactly the statement of one SG-20 C1 target
(`SG20Spec`): curvature algebra, the true Jacobi system, the chart dictionary, germ/linearity,
whole-interval parallel transport and Jacobi initial-value problem, timelike/null frames, the
continuous tidal matrix bridge in both branches, general matrix initial data and point-source data.
The one-way consistency with the frozen smooth layer is `LorentzSpacetime.toC2_alongBridge` in
`C2AlongBridge` (not imported here, so this core module does not see the bridge).  General: arbitrary finite-dimensional `E`,
arbitrary `X`, arbitrary `S : LorentzSpacetimeC2 E X`, arbitrary space-time geodesic.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

section Chart

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §4.1 curvature algebra of the actual `C²` Riemann tensor. -/
theorem curvature_algebra :
    ∀ (M : LorentzMetricC2 E) (x : E), x ∈ M.U → ∀ u v w z : E,
      M.riem x u v w = -M.riem x v u w ∧
      M.riem x u v w + M.riem x v w u + M.riem x w u v = 0 ∧
      M.g x (M.riem x u v w) z + M.g x w (M.riem x u v z) = 0 ∧
      M.g x (M.riem x u v w) z = M.g x (M.riem x w z u) v :=
  fun M _ hx u v w z => ⟨M.riem_antisymm u v w, M.bianchi hx u v w, M.g_riem_antisymm hx u v w z,
    M.riem_pair hx u v w z⟩

/-- §4.3 (chart level) the true first-order Jacobi system. -/
theorem jacobi_system :
    ∀ (M : LorentzMetricC2 E) (c : ℝ → E) (I : Set ℝ), M.IsGeodesic c I →
      (∀ q : E × E, ContinuousOn (fun t => (q.2 - M.Γ (c t) (deriv c t) q.1,
        -M.riem (c t) q.1 (deriv c t) (deriv c t) - M.Γ (c t) (deriv c t) q.2)) I) ∧
      (∀ (K : Set ℝ) (J : ℝ → E), K ⊆ I → M.IsJacobiField c J K → ∀ t ∈ K,
        HasDerivAt J (M.covD c J t - M.Γ (c t) (deriv c t) (J t)) t ∧
        HasDerivAt (M.covD c J) (-M.riem (c t) (J t) (deriv c t) (deriv c t) -
          M.Γ (c t) (deriv c t) (M.covD c J t)) t) ∧
      (∀ (K : Set ℝ) (J P : ℝ → E), IsOpen K → K ⊆ I →
        (∀ t ∈ K, HasDerivAt J (P t - M.Γ (c t) (deriv c t) (J t)) t ∧
          HasDerivAt P (-M.riem (c t) (J t) (deriv c t) (deriv c t) -
            M.Γ (c t) (deriv c t) (P t)) t) →
        (∀ t ∈ K, M.covD c J t = P t) ∧ M.IsJacobiField c J K) :=
  fun _ _ _ h => ⟨fun q => LorentzMetricC2.continuousOn_jacobiSys_apply h q,
    fun _ _ _ hJ _ ht => hJ.hasDerivAt_sys ht,
    fun _ _ _ hK _ hs => LorentzMetricC2.isJacobiField_of_sys hK hs⟩

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- §4.1 chart dictionary in every atlas chart. -/
theorem chart_dictionary :
    ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
      (∀ t ∈ I, ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), γ t ∈ e.source →
        (∀ V W : ℝ → E, S.gA γ V W t = (S.metric e he).g (e (γ t)) (rep e γ V t) (rep e γ W t)) ∧
        (∀ U V W : ℝ → E, rep e γ (S.riemA γ U V W) t =
          (S.metric e he).riem (e (γ t)) (rep e γ U t) (rep e γ V t) (rep e γ W t)) ∧
        S.ricA γ t = (S.metric e he).ricci (e (γ t)) (deriv (fun s => e (γ s)) t)
          (deriv (fun s => e (γ s)) t) ∧
        (∀ V : ℝ → E, AlongDiffAt γ V t ↔ DifferentiableAt ℝ (rep e γ V) t) ∧
        (∀ V : ℝ → E, AlongDiffAt γ V t →
          rep e γ (S.covDA γ V) t = (S.metric e he).covD (fun s => e (γ s)) (rep e γ V) t) ∧
        (∀ V : ℝ → E, S.ParallelAt γ V t ↔ HasDerivAt (rep e γ V)
          (-(S.metric e he).Γ (e (γ t)) (deriv (fun s => e (γ s)) t) (rep e γ V t)) t)) ∧
      (∀ (K : Set ℝ) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (J : ℝ → E), IsOpen K →
        K ⊆ I → (∀ s ∈ K, γ s ∈ e.source) →
        (S.IsJacobiAlong γ J K ↔ (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) K)) := by
  intro γ I hγ
  refine ⟨fun t ht e he hte => ⟨fun V W => S.gA_chart he hte, fun U V W => S.riemA_chart he hte,
    ?_, fun V => alongDiffAt_iff_chart (hγ.curveDiffAt S ht) he hte,
    fun V hV => S.rep_covDA (hγ.curveDiffAt S ht) hV he hte,
    fun V => S.parallelAt_iff_chart (hγ.curveDiffAt S ht) he hte⟩,
    fun K e he J hK hKI hKe => S.isJacobiAlong_iff_chart hγ hK hKI he hKe⟩
  rw [S.ricA_chart he hte, ← deriv_chart (hγ.curveDiffAt S ht) he hte]

/-- §4.1 germ, linearity and restriction. -/
theorem along_germ :
    (∀ (γ : ℝ → X) (V W : ℝ → E) (t : ℝ), V =ᶠ[𝓝 t] W →
      S.covDA γ V t = S.covDA γ W t ∧ (S.ParallelAt γ V t ↔ S.ParallelAt γ W t) ∧
        (S.JacobiAt γ V t ↔ S.JacobiAt γ W t)) ∧
    (∀ (γ : ℝ → X) (V W : ℝ → E) (c t : ℝ), AlongDiffAt γ V t → AlongDiffAt γ W t →
      S.covDA γ (V + W) t = S.covDA γ V t + S.covDA γ W t ∧
        S.covDA γ (c • V) t = c • S.covDA γ V t) ∧
    (∀ (γ : ℝ → X) (V : ℝ → E) (I K : Set ℝ), K ⊆ I →
      (S.IsParallelAlong γ V I → S.IsParallelAlong γ V K) ∧
        (S.IsJacobiAlong γ V I → S.IsJacobiAlong γ V K)) :=
  ⟨fun _ _ _ _ h => ⟨S.covDA_congr h, ⟨ParallelAt.congr S h, ParallelAt.congr S h.symm⟩,
      ⟨JacobiAt.congr S h, JacobiAt.congr S h.symm⟩⟩,
    fun _ _ _ c _ hV hW => ⟨S.covDA_add hV hW, S.covDA_smul c hV⟩,
    fun _ _ _ _ hKI => ⟨fun h t ht => h t (hKI ht), fun h t ht => h t (hKI ht)⟩⟩

/-- §4.2 parallel transport on the whole parameter set. -/
theorem parallel_transport :
    ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
      (∀ t₀ ∈ I, ∀ v : E, ∃ V : ℝ → E, S.IsParallelAlong γ V I ∧ V t₀ = v) ∧
      (∀ (V W : ℝ → E) (t₀ : ℝ), t₀ ∈ I → S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
        V t₀ = W t₀ → EqOn V W I) ∧
      (∀ (V W : ℝ → E) (c : ℝ), S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
        S.IsParallelAlong γ (V + W) I ∧ S.IsParallelAlong γ (c • V) I) ∧
      (∀ V W : ℝ → E, S.IsParallelAlong γ V I → S.IsParallelAlong γ W I →
        ∀ s ∈ I, ∀ t ∈ I, S.gA γ V W s = S.gA γ V W t) ∧
      S.IsParallelAlong γ (vel γ) I :=
  fun _ _ hγ => ⟨fun _ ht₀ v => S.exists_parallelAlong hγ ht₀ v,
    fun _ _ _ ht₀ hV hW h0 => IsParallelAlong.eqOn S hγ hγ.1 hγ.2.1 subset_rfl hV hW ht₀ h0,
    fun _ _ c hV hW => ⟨IsParallelAlong.add S hV hW, IsParallelAlong.smul S c hV⟩,
    fun _ _ hV hW _ hs _ ht => IsParallelAlong.gA_const S hγ hV hW hs ht, hγ.parallel_vel S⟩

/-- §4.3 the Jacobi initial-value problem on the whole parameter set. -/
theorem jacobi_ivp :
    ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
      (∀ t₀ ∈ I, ∀ j p : E, ∃ J : ℝ → E, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p) ∧
      (∀ (J₁ J₂ : ℝ → E) (t₀ : ℝ), t₀ ∈ I → S.IsJacobiAlong γ J₁ I → S.IsJacobiAlong γ J₂ I →
        J₁ t₀ = J₂ t₀ → S.covDA γ J₁ t₀ = S.covDA γ J₂ t₀ →
        EqOn J₁ J₂ I ∧ EqOn (S.covDA γ J₁) (S.covDA γ J₂) I) ∧
      (∀ (ι : Type) (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E),
        (∀ j ∈ s, S.IsJacobiAlong γ (J j) I) →
        S.IsJacobiAlong γ (fun τ => ∑ j ∈ s, c j • J j τ) I ∧
          ∀ t ∈ I, S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t =
            ∑ j ∈ s, c j • S.covDA γ (J j) t) := by
  intro γ I hγ
  refine ⟨fun _ ht₀ j p => S.exists_jacobiAlong hγ ht₀ j p,
    fun _ _ _ ht₀ h₁ h₂ hJ hP => ?_, fun _ s c _ hJ => IsJacobiAlong.sum S hγ s c hJ⟩
  have key := IsJacobiAlong.eqOn₂ S hγ hγ.1 hγ.2.1 subset_rfl h₁ h₂ ht₀ hJ hP
  exact ⟨fun r hr => (key hr).1, fun r hr => (key hr).2⟩

/-- §4.4 timelike parallel orthonormal frames. -/
theorem timelike_frame :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ), S.IsSpacetimeGeodesic γ I →
      ∀ t₀ ∈ I, S.gA γ (vel γ) (vel γ) t₀ = -1 →
        (∃ e₀ : Fin d → E,
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
          ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
            if i = j then 1 else 0) ∧
        (∀ e₀ : Fin d → E,
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) →
          (∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
            if i = j then 1 else 0) →
          ∃ e : Fin d → ℝ → E, S.IsTimelikeFrameAlong γ e I ∧ ∀ i, e i t₀ = e₀ i) :=
  fun _ hdim γ _ hγ t₀ ht₀ hunit => ⟨S.timelike_initial_frame hdim γ t₀ hunit,
    fun e₀ hp ho => S.transport_timelikeFrame hγ ht₀ hunit e₀ hp ho⟩

/-- §4.4 null parallel frames. -/
theorem null_frame :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ),
      S.IsSpacetimeGeodesic γ I → ∀ t₀ ∈ I, S.gA γ (vel γ) (vel γ) t₀ = 0 →
        vel (E := E) γ t₀ ≠ 0 →
        (∃ (l₀ : E) (e₀ : Fin d → E),
          (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0 ∧
          (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1 ∧
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) ∧
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0) ∧
          ∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
            if i = j then 1 else 0) ∧
        (∀ (l₀ : E) (e₀ : Fin d → E),
          (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ l₀ = 0 →
          (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) l₀ = -1 →
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (vel γ t₀) (e₀ i) = 0) →
          (∀ i, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) l₀ (e₀ i) = 0) →
          (∀ i j, (S.met (γ t₀)).g (chartAt E (γ t₀) (γ t₀)) (e₀ i) (e₀ j) =
            if i = j then 1 else 0) →
          ∃ (l : ℝ → E) (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I ∧ l t₀ = l₀ ∧
            (∀ i, e i t₀ = e₀ i) ∧ ∀ t ∈ I, vel (E := E) γ t ≠ 0) :=
  fun _ hdim γ _ hγ t₀ ht₀ hnull hne => ⟨S.null_initial_frame hdim γ t₀ hnull hne,
    fun l₀ e₀ hll hkl hke hle hee => S.transport_nullFrame hγ ht₀ hnull l₀ e₀ hll hkl hke hle hee⟩

/-- §4.4 timelike tidal bridge on the whole interval. -/
theorem tidal_timelike :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
      S.IsTimelikeFrameAlong γ e I →
        (∀ i j, ContinuousOn (fun t => S.tidalA γ e t i j) I) ∧
        (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
        (∀ t ∈ I, (S.tidalA γ e t).trace = S.ricA γ t) ∧
        ∀ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) → ∀ t₀ ∈ I,
          (∀ j, S.gA γ (vel γ) (J j) t₀ = 0) → (∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) →
          (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) := by
  intro d hdim γ I e hF
  refine ⟨fun i j => S.continuousOn_tidalA hF.geod (fun i t ht => (hF.parallel i t ht).1) i j,
    fun t _ => S.tidalA_symm γ e t, fun t ht => S.tidalA_trace_timelike hF hdim ht,
    fun J hJ t₀ ht₀ h0 h1 => ?_⟩
  have hp := fun j t (ht : t ∈ I) => IsJacobiAlong.perp S hF.geod (hJ j) ht₀ (h0 j) (h1 j) ht
  exact ⟨hp, fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel
      (fun j t ht => (hJ j t ht).1.1) ht,
    fun t ht => S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ (fun j t ht => (hp j t ht).1) ht⟩

/-- §4.4 null (screen) tidal bridge on the whole interval. -/
theorem tidal_null :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
      (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I →
        (∀ i j, ContinuousOn (fun t => S.tidalA γ e t i j) I) ∧
        (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
        (∀ t ∈ I, (S.tidalA γ e t).trace = S.ricA γ t) ∧
        ∀ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) → ∀ t₀ ∈ I,
          (∀ j, S.gA γ (vel γ) (J j) t₀ = 0) → (∀ j, S.gA γ (vel γ) (S.covDA γ (J j)) t₀ = 0) →
          (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) := by
  intro d hdim γ I l e hF
  refine ⟨fun i j => S.continuousOn_tidalA hF.geod (fun i t ht => (hF.parallel i t ht).1) i j,
    fun t _ => S.tidalA_symm γ e t, fun t ht => S.tidalA_trace_null hF hdim ht,
    fun J hJ t₀ ht₀ h0 h1 => ?_⟩
  have hp := fun j t (ht : t ∈ I) => IsJacobiAlong.perp S hF.geod (hJ j) ht₀ (h0 j) (h1 j) ht
  exact ⟨hp, fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel
      (fun j t ht => (hJ j t ht).1.1) ht,
    fun t ht => S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht⟩

/-- §4.4 general matrix initial data (timelike). -/
theorem matrixInit_timelike :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
      S.IsTimelikeFrameAlong γ e I → ∀ t₀ ∈ I, ∀ A₀ P₀ : Matrix (Fin d) (Fin d) ℝ,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
          (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
          (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
          S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀ :=
  fun _ _ _ _ _ hF t₀ ht₀ A₀ P₀ =>
    S.matrixInit hF.geod ht₀ (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀) A₀ P₀

/-- §4.4 general matrix initial data (null screen). -/
theorem matrixInit_null :
    ∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
      (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I → ∀ t₀ ∈ I,
        ∀ A₀ P₀ : Matrix (Fin d) (Fin d) ℝ,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧
          (∀ j, ∀ t ∈ I, S.gA γ (vel γ) (J j) t = 0 ∧ S.gA γ (vel γ) (S.covDA γ (J j)) t = 0) ∧
          (∀ j, J j t₀ = ∑ i, A₀ i j • e i t₀) ∧ (∀ j, S.covDA γ (J j) t₀ = ∑ i, P₀ i j • e i t₀) ∧
          S.jacobiMatA γ e J t₀ = A₀ ∧ S.jacobiMatA' γ e J t₀ = P₀ :=
  fun _ _ _ _ _ _ hF t₀ ht₀ A₀ P₀ =>
    S.matrixInit hF.geod ht₀ (hF.perp_k t₀ ht₀) (hF.orthonormal t₀ ht₀) A₀ P₀

/-- §4.4 point-source data (timelike and null), with the full matrix-ODE data on `I`. -/
theorem point_source :
    (∀ (d : ℕ), Module.finrank ℝ E = d + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E),
      S.IsTimelikeFrameAlong γ e I → ∀ t₀ ∈ I,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
          (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
          S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
          (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
          (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0)) ∧
    (∀ (d : ℕ), Module.finrank ℝ E = d + 1 + 1 → ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E)
      (e : Fin d → ℝ → E), S.IsNullFrameAlong γ l e I → ∀ t₀ ∈ I,
        ∃ J : Fin d → ℝ → E, (∀ j, S.IsJacobiAlong γ (J j) I) ∧ (∀ j, J j t₀ = 0) ∧
          (∀ j, S.covDA γ (J j) t₀ = e j t₀) ∧
          S.jacobiMatA γ e J t₀ = 0 ∧ S.jacobiMatA' γ e J t₀ = 1 ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
          (∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
            (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
          (∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t) ∧
          (∀ t ∈ I, MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0)) := by
  refine ⟨fun d hdim γ I e hF t₀ ht₀ => ?_, fun d hdim γ I l e hF t₀ ht₀ => ?_⟩
  · obtain ⟨J, hJ, hp, hJ0, hP0, hA0, hP0'⟩ :=
      S.pointSource hF.geod ht₀ (hF.perp t₀ ht₀) (hF.orthonormal t₀ ht₀)
    have hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
      fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
    have hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
      S.hasMDerivAt_jacobiMatA'_timelike hF hdim hJ (fun j t ht => (hp j t ht).1) ht
    exact ⟨J, hJ, hJ0, hP0, hA0, hP0', hA, hP, fun t _ => S.tidalA_symm γ e t,
      fun t ht => S.wronskian_zero hF.geod ht₀ hA hP hA0 hP0' ht⟩
  · obtain ⟨J, hJ, hp, hJ0, hP0, hA0, hP0'⟩ :=
      S.pointSource hF.geod ht₀ (hF.perp_k t₀ ht₀) (hF.orthonormal t₀ ht₀)
    have hA : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t :=
      fun t ht => S.hasMDerivAt_jacobiMatA hF.geod hF.parallel (fun j t ht => (hJ j t ht).1.1) ht
    have hP : ∀ t ∈ I, MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t := fun t ht =>
      S.hasMDerivAt_jacobiMatA'_null hF hdim hJ (fun j t ht => (hp j t ht).1) ht
    exact ⟨J, hJ, hJ0, hP0, hA0, hP0', hA, hP, fun t _ => S.tidalA_symm γ e t,
      fun t ht => S.wronskian_zero hF.geod ht₀ hA hP hA0 hP0' ht⟩

end LorentzSpacetimeC2

end SingularityLab.Geometry
