import SingularityLab.Geometry.ConeAreaControls

/-!
# SG-12: the fixed expected types

Each `example` states the **complete** expected type of an SG-12 target and closes it by bare
application of the production theorem: a weakened hypothesis, an added hypothesis, a changed
conclusion or a missing parameter fails to compile (exact-type check, not a name check).

Checkpoint discipline: these types were written **before** the proofs (SG-12 checkpoint commit);
none of them takes Ricci/NCC, EFE/KG, chronology, genericity, a budget, completeness, an assumed
conjugate point, an assumed negative expansion, an area/θ identity or a "no earlier caustic"
hypothesis.  The only data are `S`, `p`, `k` (`CCone`, null), legal initial frames and, for the
matrix identities, a parallel null frame along `G = geodAt p k`.

Targets:

* V — the actual family: legal frames exist, `k_F(w)` null and future near `0`, good points on
  the whole maximal domain, the angular derivative is a Jacobi field with the point-source data,
  chart compatibility, chart independence of the initial data;
* A — `J ⊥ G'`, the longitudinal decomposition, `B = AᵀA`, `a = |det A|`, the genuine
  `HasDerivAt` of `log a`, `Θ = a'/a = θ(A,P)`, vertex asymptotics and initial divergence, frame
  (null partner / O(2) / screen shift) and chart independence, positive affine rescaling;
* T — `det A(b) = 0 ↔ a(b) = 0 ↔ conjugate`, the two directions and the full iff with the old
  trigger, future/past cone iff, the area three-branch trigger iff, the classical HP root with the
  area trigger and its maximal-domain witness;
* C — the q = 2 plane-wave positive control and the Minkowski negative control through the general
  bridge, the c = 2 rescaling and a screen reflection.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]

/-! ### V: the actual point-cone family -/

example {S : LorentzSpacetime E X} {p : X} {k : E}
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (hk0 : k ≠ 0) :
    ∃ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ :=
  S.exists_coneFrame hnull hk0

example (k l₀ : E) (f₀ : Fin 2 → E) : coneDir k l₀ f₀ 0 = k := coneDir_zero k l₀ f₀

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (w : Fin 2 → ℝ) :
    (S.met p).g (chartAt E p p) (coneDir k l₀ f₀ w) (coneDir k l₀ f₀ w) = 0 :=
  hF.coneDir_null w

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hk : S.CCone p k) :
    ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), S.CCone p (coneDir k l₀ f₀ w) :=
  hF.eventually_cCone hk

example (S : LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) :
    ∀ t ∈ S.geodDom p k, S.GoodPtP (fun _ : Fin 2 → ℝ => p) (coneDir k l₀ f₀) (0, t) :=
  S.coneFamily_goodPt p k l₀ f₀

example (S : LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) :
    S.IsJacobiAlong (S.geodAt p k) (S.coneJ p k l₀ f₀ j) (S.geodDom p k) ∧
      S.coneJ p k l₀ f₀ j 0 = 0 ∧ S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j) 0 = f₀ j :=
  S.coneJ_jacobi p k l₀ f₀ j

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ} (ht : t ∈ S.geodDom p k)
    (hte : S.geodAt p k t ∈ e.source) (j : Fin 2) :
    rep e (S.geodAt p k) (S.coneJ p k l₀ f₀ j) t =
      deriv (fun s => e (S.coneSlice p k l₀ f₀ j (s, t))) 0 :=
  S.rep_coneJ_chart he ht hte j

example {e : OpenPartialHomeomorph X E} {p : X} (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ) :
    trD (chartAt E p) e p (coneDir k l₀ f₀ w) =
      coneDir (trD (chartAt E p) e p k) (trD (chartAt E p) e p l₀)
        (fun j => trD (chartAt E p) e p (f₀ j)) w :=
  trD_coneDir k l₀ f₀ w

example (S : LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X}
    (hp : p ∈ e.source) (k l₀ : E) (f₀ : Fin 2 → E) :
    (fun q : (Fin 2 → ℝ) × ℝ =>
        S.geodAt
          (LorentzSpacetime.dataPP e (fun w => (e p, trD (chartAt E p) e p (coneDir k l₀ f₀ w))) q.1)
          (LorentzSpacetime.dataVP e (fun w => (e p, trD (chartAt E p) e p (coneDir k l₀ f₀ w))) q.1)
          q.2) =
      S.coneFamily p k l₀ f₀ :=
  S.coneFamily_chart_data he hp k l₀ f₀

/-! ### A: Gram, area, expansion, vertex, gauge, rescaling -/

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) :
    ∃ (l : ℝ → E) (f : Fin 2 → ℝ → E), S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) ∧
      l 0 = l₀ ∧ ∀ j, f j 0 = f₀ j :=
  hF.exists_frameAlong

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (j : Fin 2) {t : ℝ} (ht : t ∈ S.geodDom p k) :
    S.gA (S.geodAt p k) (vel (S.geodAt p k)) (S.coneJ p k l₀ f₀ j) t = 0 :=
  hF.coneJ_perp j ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (j : Fin 2) :
    S.coneJ p k l₀ f₀ j t =
      (-S.gA (S.geodAt p k) l (S.coneJ p k l₀ f₀ j) t) • vel (S.geodAt p k) t +
        ∑ i, S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t i j • f i t :=
  hF.coneJ_decomp hL ht j

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneGram p k l₀ f₀ t = (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)ᵀ *
      S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t :=
  hF.coneGram_eq hL ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneArea p k l₀ f₀ t = |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t).det| :=
  hF.coneArea_eq_abs_det hL ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    HasDerivAt (fun s => Real.log (S.coneArea p k l₀ f₀ s))
      (theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
        (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)) t :=
  hF.hasDerivAt_log_coneArea hL ht hpos

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) {t : ℝ}
    (ht : t ∈ S.geodDom p k) (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    S.coneTheta p k l₀ f₀ t = theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
      (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) :=
  hF.coneTheta_eq_theta hL ht hpos

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {t : ℝ} (ht : t ∈ S.geodDom p k)
    (hpos : 0 < S.coneArea p k l₀ f₀ t) :
    HasDerivAt (S.coneArea p k l₀ f₀) (S.coneArea p k l₀ f₀ t * S.coneTheta p k l₀ f₀ t) t ∧
      S.coneTheta p k l₀ f₀ t = deriv (S.coneArea p k l₀ f₀) t / S.coneArea p k l₀ f₀ t :=
  hF.hasDerivAt_coneArea ht hpos

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) (h0 : ∀ j, f j 0 = f₀ j) :
    Tendsto (fun t => t⁻¹ • S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) (𝓝[>] 0)
      (𝓝 1) :=
  hF.tendsto_coneMatA_div hL h0

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) :
    Tendsto (fun t => S.coneArea p k l₀ f₀ t / t ^ 2) (𝓝[>] 0) (𝓝 1) :=
  hF.tendsto_coneArea_div_sq

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) :
    Tendsto (fun t => t * S.coneTheta p k l₀ f₀ t) (𝓝[>] 0) (𝓝 2) :=
  hF.tendsto_mul_coneTheta

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) :
    ∃ ε > 0, ∀ t, 0 < t → t < ε →
      t ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ t ∧ 0 < S.coneTheta p k l₀ f₀ t :=
  hF.exists_vertex_divergence

example {S : LorentzSpacetime E X} {p : X} {k l₀ l₀' : E} {f₀ f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) (j : Fin 2) :
    S.coneJ p k l₀' f₀' j t =
      ∑ i, (S.met p).g (chartAt E p p) (f₀ i) (f₀' j) • S.coneJ p k l₀ f₀ i t +
        (-(S.met p).g (chartAt E p p) l₀ (f₀' j) * t) • vel (S.geodAt p k) t :=
  hF.coneJ_frame_change hF' ht j

example {S : LorentzSpacetime E X} {p : X} {k l₀ l₀' : E} {f₀ f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneArea p k l₀' f₀' t = S.coneArea p k l₀ f₀ t :=
  hF.coneArea_frame_indep hF' ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ l₀' : E} {f₀ f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') {t : ℝ}
    (ht : t ∈ S.geodDom p k) :
    S.coneTheta p k l₀' f₀' t = S.coneTheta p k l₀ f₀ t :=
  hF.coneTheta_frame_indep hF' ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ l₀' : E} {f₀ f₀' : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) (hF' : S.IsConeFrame p k l₀' f₀') :
    S.AreaReconvergingWith p k l₀ f₀ ↔ S.AreaReconvergingWith p k l₀' f₀' :=
  hF.areaReconvergingWith_congr hF'

example {S : LorentzSpacetime E X} {p : X} {k : E}
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (hk0 : k ≠ 0) :
    S.AreaReconvergingDir p k ↔
      ∀ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ → S.AreaReconvergingWith p k l₀ f₀ :=
  S.areaReconvergingDir_iff_forall hnull hk0

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t : ℝ} (ht : t ∈ S.geodDom p k)
    (hte : S.geodAt p k t ∈ e.source) (i j : Fin 2) :
    S.coneGram p k l₀ f₀ t i j =
      (S.metric e he).g (e (S.geodAt p k t))
        (deriv (fun s => e (S.coneSlice p k l₀ f₀ i (s, t))) 0)
        (deriv (fun s => e (S.coneSlice p k l₀ f₀ j (s, t))) 0) :=
  S.coneGram_chart he ht hte i j

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ} (hc : 0 < c) :
    S.IsConeFrame p (c • k) (c⁻¹ • l₀) f₀ :=
  hF.smul hc

example (S : LorentzSpacetime E X) (p : X) (k : E) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    t ∈ S.geodDom p (c • k) ↔ c * t ∈ S.geodDom p k :=
  S.mem_geodDom_smul p k hc t

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : t ∈ S.geodDom p (c • k)) (j : Fin 2) :
    S.coneJ p (c • k) (c⁻¹ • l₀) f₀ j t = c⁻¹ • S.coneJ p k l₀ f₀ j (c * t) :=
  S.coneJ_smul hc ht j

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : t ∈ S.geodDom p (c • k)) :
    S.coneArea p (c • k) (c⁻¹ • l₀) f₀ t = (c ^ 2)⁻¹ * S.coneArea p k l₀ f₀ (c * t) :=
  S.coneArea_smul hc ht

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ S.geodDom p (c • k))
    (hpos : 0 < S.coneArea p k l₀ f₀ (c * t)) :
    S.coneTheta p (c • k) (c⁻¹ • l₀) f₀ t = c * S.coneTheta p k l₀ f₀ (c * t) :=
  hF.coneTheta_smul hc ht hpos

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {c : ℝ} (hc : 0 < c) :
    S.AreaReconvergingWith p (c • k) (c⁻¹ • l₀) f₀ ↔ S.AreaReconvergingWith p k l₀ f₀ :=
  hF.areaReconvergingWith_smul hc

example {S : LorentzSpacetime E X} {p : X} {k : E} {c : ℝ} (hc : 0 < c) :
    S.AreaReconvergingDir p (c • k) ↔ S.AreaReconvergingDir p k :=
  S.areaReconvergingDir_smul hc

/-! ### T: caustics, the full iff, cones, the area trigger and the classical root -/

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {l : ℝ → E} {f : Fin 2 → ℝ → E}
    (hL : S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k)) (h0 : ∀ j, f j 0 = f₀ j)
    {b : ℝ} (hb : b ∈ S.geodDom p k) (hb0 : 0 < b) :
    (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) b).det = 0 ↔
      S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b :=
  hF.coneMatA_det_eq_zero_iff hL h0 hb hb0

example {S : LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
    (hF : S.IsConeFrame p k l₀ f₀) {b : ℝ} (hb : b ∈ S.geodDom p k) (hb0 : 0 < b) :
    S.coneArea p k l₀ f₀ b = 0 ↔ S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b :=
  hF.coneArea_eq_zero_iff hb hb0

example {S : LorentzSpacetime E X} {p : X} {k : E} (h : S.AreaReconvergingDir p k) :
    S.IsReconvergingDir p k :=
  S.isReconvergingDir_of_areaReconvergingDir h

example {S : LorentzSpacetime E X} {p : X} {k : E} (hk : S.CCone p k)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) (h : S.IsReconvergingDir p k) :
    S.AreaReconvergingDir p k :=
  S.areaReconvergingDir_of_isReconvergingDir hk hnull h

/-- **SG-12 main target.** -/
example {S : LorentzSpacetime E X} {p : X} {k : E} (hk : S.CCone p k)
    (hnull : (S.met p).g (chartAt E p p) k k = 0) :
    S.AreaReconvergingDir p k ↔ S.IsReconvergingDir p k :=
  S.areaReconvergingDir_iff hk hnull

example (S : LorentzSpacetime E X) (p : X) :
    S.IsFutureAreaReconvergingCone p ↔ S.IsFutureReconvergingCone p :=
  S.isFutureAreaReconvergingCone_iff p

example (S : LorentzSpacetime E X) (p : X) :
    S.IsPastAreaReconvergingCone p ↔ S.IsPastReconvergingCone p :=
  S.isPastAreaReconvergingCone_iff p

example (S : LorentzSpacetime E X) :
    S.HPTrappingConditionArea ↔ S.HPTrappingCondition :=
  S.hpTrappingConditionArea_iff

example (S : LorentzSpacetime E X) :
    S.HPTrappingConditionAreaDual ↔ S.HPTrappingConditionDual :=
  S.hpTrappingConditionAreaDual_iff

example {S : LorentzSpacetime E X} (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionArea) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_classical_area hchr hric hgen htrap

example {S : LorentzSpacetime E X} (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionAreaDual) : ¬ S.IsCausallyComplete :=
  S.hawking_penrose_classical_area_dual hchr hric hgen htrap

example {S : LorentzSpacetime E X} (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionArea) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  S.hawking_penrose_classical_area_witness hchr hric hgen htrap

example {S : LorentzSpacetime E X} (hchr : S.IsChronological) (hric : S.RicciConvergence)
    (hgen : S.CausalGeneric) (htrap : S.HPTrappingConditionAreaDual) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.CCone (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  S.hawking_penrose_classical_area_dual_witness hchr hric hgen htrap

/-! ### C: controls through the general bridge -/

section controls

open Minkowski PlaneWave

example : pw.IsConeFrame (gamN 0) (vel gamN 0) (ev 1) scr := pw_isConeFrame

example (j : Fin 2) : pw.coneJ (gamN 0) (vel gamN 0) (ev 1) scr j = sinJ j := pw_coneJ j

example (t : ℝ) : pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr t = Real.sin t ^ 2 :=
  pw_coneArea t

example {t : ℝ} (ht : Real.sin t ≠ 0) :
    pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr t = 2 * Real.cos t / Real.sin t :=
  pw_coneTheta ht

example : 0 < pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr (Real.pi / 4) :=
  pw_coneTheta_pi_div_four

example : pw.coneTheta (gamN 0) (vel gamN 0) (ev 1) scr (3 * Real.pi / 4) < 0 :=
  pw_coneTheta_three_pi_div_four

example {s : ℝ} (hs : 0 < s) (hs' : s ≤ 3 * Real.pi / 4) :
    0 < pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr s :=
  pw_coneArea_pos hs hs'

example : pw.coneArea (gamN 0) (vel gamN 0) (ev 1) scr Real.pi = 0 ∧
    pw.IsConjugateAlong (pw.geodAt (gamN 0) (vel gamN 0)) (pw.geodDom (gamN 0) (vel gamN 0))
      0 Real.pi :=
  pw_caustic_pi

example : pw.AreaReconvergingDir (gamN 0) (vel gamN 0) := pw_areaReconvergingDir

example : pw.IsReconvergingDir (gamN 0) (vel gamN 0) := pw_isReconvergingDir_via_area

example : pw.IsMaximalSpacetimeGeodesic (pw.geodAt (gamN 0) (vel gamN 0)) univ ∧
    pw.geodDom (gamN 0) (vel gamN 0) = univ ∧ ¬ pw.CausalGeneric :=
  pw_cone_scope

example : minkowskiSpacetime.IsConeFrame 0 kN (lN 0) (fun i => frameN i 0) := mink_isConeFrame

example (j : Fin 2) (t : ℝ) :
    minkowskiSpacetime.coneJ 0 kN (lN 0) (fun i => frameN i 0) j t = t • frameN j 0 :=
  mink_coneJ j t

example (t : ℝ) : minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) t = t ^ 2 :=
  mink_coneArea t

example {t : ℝ} (ht : 0 < t) :
    minkowskiSpacetime.coneTheta 0 kN (lN 0) (fun i => frameN i 0) t = 2 / t :=
  mink_coneTheta ht

example : ¬ minkowskiSpacetime.AreaReconvergingDir 0 kN := mink_not_areaReconvergingDir

example : ¬ minkowskiSpacetime.IsReconvergingDir 0 kN := mink_not_isReconvergingDir

example : minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) 0 = 0 ∧
    ∀ b, 0 < b → ¬ minkowskiSpacetime.IsConjugateAlong (minkowskiSpacetime.geodAt 0 kN)
      (minkowskiSpacetime.geodDom 0 kN) 0 b :=
  mink_vertex_not_conjugate

example (t : ℝ) :
    minkowskiSpacetime.coneArea 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        ((2 : ℝ) ^ 2)⁻¹ * minkowskiSpacetime.coneArea 0 kN (lN 0) (fun i => frameN i 0) (2 * t) ∧
      minkowskiSpacetime.coneArea 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        t ^ 2 :=
  mink_coneArea_two t

example {t : ℝ} (ht : 0 < t) :
    minkowskiSpacetime.coneTheta 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        2 * minkowskiSpacetime.coneTheta 0 kN (lN 0) (fun i => frameN i 0) (2 * t) ∧
      minkowskiSpacetime.coneTheta 0 ((2 : ℝ) • kN) ((2 : ℝ)⁻¹ • lN 0) (fun i => frameN i 0) t =
        2 / t :=
  mink_coneTheta_two ht

example : minkowskiSpacetime.IsConeFrame 0 kN (lN 0) ![frameN 1 0, frameN 0 0] ∧
    ∀ t, minkowskiSpacetime.coneArea 0 kN (lN 0) ![frameN 1 0, frameN 0 0] t = t ^ 2 :=
  mink_coneArea_reflect

end controls

end SingularityLab.Geometry
