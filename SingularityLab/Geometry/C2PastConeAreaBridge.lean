import SingularityLab.Geometry.C2PointConeTrigger
import SingularityLab.Geometry.C2PointConeCompact

/-!
ALL original nonzero future-null v are retained;
the ACTUAL past generator is maxGeo p (-v) 0 with its ACTUAL maximal domain.
The geometric premise is real angular Gram area/log-area and regularity before
the first caustic, not a supplied negative Jacobi theta. The equivalence and
actual finite endpoint follow from preceding constructed geometric theorems.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology SG40Spec
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable (S : LorentzSpacetimeC2 E X)

/-- Actual geometric past-cone reconvergence on EVERY original future-null v.
The angular family is followed along its actual initial -v past geodesic with
positive affine parameter. No orientation-reversed maxGeo choice is used here. -/
def C2PastConeAreaReconvergence (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    S.C2PointConeAreaReconvergingDir p (-v)

/-- The same all-ray geometric trigger explicitly allows an already-conjugate
ray, whose actual first-caustic proof produces the regular negative-area section. -/
def C2PastConeAreaOrConjugate (p : X) : Prop :=
  ∀ v : E, S.C2ConeAt p v → (S.met p).g (chartAt E p p) v v = 0 →
    S.C2PointConeTrigger p (-v)

variable {S}

/-- A physical initial null frame uses only the metric, so the SAME vectors
form a legal frame with the reversed time orientation. -/
theorem C2PointConeFrame.reverse_c2 {p : X} {k l : E} {f : Fin 2 → E}
    (hF : S.C2PointConeFrame p k l f) :
    (revC2 S).C2PointConeFrame p k l f :=
  ⟨hF.null_k, hF.null_l, hF.cross, hF.perp_k, hF.perp_l, hF.orthonormal⟩

/-- The actual quadratic angular neighborhood of a past ray consists of past
nonzero null initial vectors. This is derived from the original future v. -/
theorem C2PointConeFrame.past_direction_eventually {p : X} {v l : E} {f : Fin 2 → E}
    (hF : S.C2PointConeFrame p (-v) l f) (hv : S.C2ConeAt p v) :
    ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ),
      (revC2 S).C2ConeAt p (c2PointConeDirection (-v) l f w) :=
  hF.reverse_c2.direction_cone_eventually (revC2_cone_neg hv)

/-- ALL original v and the SAME actual -v geodesics/domains on both sides. -/
theorem c2PastConeAreaReconvergence_iff (hdim : Module.finrank ℝ E = 4) (p : X) :
    S.C2PastConeAreaReconvergence p ↔ S.C2PastConeReconvergence p := by
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hn : ∀ {v : E}, (S.met p).g (chartAt E p p) v v = 0 →
      (S.met p).g (chartAt E p p) (-v) (-v) = 0 := by
    intro v hv
    simpa only [map_neg, _root_.neg_apply, neg_neg] using hv
  constructor
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_reconvergingAt
      (S := S) (p := p) (neg_ne_zero.mpr hv.1) (hn hnull)).mp (h v hv hnull)
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_reconvergingAt
      (S := S) (p := p) (neg_ne_zero.mpr hv.1) (hn hnull)).mpr (h v hv hnull)

/-- Already-conjugate rays are explicitly included without losing any original
all-ray quantifier or assuming an invertible Jacobi matrix at the caustic itself. -/
theorem c2PastConeAreaOrConjugate_iff (hdim : Module.finrank ℝ E = 4) (p : X) :
    S.C2PastConeAreaOrConjugate p ↔ S.C2PastConeAreaReconvergence p := by
  letI : Fact (Module.finrank ℝ E = 4) := ⟨hdim⟩
  have hn : ∀ {v : E}, (S.met p).g (chartAt E p p) v v = 0 →
      (S.met p).g (chartAt E p p) (-v) (-v) = 0 := by
    intro v hv
    simpa only [map_neg, _root_.neg_apply, neg_neg] using hv
  constructor
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_trigger
      (S := S) (p := p) (neg_ne_zero.mpr hv.1) (hn hnull)).mpr (h v hv hnull)
  · intro h v hv hnull
    exact (c2PointConeAreaReconvergingDir_iff_trigger
      (S := S) (p := p) (neg_ne_zero.mpr hv.1) (hn hnull)).mp (h v hv hnull)

theorem C2PastConeAreaReconvergence.toReconverging {p : X}
    (h : S.C2PastConeAreaReconvergence p) (hdim : Module.finrank ℝ E = 4) :
    S.C2PastConeReconvergence p := (c2PastConeAreaReconvergence_iff hdim p).mp h

/-- Original chronology/Ricci/genericity hypotheses plus actual cone AREA;
causal completeness remains only the reductio hypothesis. -/
theorem C2PastConeAreaReconvergence.hp_not_causallyComplete {p : X}
    (h : S.C2PastConeAreaReconvergence p) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ¬ S.C2IsCausallyComplete :=
  (h.toReconverging hdim).hp_not_causallyComplete hdim hchr hRic hgen

/-- Actual finite upper OR lower maximal endpoint from the ALL-ray real cone
area predicate. The conclusion is unchanged from the frozen geometric HP target. -/
theorem C2PastConeAreaReconvergence.hp_finite_affine_endpoint {p : X}
    (h : S.C2PastConeAreaReconvergence p) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence) (hgen : S.C2CausalGeneric) :
    ∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t) :=
  (h.toReconverging hdim).hp_finite_affine_endpoint hdim hchr hRic hgen

end LorentzSpacetimeC2
end SingularityLab.Geometry
