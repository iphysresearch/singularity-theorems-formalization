import SingularityLab.Geometry.C2NullScreenTrace
import SingularityLab.Geometry.C2ConjIndex
set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace NullScreenQuotient
variable (b : E →L[ℝ] E →L[ℝ] ℝ) (k : E)
def addTangent (hk : b k k = 0) (v : Perp b k) (r : ℝ) : Perp b k :=
  ⟨(v : E) + r • k, by
    have hv : b k (v : E) = 0 := v.property
    change b k ((v : E) + r • k) = 0
    simp [map_add, map_smul, hv, hk]⟩
theorem mk_addTangent (hk : b k k = 0) (v : Perp b k) (r : ℝ) :
    (Submodule.Quotient.mk (addTangent b k hk v r) : Screen b k) = Submodule.Quotient.mk v := by
  apply (Submodule.Quotient.eq (Ray b k)).mpr
  apply (mem_ray_iff b k _).mpr
  refine ⟨r, ?_⟩
  change r • k = (v : E) + r • k - (v : E)
  abel
end NullScreenQuotient
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {D : Set ℝ}
  {V : ℝ → E} {f : ℝ → ℝ} {t : ℝ}
theorem perp_covDA_of_perp_germ (hG : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
    (hV : AlongDiffAt γ V t)
    (hp : S.gA γ (vel γ) V =ᶠ[𝓝 t] fun _ => (0:ℝ)) :
    S.gA γ (vel γ) (S.covDA γ V) t = 0 := by
  have hk := hG.parallel_vel S t ht
  have hd := S.hasDerivAt_gA (hG.curveDiffAt S ht) hk.1 hV
  have hz : HasDerivAt (S.gA γ (vel γ) V) 0 t :=
    (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hp
  have hzero : S.gA γ (S.covDA γ (vel γ)) V t = 0 := by simp [gA, hk.2]
  simpa only [hzero, zero_add] using hd.unique hz

theorem perp_covDA_of_perpOn (hG : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
    (hV : AlongDiffAt γ V t) (hp : ∀ s ∈ D, S.gA γ (vel γ) V s = 0) :
    S.gA γ (vel γ) (S.covDA γ V) t = 0 := by
  apply perp_covDA_of_perp_germ hG ht hV
  filter_upwards [hG.1.mem_nhds ht] with s hs
  exact hp s hs

theorem covDA_add_tangent (hG : S.IsSpacetimeGeodesic γ D) (ht : t ∈ D)
    (hV : AlongDiffAt γ V t) (hf : DifferentiableAt ℝ f t) :
    S.covDA γ (fun s => V s + f s • vel γ s) t =
      S.covDA γ V t + deriv f t • vel γ t := by
  have hk := hG.parallel_vel S t ht
  have hfk : AlongDiffAt γ (fun s : ℝ => f s • vel (E := E) γ s) t := by
    unfold AlongDiffAt
    rw [rep_fsmul]
    exact hf.smul hk.1
  change S.covDA γ (V + fun s : ℝ => f s • vel (E := E) γ s) t = _
  rw [S.covDA_add hV hfk, S.covDA_fsmul hf hk.1, hk.2]
  simp

/-- Actual frame coordinates of the derivative of a whole field germ. -/
theorem hasDerivAt_screen_coordinate {l : ℝ → E} {e : Fin 2 → ℝ → E}
    (hF : S.IsNullFrameAlong γ l e D) (ht : t ∈ D) (hV : AlongDiffAt γ V t) (i : Fin 2) :
    HasDerivAt (S.gA γ (e i) V) (S.gA γ (e i) (S.covDA γ V) t) t := by
  have hd := S.hasDerivAt_gA (hF.geod.curveDiffAt S ht) (hF.parallel i t ht).1 hV
  have hzero : S.gA γ (S.covDA γ (e i)) V t = 0 := by
    simp [gA, (hF.parallel i t ht).2]
  simpa only [hzero, zero_add] using hd
end LorentzSpacetimeC2
end SingularityLab.Geometry
