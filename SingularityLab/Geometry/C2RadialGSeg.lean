import SingularityLab.Geometry.C2FiniteCausalCover
import SingularityLab.Geometry.C2StrongCausalBase

/-!
Genuine actual C² causal geodesic segments from the
actual local log/causal relation. The curve is literally the existing radialC;
the domain, cone, endpoints and exact actual proper time are proved from SG26/27.
No geodesic or length-maximality conclusion is supplied as a field hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry
open Set Filter Topology SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

/-- An internal actual geodesic-segment datum. All fields of radialGSeg below
are derived from the actual metric and its local comparison theorem. -/
structure C2GSeg (S : LorentzSpacetimeC2 E X) (u v : X) (ℓ : ℝ) where
  γ : ℝ → X
  J : Set ℝ
  geo : S.IsSpacetimeGeodesic γ J
  sub : Icc (0 : ℝ) 1 ⊆ J
  start : γ 0 = u
  stop : γ 1 = v
  len : S.properTimeC2 γ 0 1 = ℓ
  cone : ∀ s ∈ Icc (0 : ℝ) 1, S.C2ConeAt (γ s) (vel γ s)

variable {S : LorentzSpacetimeC2 E X}

theorem C2GSeg.ccPiece {u v : X} {ℓ : ℝ} (σ : C2GSeg S u v ℓ) :
    S.CCPiece σ.γ 0 1 :=
  c2_ccPiece_geodesic σ.geo zero_lt_one σ.sub σ.cone

namespace C2LocalChart
variable {p : X} (L : S.C2LocalChart p)

/-- The actual radial curve is a genuine causal affine geodesic segment with
exact local log length. Distinct endpoints prove its nonzero initial log. -/
noncomputable def radialGSeg {x y : X} (hx : x ∈ L.outerSet) (hy : y ∈ L.outerSet)
    (hrel : S.logRel0 L.e L.he L.Φ x y) (hne : x ≠ y) :
    C2GSeg S x y (L.logLength x y) := by
  rcases L.hcmp.1 with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hxρ : L.e x ∈ Metric.ball (L.e p) L.ρ := ball_r_sub hLog hx.2
  have hw : logVec L.e L.Φ x y ∈ Metric.ball (0 : E) L.ρ :=
    log_mem hLog hx.2 hy.2
  have hgeo : S.IsSpacetimeGeodesic (S.radialC L.e L.Φ x y)
      (Ioo (-L.κ) (1 + L.κ)) :=
    (hD.2.1 (L.e x) hxρ (logVec L.e L.Φ x y) hw).2.1
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-L.κ) (1 + L.κ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hlogne : logVec L.e L.Φ x y ≠ 0 := by
    intro hz
    exact hne (radial_zero_log hD hκ hZ hLog hR hx hy hz).1
  have hcc : S.CCPiece (S.radialC L.e L.Φ x y) 0 1 :=
    radial_ccPiece hD hκ hLog hR hG hx hy ⟨hlogne, hrel⟩
  have hends := radial_ends hD hLog hx hy
  exact ⟨S.radialC L.e L.Φ x y, Ioo (-L.κ) (1 + L.κ), hgeo, hsub,
    hends.1, hends.2, radial_properTime hD hκ hLog hR hG hx hy,
    fun t ht => ⟨(hcc.2 t ht).2.2.1, (hcc.2 t ht).2.2.2.1,
      (hcc.2 t ht).2.2.2.2⟩⟩

/-- The local causal links emitted by actual quasi-limit cells therefore give
actual radial geodesic segments. The inner/outer compatibility is proved from
that SAME chart's LocalComparisonAt, not assumed as a transition provider. -/
noncomputable def radialGSeg_of_causIn {x y : X}
    (hx : x ∈ chartBallSet L.e (L.e p) L.ri)
    (hy : y ∈ chartBallSet L.e (L.e p) L.ri)
    (hxy : S.CausIn L.outerSet x y) (hne : x ≠ y) :
    C2GSeg S x y (L.logLength x y) := by
  rcases L.hcmp with ⟨hdata,hRad,hQ,hPC,hPT,hPWC,hPWT,hconn,hmax⟩
  rcases hdata with
    ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hLog,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hrel : S.logRel0 L.e L.he L.Φ x y := (hconn x hx y hy).2.mpr hxy
  exact L.radialGSeg (hUR hx) (hUR hy) hrel hne

end C2LocalChart
end LorentzSpacetimeC2
end SingularityLab.Geometry
