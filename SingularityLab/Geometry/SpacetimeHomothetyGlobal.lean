import SingularityLab.Geometry.SpacetimeHomothety
import SingularityLab.Geometry.RadialWarpSmoothHBridge

set_option autoImplicit false
set_option maxSynthPendingDepth 2
noncomputable section
namespace SingularityLab.Geometry.LorentzSpacetime
open Set Filter Topology ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
  [Fact (Module.finrank ℝ E=4)]
variable (S : LorentzSpacetime E X) {c q : ℝ} (hc : 0<c) (hq : 0<q)

theorem homothety_isTimelikeCurve_iff (γ : ℝ → X) (a b : ℝ) :
    (S.homothety c q hc hq).IsTimelikeCurve γ a b ↔ S.IsTimelikeCurve γ a b := by
  constructor
  · intro h
    apply PW.mono (fun σ l r hσ => ?_) h
    exact hσ.mono (fun x v hv => (homothety_TCone_iff S hc hq x v).mp hv)
  · intro h
    apply PW.mono (fun σ l r hσ => ?_) h
    exact hσ.mono (fun x v hv => (homothety_TCone_iff S hc hq x v).mpr hv)

theorem homothety_chron_iff (x y : X) :
    (S.homothety c q hc hq).Chron x y ↔ S.Chron x y := by
  constructor
  · rintro ⟨γ,a,b,hγ,hx,hy⟩
    exact ⟨γ,a,b,(homothety_isTimelikeCurve_iff S hc hq γ a b).mp hγ,hx,hy⟩
  · rintro ⟨γ,a,b,hγ,hx,hy⟩
    exact ⟨γ,a,b,(homothety_isTimelikeCurve_iff S hc hq γ a b).mpr hγ,hx,hy⟩

theorem homothety_chronological (hchr : S.IsChronological) :
    (S.homothety c q hc hq).IsChronological := by
  intro x hx
  exact hchr x ((homothety_chron_iff S hc hq x x).mp hx)

theorem homothety_isGenericAt_iff (x : X) (v : E) :
    (S.homothety c q hc hq).IsGenericAt x v ↔ S.IsGenericAt x v :=
  (S.met x).homothety_isGenericVec_iff hc (S.met_mem_U x) v

/-- Every actual maximum D is retained, and every causal geodesic is quantified. -/
theorem homothety_causalGeneric (hgen : S.CausalGeneric) :
    (S.homothety c q hc hq).CausalGeneric := by
  intro G D hG hC
  obtain ⟨t,ht,hgeneric⟩ := hgen G D
    ((homothety_isMaximalSpacetimeGeodesic_iff S hc hq).mp hG)
    (fun t ht => (homothety_CCone_iff S hc hq (G t) (vel G t)).mp (hC t ht))
  exact ⟨t,ht,(homothety_isGenericAt_iff S hc hq (G t) (vel G t)).mpr hgeneric⟩

theorem homothety_primaryChronological (hchr : S.IsChronological) :
    (S.homothety c q hc hq).toC2.C2HPIsChronological :=
  LorentzSpacetimeC2.c2_hpIsChronological_iff.mpr
    (((S.homothety c q hc hq).toC2_isChronological_iff).mpr
      (homothety_chronological S hc hq hchr))

theorem homothety_allMaximalHPGeneric (hgen : S.CausalGeneric) :
    (S.homothety c q hc hq).toC2.C2HPCausalGenericAntisym :=
  ((S.homothety c q hc hq).toC2_hpCausalGenericAntisym_iff_smooth).mpr
    (homothety_causalGeneric S hc hq hgen)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Same patch and actual tangent map; only its strictly positive pairing scales. -/
noncomputable def SpacelikePatch.homothety {Z : Set X} (P : S.SpacelikePatch Z F) :
    (S.homothety c q hc hq).SpacelikePatch Z F where
  e := P.e
  he := P.he
  V := P.V
  isOpen_V := P.isOpen_V
  φ := P.φ
  smooth := P.smooth
  mem_target := P.mem_target
  spacelike := by
    intro y hy w hw
    change 0<c*(S.metric P.e P.he).g (P.φ y)
      (fderiv ℝ P.φ y w) (fderiv ℝ P.φ y w)
    exact mul_pos hc (P.spacelike y hy w hw)
  U := P.U
  isOpen_U := P.isOpen_U
  image := P.image
  ψ := P.ψ
  cont_ψ := P.cont_ψ
  left_inv := P.left_inv

theorem homothety_compactSpacelikeHypersurface {Z : Set X}
    (hZ : S.IsCompactSpacelikeHypersurface Z) :
    (S.homothety c q hc hq).IsCompactSpacelikeHypersurface Z := by
  refine ⟨hZ.1,hZ.2.1,?_⟩
  intro x hx
  obtain ⟨P,hP⟩ := hZ.2.2 x hx
  exact ⟨P.homothety S hc hq,hP⟩

/-- The actual carrier, topology, embedding, charts and image equality are
identical. No global achronality or Cauchy hypothesis is inserted. -/
noncomputable def homothety_embeddedCompactHypersurface
    (D : S.toC2.C2EmbeddedCompactSpacelikeHypersurface) :
    (S.homothety c q hc hq).toC2.C2EmbeddedCompactSpacelikeHypersurface where
  carrier := D.carrier
  nonempty := D.nonempty
  compact := D.compact
  closed := D.closed
  local_spacelike := by
    intro x hx
    obtain ⟨σ,u₀,hσ,hsp,hemb⟩ := D.local_spacelike x hx
    refine ⟨σ,u₀,hσ,?_,hemb⟩
    refine ⟨hsp.1,hsp.2.1,?_⟩
    intro w hw
    change 0<c*SG32Spec.gBase S.toC2 σ u₀
      (SG32Spec.surfTan σ u₀ w) (SG32Spec.surfTan σ u₀ w)
    exact mul_pos hc (hsp.2.2 w hw)

theorem homothety_embeddedCompactHypersurface_carrier
    (D : S.toC2.C2EmbeddedCompactSpacelikeHypersurface) :
    (homothety_embeddedCompactHypersurface S hc hq D).carrier=D.carrier := rfl

/-- Original H proved through the SAME compact-hypersurface initial carrier.
This is deliberately not a claimed transport theorem for unexamined branches. -/
theorem homothety_HFixed_of_compact {Z : Set X}
    (hchr : S.IsChronological) (hgen : S.CausalGeneric)
    (hZ : S.IsCompactSpacelikeHypersurface Z) :
    P07PlusSpec.HFixed (S.homothety c q hc hq) :=
  ⟨homothety_chronological S hc hq hchr,homothety_causalGeneric S hc hq hgen,
    Or.inr (Or.inr ⟨Z,homothety_compactSpacelikeHypersurface S hc hq hZ⟩)⟩

end SingularityLab.Geometry.LorentzSpacetime
