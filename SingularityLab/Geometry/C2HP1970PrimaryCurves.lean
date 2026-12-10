import SingularityLab.Geometry.C2HPCurveEndpointDictionary
import SingularityLab.Geometry.C2HP1970GeometricInitial
import SingularityLab.Geometry.C2HPGenericAntisym
import SingularityLab.Geometry.C2HPUnitRicci
import SingularityLab.Geometry.C2HPTimeDualBranches

/-!
Original p533 PRIMARY smooth/continuous-neighborhood
curve class in the p538 causal core and p544 geometric finite-end consumer.
All endpoint/trapped-set dictionaries are PROVED by genuine curve constructors;
no equivalence or smooth gluing provider is assumed. The unit HP-Ricci module proves the original-unit-to-full-causal bridge.

Frozen HP Statement/Spec definitions are unchanged. This module does not claim
a converse into a fixed-parametrization CompactOpen trace closure. The primary
paper's own whole-image-neighborhood characterization is used explicitly.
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

/-- Original continuous-curve disconnection: EVERY actual primary HP causal
curve with these endpoints intersects K as its OWN physical trajectory. -/
def C2HPCausalDisconnectionBy (K : Set X) : Prop :=
  ∃ p q : ℕ → X,
    Tendsto p atTop (cocompact X) ∧ Tendsto q atTop (cocompact X) ∧
      (∀ n, S.C2HPChronEndpoint (p n) (q n)) ∧
      ∀ n (c : ℝ → X) (a b : ℝ), a ≤ b → S.C2HPCausalCurveOn c (Icc a b) →
        c a = p n → c b = q n → ∃ t ∈ Icc a b, c t ∈ K

def C2HPNoCompactCausalDisconnection : Prop :=
  ∀ K : Set X, IsCompact K → ¬ S.C2HPCausalDisconnectionBy K

variable {S}

/-- The SAME original PW curve belongs to the primary class, so its SAME
image must hit K. No new endpoint connector replaces it in this argument. -/
theorem C2HPCausalDisconnectionBy.toC2 {K : Set X}
    (h : S.C2HPCausalDisconnectionBy K) : S.C2CausalDisconnectionBy K := by
  obtain ⟨p, q, hp, hq, hchron, hhit⟩ := h
  refine ⟨p, q, hp, hq, fun n => (c2_hpChronEndpoint_iff (p n) (q n)).mp (hchron n), ?_⟩
  intro n c a b hc hca hcb
  exact hhit n c a b hc.1 hc.2.hpCausalCurveOn hca hcb

/-- Actual no-disconnection result in the original continuous primary curve
class. Chronology is stated using genuine C-infinity timelike curves. -/
theorem c2_hp_noCompactCausalDisconnection
    (hchr : S.C2HPIsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2HPNoCompactCausalDisconnection := by
  intro K hK hdisc
  exact c2_noCompactCausalDisconnection_of_HP (c2_hpIsChronological_iff.mp hchr)
    hconj K hK hdisc.toC2

/-- Original p538 causal core, with primary continuous-curve E+/E- and trapped
sets, and genuine everywhere-strict smooth chronology. Original hypotheses only. -/
theorem c2_hp1970_causalCore_primaryCurves (hconn : ConnectedSpace X)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hconj : S.C2AllCausalGeodesicsConjugate)
    (htrap : (∃ Z : Set X, S.C2HPIsFutureTrapped Z) ∨
      (∃ Z : Set X, S.C2HPIsPastTrapped Z)) : False := by
  apply c2_hp1970_causalCore (S := S) hconn hdim (c2_hpIsChronological_iff.mp hchr) hconj
  rcases htrap with ⟨Z, hZ⟩ | ⟨Z, hZ⟩
  · exact Or.inl ⟨Z, (c2_hpIsFutureTrapped_iff Z).mp hZ⟩
  · exact Or.inr ⟨Z, (c2_hpIsPastTrapped_iff Z).mp hZ⟩

/-- Original p544 geometric 3-way branch, with original unit-timelike HP Ricci
sign, the actual normalized double-antisymmetrized HP generic tensor, and the
primary smooth curve chronology. No extra NCC/PW/complete/GH/Cauchy premise.
The conclusion is the SAME genuine actual maximal affine finite upper OR lower
endpoint, not a future-only end or a curvature-divergence assertion. -/
theorem c2_hp1970_geometric_primaryCurves (hconn : ConnectedSpace X)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hRic : S.C2HPUnitTimelikeRicci) (hgen : S.C2HPCausalGenericAntisym)
    (hinit : S.C2HP1970AreaInitial) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_geometric_ricci hconn hdim (c2_hpIsChronological_iff.mp hchr)
    ((S.c2_hpUnitTimelikeRicci_iff).mp hRic) ((S.c2_hpCausalGenericAntisym_iff).mp hgen) hinit


/-- Physical time reversal of the original past trapped set, obtained through
proved endpoint dictionaries and the actual reversed curve construction. -/
theorem C2HPIsPastTrapped.reverse_c2 {Z : Set X} (hZ : S.C2HPIsPastTrapped Z) :
    (revC2 S).C2HPIsFutureTrapped Z :=
  (c2_hpIsFutureTrapped_iff (S := revC2 S) Z).mpr
    (((c2_hpIsPastTrapped_iff Z).mp hZ).reverse_c2)

/-- Reverse orientation, same actual carrier and original curve relations. -/
theorem C2HPIsFutureTrapped.of_reverse_c2 {Z : Set X}
    (hZ : (revC2 S).C2HPIsFutureTrapped Z) : S.C2HPIsPastTrapped Z :=
  (c2_hpIsPastTrapped_iff Z).mpr
    (((c2_hpIsFutureTrapped_iff (S := revC2 S) Z).mp hZ).of_reverse_c2)

/-- Public geometric branch with the original smooth-curve and curvature hypotheses. -/
theorem c2_hp1970_closedTrappedSurface_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface S)
    (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2HPIsChronological) (hRic : S.C2HPUnitTimelikeRicci)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_geometric_primaryCurves hconn hdim hchr hRic hgen (Or.inl ⟨D⟩)

/-- Public geometric branch with the original smooth-curve and curvature hypotheses. -/
theorem c2_hp1970_pastCone_primaryCurves
    {p : X} (hrec : S.C2PastConeAreaReconvergenceAllFrames p)
    (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2HPIsChronological) (hRic : S.C2HPUnitTimelikeRicci)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_geometric_primaryCurves hconn hdim hchr hRic hgen (Or.inr (Or.inl ⟨p, hrec⟩))

/-- Public geometric branch with the original smooth-curve and curvature hypotheses. -/
theorem c2_hp1970_compactSpacelikeHypersurface_primaryCurves
    (D : C2EmbeddedCompactSpacelikeHypersurface S)
    (hconn : ConnectedSpace X) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2HPIsChronological) (hRic : S.C2HPUnitTimelikeRicci)
    (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_hp1970_geometric_primaryCurves hconn hdim hchr hRic hgen (Or.inr (Or.inr ⟨D⟩))

/-- Time-dual consequence, separately from the original p544 three alternatives. -/
theorem c2_hp1970_pastTrappedSurface_primaryCurves
    (D : C2EmbeddedFutureTrappedSurface (revC2 S))
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hRic : S.C2HPUnitTimelikeRicci) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  c2_pastTrappedSurface_hp_finite_affine_endpoint D hdim (c2_hpIsChronological_iff.mp hchr)
    ((S.c2_hpUnitTimelikeRicci_iff).mp hRic) ((S.c2_hpCausalGenericAntisym_iff).mp hgen)

/-- Time-dual consequence, separately from the original p544 three alternatives. -/
theorem c2_hp1970_futureCone_primaryCurves
    {p : X} (hrec : S.C2FutureConeAreaReconvergenceAllFrames p)
    (hdim : Module.finrank ℝ E = 4) (hchr : S.C2HPIsChronological)
    (hRic : S.C2HPUnitTimelikeRicci) (hgen : S.C2HPCausalGenericAntisym) :
    ∃ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) ∧ ∃ T : ℝ,
        (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ (IsGLB D T ∧ ∀ t ∈ D, T < t) :=
  hrec.hp_finite_affine_endpoint hdim (c2_hpIsChronological_iff.mp hchr)
    ((S.c2_hpUnitTimelikeRicci_iff).mp hRic) ((S.c2_hpCausalGenericAntisym_iff).mp hgen)

end LorentzSpacetimeC2
end SingularityLab.Geometry
