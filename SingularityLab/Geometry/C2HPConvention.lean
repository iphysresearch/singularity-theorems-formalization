import SingularityLab.Geometry.C2HPDefs
import SingularityLab.Geometry.C2Curvature
import SingularityLab.Geometry.EnergyDictionary

/-!
Actual C2 HP convention dictionary.

Primary p539 pixels were independently read: 2 nabla_[a nabla_b] k_c =
k_d R^d_cab, and R_ab = R^c_acb.  Consequently HP's printed lower slots
(c,a,b) are acted-vector, derivative, derivative.  The actual dual connection
below is constructed from the same Gamma; its differentiated commutator proves
the sign. hpRiem is the raw Gamma/DGamma coefficient of that commutator,
not a field carrying a desired sign equality. hpRicci is its actual trace.

The negative metric is NOT made into a LorentzMetricC2 with the library's
fixed negative-index-one signature. Its metric/Koszul expression is built
directly and proved to have the SAME constructed connection.

No full Ricci-symmetry theorem is needed: the exact contraction first gives
negative TRANSPOSE, and diagonal convergence follows directly.
Primary p540 indices are checked in the independent genericity image appendix.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set SG31Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-! The negative metric, actual inverse and actual same Koszul construction. -/

noncomputable def hpG (x : E) : E →L[ℝ] E →L[ℝ] ℝ := -M.g x

theorem contDiffAt_hpG (hx : x ∈ M.U) : ContDiffAt ℝ 2 M.hpG x :=
  (M.contDiffAt_g hx).neg

theorem hpG_isInvertible (hx : x ∈ M.U) : (M.hpG x).IsInvertible :=
  HPConvention.neg_isInvertible (M.isInvertible hx)

theorem hpG_inverse (hx : x ∈ M.U) :
    (M.hpG x).inverse = -(M.g x).inverse :=
  HPConvention.neg_inverse (M.isInvertible hx)

theorem fderiv_hpG (hx : x ∈ M.U) :
    fderiv ℝ M.hpG x = -(fderiv ℝ M.g x) := by
  exact (M.differentiableAt_g hx).hasFDerivAt.neg.fderiv

/-- The same actual Koszul/inverse expression, applied to the negative metric. -/
noncomputable def hpGamma (x : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] ℝ) E (M.hpG x).inverse ∘L
    koszulL (fderiv ℝ M.hpG x)

/-- The minus in the inverse cancels the minus in the differentiated metric. -/
theorem hpGamma_eq_Gamma (hx : x ∈ M.U) : M.hpGamma x = M.Γ x := by
  ext a b
  simp only [hpGamma, Γ, coe_comp, Function.comp_apply, compL_apply]
  rw [M.hpG_inverse hx, M.fderiv_hpG hx]
  have hK : koszulL (-fderiv ℝ M.g x) a b = -(koszulL (fderiv ℝ M.g x) a b) := by
    ext c
    simp only [koszulL_apply, _root_.neg_apply]
    ring
  rw [hK, map_neg]
  simp only [_root_.neg_apply, neg_neg]

theorem hpG_unit_iff (v : E) : M.hpG x v v = 1 ↔ M.g x v v = -1 :=
  HPConvention.unit_iff (M.g x) v

theorem hpG_timelike_iff (v : E) : 0 < M.hpG x v v ↔ M.g x v v < 0 :=
  HPConvention.timelike_iff (M.g x) v

/-- Equality holds on an actual open neighborhood, so derivatives of the
connection computed from the negative metric agree as well. -/
theorem hpGamma_eventuallyEq_Gamma (hx : x ∈ M.U) :
    M.hpGamma =ᶠ[𝓝 x] M.Γ := by
  filter_upwards [M.isOpen_U.mem_nhds hx] with y hy
  exact M.hpGamma_eq_Gamma hy

theorem fderiv_hpGamma (hx : x ∈ M.U) :
    fderiv ℝ M.hpGamma x = fderiv ℝ M.Γ x :=
  (M.hpGamma_eventuallyEq_Gamma hx).fderiv_eq

/-! The actual induced dual connection along constant coordinate directions.
The printed antisymmetric coordinate indices have zero vector-field bracket.
Covector fields themselves are arbitrary C2 fields, not only constant fields. -/

/-- Actual dual covariant derivative: D alpha[a] minus alpha composed with Gamma(a,-). -/
noncomputable def dualCovD (a : E) (alpha : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] ℝ :=
  fderiv ℝ alpha x a - (alpha x).comp (M.Γ x a)

/-- Differentiation of the actual dual connection uses only Gamma in C1 and alpha in C2. -/
theorem fderiv_dualCovD (hx : x ∈ M.U) {alpha : E → E →L[ℝ] ℝ}
    (halpha : DifferentiableAt ℝ alpha x)
    (halpha' : DifferentiableAt ℝ (fderiv ℝ alpha) x) (a b c : E) :
    fderiv ℝ (M.dualCovD b alpha) x a c =
      fderiv ℝ (fderiv ℝ alpha) x a b c -
        fderiv ℝ alpha x a (M.Γ x b c) -
        alpha x (fderiv ℝ M.Γ x a b c) := by
  have h1 := halpha'.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  have hG := (M.differentiableAt_Γ hx).hasFDerivAt.clm_apply
    (hasFDerivAt_const b x)
  have h2 := halpha.hasFDerivAt.clm_comp hG
  have h3 := h1.sub h2
  change fderiv ℝ (fun y => fderiv ℝ alpha y b -
    (alpha y).comp (M.Γ y b)) x a c = _
  have h4 : fderiv ℝ (fun y => fderiv ℝ alpha y b -
    (alpha y).comp (M.Γ y b)) x = _ := h3.fderiv
  rw [h4]
  simp only [_root_.sub_apply, _root_.add_apply, coe_comp,
    Function.comp_apply, compL_apply, flip_apply, map_zero, zero_apply,
    add_zero, zero_add]
  abel

/-- Raw vector coefficient of the actual coordinate covector commutator.
The lower arguments are in HP's printed order c,a,b. -/
noncomputable def hpRiem (x c a b : E) : E :=
  -fderiv ℝ M.Γ x a b c + fderiv ℝ M.Γ x b a c +
    M.Γ x b (M.Γ x a c) - M.Γ x a (M.Γ x b c)

/-- The coefficient is also exactly the expression built from the actual
Koszul connection of the negative metric and its derivative. -/
theorem hpRiem_negativeMetric_coeff (hx : x ∈ M.U) (c a b : E) :
    M.hpRiem x c a b =
      -fderiv ℝ M.hpGamma x a b c + fderiv ℝ M.hpGamma x b a c +
        M.hpGamma x b (M.hpGamma x a c) -
        M.hpGamma x a (M.hpGamma x b c) := by
  rw [M.fderiv_hpGamma hx, M.hpGamma_eq_Gamma hx]
  rfl

/-- The computed dual-connection commutator has exactly HP's printed slot order.
No desired Riemann sign is an input; the Hessian terms cancel by C2 symmetry. -/
theorem dualCovD_commutator (hx : x ∈ M.U) {alpha : E → E →L[ℝ] ℝ}
    (halpha : ContDiffAt ℝ 2 alpha x) (a b c : E) :
    (M.dualCovD a (M.dualCovD b alpha) x -
        M.dualCovD b (M.dualCovD a alpha) x) c =
      alpha x (M.hpRiem x c a b) := by
  have h1 : DifferentiableAt ℝ alpha x := halpha.differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ alpha) x :=
    (halpha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym : fderiv ℝ (fderiv ℝ alpha) x a b =
      fderiv ℝ (fderiv ℝ alpha) x b a :=
    halpha.isSymmSndFDerivAt (by simp) a b
  change (fderiv ℝ (M.dualCovD b alpha) x a c -
      M.dualCovD b alpha x (M.Γ x a c)) -
    (fderiv ℝ (M.dualCovD a alpha) x b c -
      M.dualCovD a alpha x (M.Γ x b c)) = _
  rw [M.fderiv_dualCovD hx h1 h2 a b c,
    M.fderiv_dualCovD hx h1 h2 b a c, hsym]
  simp only [dualCovD, hpRiem, _root_.sub_apply, coe_comp,
    Function.comp_apply, map_add, map_sub, map_neg]
  abel

/-- The precise primary-page mixed-tensor dictionary: HP(c,a,b) = -project(a,b)c. -/
theorem hpRiem_eq_neg_riem (x c a b : E) :
    M.hpRiem x c a b = -M.riem x a b c := by
  simp only [hpRiem, riem]
  abel

/-- The sign is obtained after differentiating the actual dual connection. -/
theorem dualCovD_commutator_eq_neg_riem (hx : x ∈ M.U)
    {alpha : E → E →L[ℝ] ℝ} (halpha : ContDiffAt ℝ 2 alpha x) (a b c : E) :
    (M.dualCovD a (M.dualCovD b alpha) x -
        M.dualCovD b (M.dualCovD a alpha) x) c =
      -alpha x (M.riem x a b c) := by
  rw [M.dualCovD_commutator hx halpha a b c,
    M.hpRiem_eq_neg_riem, map_neg]

/-- Constant covectors already detect every mixed curvature coefficient. -/
theorem dualCovD_commutator_const (hx : x ∈ M.U) (k : E →L[ℝ] ℝ) (a b c : E) :
    (M.dualCovD a (M.dualCovD b (fun _ => k)) x -
        M.dualCovD b (M.dualCovD a (fun _ => k)) x) c =
      k (M.hpRiem x c a b) := by
  exact M.dualCovD_commutator hx contDiffAt_const a b c

/-! HP's actual trace R_ab = R^c_acb; the swap is explicit. -/

/-- Contracted input U is in HP's middle lower slot: H(A,U,B). -/
noncomputable def hpRiemOp (x a b : E) : E →ₗ[ℝ] E where
  toFun u := M.hpRiem x a u b
  map_add' u v := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (u + v)) =
      -((M.riemOp x b a) u) + -((M.riemOp x b a) v)
    rw [map_add, neg_add]
  map_smul' r u := by
    simp only [hpRiem_eq_neg_riem]
    change -((M.riemOp x b a) (r • u)) = r • -((M.riemOp x b a) u)
    simp

theorem hpRiemOp_eq_neg_riemOp (x a b : E) :
    M.hpRiemOp x a b = -(M.riemOp x b a) := by
  ext u
  change M.hpRiem x a u b = -M.riem x u b a
  exact M.hpRiem_eq_neg_riem x a u b

/-- Actual trace of the HP mixed curvature, not an assigned negative Ricci field. -/
noncomputable def hpRicci (x a b : E) : ℝ :=
  LinearMap.trace ℝ E (M.hpRiemOp x a b)

theorem hpRicci_eq_neg_transpose (x a b : E) :
    M.hpRicci x a b = -M.ricci x b a := by
  simp only [hpRicci, hpRiemOp_eq_neg_riemOp, map_neg, ricci]

theorem hpRicci_diag (x v : E) : M.hpRicci x v v = -M.ricci x v v :=
  M.hpRicci_eq_neg_transpose x v v

/-- HP convergence has the opposite scalar sign; no full Ricci symmetry is needed. -/
theorem hpRicci_diag_convergence_iff (x v : E) :
    M.hpRicci x v v ≤ 0 ↔ 0 ≤ M.ricci x v v := by
  rw [M.hpRicci_diag]
  exact neg_nonpos

/-! Lowering the output with g_HP: both minus signs cancel, but slots rotate. -/

noncomputable def hpLoweredRiem (x d c a b : E) : ℝ :=
  M.hpG x d (M.hpRiem x c a b)

theorem hpLoweredRiem_eq (hx : x ∈ M.U) (d c a b : E) :
    M.hpLoweredRiem x d c a b = M.g x (M.riem x a b c) d := by
  simp only [hpLoweredRiem, hpG, hpRiem_eq_neg_riem,
    _root_.neg_apply, map_neg, neg_neg]
  exact M.symm hx d (M.riem x a b c)

/-- R_HP(a,T,T,b), with the exact lowered index positions a,c,d,e. -/
noncomputable def hpTidal (x T a b : E) : ℝ :=
  M.hpLoweredRiem x a T T b

theorem hpTidal_eq_neg (hx : x ∈ M.U) (T a b : E) :
    M.hpTidal x T a b = -tidalFormC2 M x T a b := by
  unfold hpTidal
  rw [M.hpLoweredRiem_eq hx, M.riem_antisymm T b T]
  simp only [map_neg]
  change -tidalFormC2 M x T b a = -tidalFormC2 M x T a b
  rw [M.tidalFormC2_symm hx T b a]

/-- The four-term antisymmetrization polynomial using the actual HP lowered
curvature and the actual negative metric. Nonvanishing is sign-independent.
The primary p540 printed antisymmetrization slots have been independently
visually checked; the normalized double antisymmetrization is displayed separately. -/
noncomputable def hpGenTensor (x T a b c d : E) : ℝ :=
  M.hpG x T a * M.hpTidal x T b c * M.hpG x T d -
    M.hpG x T b * M.hpTidal x T a c * M.hpG x T d -
    M.hpG x T a * M.hpTidal x T b d * M.hpG x T c +
    M.hpG x T b * M.hpTidal x T a d * M.hpG x T c

theorem hpGenTensor_eq_neg (hx : x ∈ M.U) (T a b c d : E) :
    M.hpGenTensor x T a b c d = -genTensorC2 M x T a b c d := by
  simp only [hpGenTensor, M.hpTidal_eq_neg hx, hpG,
    _root_.neg_apply, genTensorC2]
  ring

def HPIsGenericVec (x T : E) : Prop := ∃ a b c d : E, M.hpGenTensor x T a b c d ≠ 0

theorem hpIsGenericVec_iff (hx : x ∈ M.U) (T : E) :
    M.HPIsGenericVec x T ↔ IsGenericVecC2 M x T := by
  simp only [HPIsGenericVec, IsGenericVecC2, M.hpGenTensor_eq_neg hx, neg_ne_zero]

end LorentzMetricC2

/-! Actual preferred-chart spacetime consumers: same metric point and same S. -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

theorem c2_hpGamma_preferred (p : X) :
    (S.met p).hpGamma (chartAt E p p) = (S.met p).Γ (chartAt E p p) :=
  (S.met p).hpGamma_eq_Gamma (S.met_mem_U p)

theorem c2_hpRicci_preferred_diag (p : X) (v : E) :
    (S.met p).hpRicci (chartAt E p p) v v =
      -(S.met p).ricci (chartAt E p p) v v :=
  (S.met p).hpRicci_diag (chartAt E p p) v

/-- The original HP scalar convergence sign is exactly the actual registered
C2 causal Ricci predicate on every nonzero future causal vector in this SAME S. -/
theorem c2_hpRicciConvergence_iff :
    (∀ (p : X) (v : E), S.C2ConeAt p v →
      (S.met p).hpRicci (chartAt E p p) v v ≤ 0) ↔ S.C2RicciConvergence := by
  constructor
  · intro h p v hv
    exact ((S.met p).hpRicci_diag_convergence_iff (chartAt E p p) v).mp (h p v hv)
  · intro h p v hv
    exact ((S.met p).hpRicci_diag_convergence_iff (chartAt E p p) v).mpr (h p v hv)

/-- Same maximal-domain genericity quantifiers, with the explicit HP polynomial
dictionary, not positive Ricci and not a selected complete test family. -/
theorem c2_hpCausalGeneric_iff :
    (∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
      (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) →
      ∃ t ∈ D, (S.met (G t)).HPIsGenericVec (chartAt E (G t) (G t)) (vel G t)) ↔
        S.C2CausalGeneric := by
  constructor
  · intro h G D hG hC
    obtain ⟨t, ht, hg⟩ := h G D hG hC
    exact ⟨t, ht, ((S.met (G t)).hpIsGenericVec_iff (S.met_mem_U (G t)) (vel G t)).mp hg⟩
  · intro h G D hG hC
    obtain ⟨t, ht, hg⟩ := h G D hG hC
    exact ⟨t, ht, ((S.met (G t)).hpIsGenericVec_iff (S.met_mem_U (G t)) (vel G t)).mpr hg⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
