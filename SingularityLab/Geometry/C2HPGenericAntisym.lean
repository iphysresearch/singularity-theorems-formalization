import SingularityLab.Geometry.C2HPConvention

/-!
Normalized original HP genericity tensor and its actual convention dictionary.

Primary p540 (3.10), independently read from the decoded original page:
  k_[a R_b]cd[e k_f] k^c k^d != 0.
The two independent antisymmetrizations are (a,b) and (e,f); c,d are
contracted dummy slots.  This file first defines the actual raw product of
the actual negative metric and actual lowered HP curvature, then applies
the ordinary normalized double-antisymmetrization operation.  It does not
define historical genericity as an alias of the desired project predicate.
The factor 1/4 and nonzero equivalence are proved explicitly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set SG31Spec

namespace HPConvention

variable {A : Type*}

/-- Independent half-weight antisymmetrization in the first and last pairs.
The operation is metric-independent and is defined on an arbitrary raw F. -/
noncomputable def doubleAntisym (F : A → A → A → A → ℝ) (a b e f : A) : ℝ :=
  (F a b e f - F b a e f - F a b f e + F b a f e) / 4

theorem four_mul_doubleAntisym (F : A → A → A → A → ℝ) (a b e f : A) :
    (4 : ℝ) * doubleAntisym F a b e f =
      F a b e f - F b a e f - F a b f e + F b a f e := by
  unfold doubleAntisym
  ring

end HPConvention

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

/-- Actual unantisymmetrized product k_a R_bcde k_f k^c k^d.
The free slots are a,b,e,f.  Both contracted slots are the same actual T. -/
noncomputable def hpGenericRaw (x T a b e f : E) : ℝ :=
  M.hpG x T a * M.hpLoweredRiem x b T T e * M.hpG x T f

/-- The actual normalized tensor in HP 1970 (3.10), obtained by applying the
independent generic double-antisymmetrization operation to the raw product. -/
noncomputable def hpGenericAntisym (x T a b e f : E) : ℝ :=
  HPConvention.doubleAntisym (M.hpGenericRaw x T) a b e f

/-- The earlier four-term polynomial is exactly four times the raw normalized
double antisymmetrization, with the original four free slot positions. -/
theorem four_mul_hpGenericAntisym (x T a b e f : E) :
    (4 : ℝ) * M.hpGenericAntisym x T a b e f = M.hpGenTensor x T a b e f := by
  simp only [hpGenericAntisym, HPConvention.doubleAntisym,
    hpGenericRaw, hpGenTensor, hpTidal]
  ring

theorem hpGenericAntisym_eq_quarter_hpGenTensor (x T a b e f : E) :
    M.hpGenericAntisym x T a b e f = M.hpGenTensor x T a b e f / 4 := by
  have h := M.four_mul_hpGenericAntisym x T a b e f
  linarith

/-- Under the actual curvature convention dictionary, the normalized HP
tensor is negative one quarter of the project genericity polynomial. -/
theorem hpGenericAntisym_eq_neg_quarter (hx : x ∈ M.U) (T a b e f : E) :
    M.hpGenericAntisym x T a b e f = -(genTensorC2 M x T a b e f) / 4 := by
  rw [M.hpGenericAntisym_eq_quarter_hpGenTensor, M.hpGenTensor_eq_neg hx]

theorem hpGenericAntisym_ne_zero_iff_hpGenTensor (x T a b e f : E) :
    M.hpGenericAntisym x T a b e f ≠ 0 ↔ M.hpGenTensor x T a b e f ≠ 0 := by
  rw [M.hpGenericAntisym_eq_quarter_hpGenTensor]
  constructor
  · intro h hz
    apply h
    rw [hz]
    norm_num
  · intro h
    exact div_ne_zero h (by norm_num)

/-- Actual nonvanishing in the original normalized tensor is precisely the
registered project nonvanishing.  No sign or Ricci-symmetry assumption. -/
theorem hpGenericAntisym_ne_zero_iff (hx : x ∈ M.U) (T a b e f : E) :
    M.hpGenericAntisym x T a b e f ≠ 0 ↔ genTensorC2 M x T a b e f ≠ 0 := by
  rw [M.hpGenericAntisym_ne_zero_iff_hpGenTensor, M.hpGenTensor_eq_neg hx]
  exact neg_ne_zero

/-- There is a real evaluation of the original normalized tensor which is nonzero. -/
def HPIsGenericVecAntisym (x T : E) : Prop :=
  ∃ a b e f : E, M.hpGenericAntisym x T a b e f ≠ 0

theorem hpIsGenericVecAntisym_iff_polynomial (x T : E) :
    M.HPIsGenericVecAntisym x T ↔ M.HPIsGenericVec x T := by
  simp only [HPIsGenericVecAntisym, HPIsGenericVec,
    M.hpGenericAntisym_ne_zero_iff_hpGenTensor]

theorem hpIsGenericVecAntisym_iff (hx : x ∈ M.U) (T : E) :
    M.HPIsGenericVecAntisym x T ↔ IsGenericVecC2 M x T := by
  simp only [HPIsGenericVecAntisym, IsGenericVecC2, M.hpGenericAntisym_ne_zero_iff hx]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- Actual preferred-chart reading of the raw, normalized HP tensor. -/
def C2HPIsGenericAtAntisym (p : X) (v : E) : Prop :=
  (S.met p).HPIsGenericVecAntisym (chartAt E p p) v

theorem c2_hpIsGenericAtAntisym_iff (p : X) (v : E) :
    S.C2HPIsGenericAtAntisym p v ↔ IsGenericAtC2 S p v :=
  (S.met p).hpIsGenericVecAntisym_iff (S.met_mem_U p) v

/-- Original maximal causal geodesic quantifiers applied to the actual
normalized HP tensor: every actual maximal G/D has a legal generic point.
This is not a selected line, a complete-test family, or a Ricci positivity field. -/
def C2HPCausalGenericAntisym : Prop :=
  ∀ (G : ℝ → X) (D : Set ℝ), S.IsMaximalSpacetimeGeodesic G D →
    (∀ t ∈ D, S.C2ConeAt (G t) (vel (E := E) G t)) →
    ∃ t ∈ D, S.C2HPIsGenericAtAntisym (G t) (vel G t)

/-- The same actual spacetime, same maximal affine domains, same full causal
quantifiers and same legal generic-point quantifier as the frozen HP goal. -/
theorem c2_hpCausalGenericAntisym_iff :
    S.C2HPCausalGenericAntisym ↔ S.C2CausalGeneric := by
  constructor
  · intro h G D hG hC
    obtain ⟨t, ht, hg⟩ := h G D hG hC
    exact ⟨t, ht, (S.c2_hpIsGenericAtAntisym_iff (G t) (vel G t)).mp hg⟩
  · intro h G D hG hC
    obtain ⟨t, ht, hg⟩ := h G D hG hC
    exact ⟨t, ht, (S.c2_hpIsGenericAtAntisym_iff (G t) (vel G t)).mpr hg⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
