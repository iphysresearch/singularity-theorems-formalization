import SingularityLab.Geometry.LocalCausalChart

/-!
# SG-03 A7: futures and pasts of sets, horismos, achronality

* `IFut A = I⁺[A]`, `IPast A = I⁻[A]`, `JFut A = J⁺[A]`, `JPast A = J⁻[A]`,
  `EFut A = J⁺[A] \ I⁺[A]` (`E⁺`), `EPast A` (`E⁻`); `IsAchronal`, `IsChronological`.
* `I⁺[A]` and `I⁻[A]` are open; every point is a limit of points of its chronological future.
* `JFut_subset_closure_IFut`: `J⁺[A] ⊆ closure I⁺[A]` (via push-up);
  `EFut_subset_frontier`: `E⁺(A) ⊆ ∂ I⁺[A]` — `E⁺` lies in the boundary, not defined as it.
* `isAchronal_frontier_IFut`: the boundary of a future set `I⁺[A]` is achronal.
* time reversal exchanges futures and pasts.

No closedness of `J⁺` or of `E⁺` is asserted.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)

/-- `I⁺[A]`. -/
def IFut (A : Set X) : Set X := {y | ∃ x ∈ A, S.Chron x y}
/-- `I⁻[A]`. -/
def IPast (A : Set X) : Set X := {y | ∃ x ∈ A, S.Chron y x}
/-- `J⁺[A]`. -/
def JFut (A : Set X) : Set X := {y | ∃ x ∈ A, S.Caus x y}
/-- `J⁻[A]`. -/
def JPast (A : Set X) : Set X := {y | ∃ x ∈ A, S.Caus y x}
/-- **Future horismos** `E⁺(A) = J⁺[A] \ I⁺[A]`. -/
def EFut (A : Set X) : Set X := S.JFut A \ S.IFut A
/-- **Past horismos** `E⁻(A) = J⁻[A] \ I⁻[A]`. -/
def EPast (A : Set X) : Set X := S.JPast A \ S.IPast A

/-- `A` is achronal: no two of its points are chronologically related. -/
def IsAchronal (A : Set X) : Prop := ∀ x ∈ A, ∀ y ∈ A, ¬ S.Chron x y

/-- Chronology: no closed timelike curve. -/
def IsChronological : Prop := ∀ x : X, ¬ S.Chron x x

theorem isOpen_IFut (A : Set X) : IsOpen (S.IFut A) := by
  have : S.IFut A = ⋃ x ∈ A, {y | S.Chron x y} := by ext y; simp [IFut]
  rw [this]; exact isOpen_biUnion fun x _ => S.isOpen_chronFuture x

theorem isOpen_IPast (A : Set X) : IsOpen (S.IPast A) := by
  have : S.IPast A = ⋃ x ∈ A, {y | S.Chron y x} := by ext y; simp [IPast]
  rw [this]; exact isOpen_biUnion fun x _ => S.isOpen_chronPast x

theorem subset_JFut (A : Set X) : A ⊆ S.JFut A := fun x hx => ⟨x, hx, Caus.refl x⟩
theorem subset_JPast (A : Set X) : A ⊆ S.JPast A := fun x hx => ⟨x, hx, Caus.refl x⟩
theorem IFut_subset_JFut (A : Set X) : S.IFut A ⊆ S.JFut A := fun _ ⟨x, hx, h⟩ => ⟨x, hx, h.caus⟩
theorem IPast_subset_JPast (A : Set X) : S.IPast A ⊆ S.JPast A :=
  fun _ ⟨x, hx, h⟩ => ⟨x, hx, h.caus⟩

theorem rev_IFut (A : Set X) : S.rev.IFut A = S.IPast A := by
  ext y; simp [IFut, IPast, rev_chron]
theorem rev_IPast (A : Set X) : S.rev.IPast A = S.IFut A := by
  ext y; simp [IFut, IPast, rev_chron]
theorem rev_JFut (A : Set X) : S.rev.JFut A = S.JPast A := by
  ext y; simp [JFut, JPast, rev_caus]
theorem rev_JPast (A : Set X) : S.rev.JPast A = S.JFut A := by
  ext y; simp [JFut, JPast, rev_caus]
theorem rev_EFut (A : Set X) : S.rev.EFut A = S.EPast A := by
  simp [EFut, EPast, rev_JFut, rev_IFut]
theorem rev_EPast (A : Set X) : S.rev.EPast A = S.EFut A := by
  simp [EFut, EPast, rev_JPast, rev_IPast]
theorem rev_isAchronal {A : Set X} : S.rev.IsAchronal A ↔ S.IsAchronal A :=
  ⟨fun h x hx y hy hxy => h y hy x hx ((S.rev_chron).2 hxy),
    fun h x hx y hy hxy => h y hy x hx ((S.rev_chron).1 hxy)⟩
theorem rev_isChronological : S.rev.IsChronological ↔ S.IsChronological :=
  ⟨fun h x hx => h x ((S.rev_chron).2 hx), fun h x hx => h x ((S.rev_chron).1 hx)⟩

/-- Short future timelike chart segments start at every point. -/
theorem exists_chron_near (x : X) : ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.Chron x y := by
  intro U hU
  set e := chartAt E x
  have he : e ∈ atlas E X := chart_mem_atlas E x
  have hxt : e x ∈ e.target := e.map_source (mem_chart_source E x)
  set u := S.timeField e he (e x)
  have hT : S.ChartT e he (e x) u := ⟨timeField_neg hxt, timeField_neg hxt⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_chartT he) (e x, u) ⟨hxt, hT⟩
  -- the preimage of `U` near `e x`
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    have := (e.continuousAt_symm hxt).preimage_mem_nhds (by rwa [e.left_inv (mem_chart_source E x)])
    exact this
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU'
  set h := min (ρ / 2) (ε / 2) / (‖u‖ + 1)
  have hh : 0 < h := div_pos (lt_min (by linarith) (by linarith)) (by positivity)
  have hseg : ∀ t ∈ Icc (0 : ℝ) h, dist (e x + (t - 0) • u) (e x) < min ρ ε := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have h1 : t * ‖u‖ ≤ h * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have h2 : h * ‖u‖ < min (ρ / 2) (ε / 2) := by
      simp only [h]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [lt_min (show (0 : ℝ) < ρ / 2 by linarith) (show (0 : ℝ) < ε / 2 by linarith),
        norm_nonneg u]
    have h3 : min (ρ / 2) (ε / 2) < min ρ ε := lt_min ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans_lt (by linarith))
    linarith
  have hmem : ∀ t ∈ Icc (0 : ℝ) h, e x + (t - 0) • u ∈ e.target ∧
      S.ChartT e he (e x + (t - 0) • u) u := fun t ht => @hball (e x + (t - 0) • u, u) (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((hseg t ht).trans_le (min_le_left _ _)) (by simpa using hρ))
  have hpiece := S.isPiece_chartLine he hh (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2)
  refine ⟨e.symm (e x + (h - 0) • u), hεU ?_, _, 0, h, PW.piece _ hpiece fun _ _ => rfl, ?_, rfl⟩
  · rw [Metric.mem_ball]; exact (hseg h ⟨hh.le, le_rfl⟩).trans_le (min_le_right _ _)
  · simp [e.left_inv (mem_chart_source E x)]

theorem exists_chron_near_past (x : X) : ∀ U ∈ 𝓝 x, ∃ y ∈ U, S.Chron y x := by
  intro U hU
  obtain ⟨y, hy, h⟩ := S.rev.exists_chron_near x U hU
  exact ⟨y, hy, (S.rev_chron).1 h⟩

theorem mem_closure_IFut_self (x : X) : x ∈ closure (S.IFut {x}) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨y, hy, h⟩ := S.exists_chron_near x U hU
  exact ⟨y, hy, x, rfl, h⟩

/-- `J⁺[A] ⊆ closure I⁺[A]`. -/
theorem JFut_subset_closure_IFut (A : Set X) : S.JFut A ⊆ closure (S.IFut A) := by
  rintro y ⟨x, hx, hxy⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z, hz, hyz⟩ := S.exists_chron_near y U hU
  exact ⟨z, hz, x, hx, hxy.trans_chron hyz⟩

theorem JPast_subset_closure_IPast (A : Set X) : S.JPast A ⊆ closure (S.IPast A) := by
  have := S.rev.JFut_subset_closure_IFut A
  rwa [S.rev_JFut, S.rev_IFut] at this

/-- **`E⁺(A)` lies in the boundary of `I⁺[A]`.** -/
theorem EFut_subset_frontier (A : Set X) : S.EFut A ⊆ frontier (S.IFut A) := by
  rintro y ⟨hJ, hI⟩
  rw [frontier, (S.isOpen_IFut A).interior_eq]
  exact ⟨S.JFut_subset_closure_IFut A hJ, hI⟩

theorem EPast_subset_frontier (A : Set X) : S.EPast A ⊆ frontier (S.IPast A) := by
  have := S.rev.EFut_subset_frontier A
  rwa [S.rev_EFut, S.rev_IFut] at this

/-- The boundary of a future set `I⁺[A]` is achronal. -/
theorem isAchronal_frontier_IFut (A : Set X) : S.IsAchronal (frontier (S.IFut A)) := by
  intro x hx y hy hxy
  rw [frontier, (S.isOpen_IFut A).interior_eq] at hx hy
  obtain ⟨U, hU, V, hV, hUV⟩ := S.chron_open hxy
  obtain ⟨x', hx'U, a, ha, hax'⟩ := mem_closure_iff_nhds.1 hx.1 U hU
  exact hy.2 ⟨a, ha, hax'.trans (hUV x' hx'U y (mem_of_mem_nhds hV))⟩

theorem isAchronal_frontier_IPast (A : Set X) : S.IsAchronal (frontier (S.IPast A)) := by
  have := S.rev.isAchronal_frontier_IFut A
  rwa [S.rev_IFut, S.rev_isAchronal] at this

theorem IsAchronal.subset {A B : Set X} (h : S.IsAchronal B) (hAB : A ⊆ B) : S.IsAchronal A :=
  fun x hx y hy => h x (hAB hx) y (hAB hy)

/-- An achronal set lies in its own future horismos. -/
theorem IsAchronal.subset_EFut {A : Set X} (h : S.IsAchronal A) : A ⊆ S.EFut A :=
  fun x hx => ⟨S.subset_JFut A hx, fun ⟨y, hy, hyx⟩ => h y hy x hx hyx⟩

theorem IsAchronal.subset_EPast {A : Set X} (h : S.IsAchronal A) : A ⊆ S.EPast A :=
  fun x hx => ⟨S.subset_JPast A hx, fun ⟨y, hy, hxy⟩ => h x hx y hy hxy⟩

theorem IFut_JFut (A : Set X) : S.IFut (S.JFut A) = S.IFut A := by
  ext z; constructor
  · rintro ⟨y, ⟨x, hx, hxy⟩, hyz⟩; exact ⟨x, hx, hxy.trans_chron hyz⟩
  · rintro ⟨x, hx, hxz⟩; exact ⟨x, S.subset_JFut A hx, hxz⟩

theorem JFut_IFut_subset (A : Set X) : S.JFut (S.IFut A) ⊆ S.IFut A := by
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩; exact ⟨x, hx, hxy.trans_caus hyz⟩

theorem IFut_IFut_subset (A : Set X) : S.IFut (S.IFut A) ⊆ S.IFut A := by
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩; exact ⟨x, hx, hxy.trans hyz⟩

end LorentzSpacetime

end SingularityLab.Geometry
