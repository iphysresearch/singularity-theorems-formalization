import SingularityLab.Geometry.C2ChainAlignment

/-!
Positive affine development of genuine future chain
segments into ONE actual maximal C² geodesic. Actual uniqueness/extend proves
every domain inclusion and endpoint equality. Actual parameter cofinality inside
the true maximal domain is deduced from vertex nonconvergence, not completeness.
The public consumer derives its alignment from the actual near-maximal family.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
namespace LorentzSpacetimeC2
variable {S : LorentzSpacetimeC2 E X}

/-- Generic actual affine-development lemma. Its alignment premise is discharged
by the public near-maximal-family consumer below, not supplied to the final core. -/
theorem C2FutureChain.develop_of_alignment {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X} (ch : C2FutureChain S 𝒰 c a b x)
    (halign : ∀ j, ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg (j + 1)).γ 0 =
      k • vel (ch.seg j).γ 1)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D) (hG0 : G 0 = x) {μ : ℝ} (hμ : 0 < μ)
    (hvel : vel (E := E) G 0 = μ⁻¹ • vel (ch.seg 0).γ 0) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
      (∀ j, s j ∈ D ∧ G (s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, τ < s j) ∧
      ∀ j, S.properTimeC2 G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
  classical
  choose k hk hkv using halign
  set lam : ℕ → ℝ := fun j => Nat.rec (motive := fun _ => ℝ) μ (fun j l => k j * l) j
  have hlam0 : lam 0 = μ := rfl
  have hlams : ∀ j, lam (j + 1) = k j * lam j := fun j => rfl
  have hlampos : ∀ j, 0 < lam j := by
    intro j; induction j with
    | zero => exact hμ
    | succ j ih => rw [hlams]; exact mul_pos (hk j) ih
  set s : ℕ → ℝ := fun j => ∑ l ∈ Finset.range j, lam l
  have hs0 : s 0 = 0 := by simp [s]
  have hss : ∀ j, s (j + 1) = s j + lam j := fun j => Finset.sum_range_succ _ _
  -- the reparametrised segments
  set ψ : ℕ → ℝ → X := fun j w => (ch.seg j).γ ((lam j)⁻¹ * w + -((lam j)⁻¹ * s j))
  set Jψ : ℕ → Set ℝ := fun j => (fun w => (lam j)⁻¹ * w + -((lam j)⁻¹ * s j)) ⁻¹' (ch.seg j).J
  have hψgeo : ∀ j, S.IsSpacetimeGeodesic (ψ j) (Jψ j) := fun j =>
    (ch.seg j).geo.comp_affine' (l := (lam j)⁻¹) (inv_ne_zero (hlampos j).ne') (-((lam j)⁻¹ * s j))
  have hpre : ∀ j u, (lam j)⁻¹ * (lam j * u + s j) + -((lam j)⁻¹ * s j) = u := fun j u => by
    field_simp [(hlampos j).ne']; ring
  have hmemJ : ∀ j u, u ∈ (ch.seg j).J → lam j * u + s j ∈ Jψ j := fun j u hu => by
    simp only [Jψ, mem_preimage, hpre]; exact hu
  have hψval : ∀ j u, ψ j (lam j * u + s j) = (ch.seg j).γ u := fun j u => by
    simp only [ψ, hpre]
  have hψvel : ∀ j u, vel (E := E) (ψ j) (lam j * u + s j) =
      (lam j)⁻¹ • vel (ch.seg j).γ u := fun j u => by
    simp only [ψ]; rw [vel_comp_affine_local, hpre]
  have hψ0 : ∀ j, ψ j (s j) = (ch.seg j).γ 0 := fun j => by
    have := hψval j 0; rwa [mul_zero, zero_add] at this
  have hψv0 : ∀ j, vel (E := E) (ψ j) (s j) = (lam j)⁻¹ • vel (ch.seg j).γ 0 := fun j => by
    have := hψvel j 0; rwa [mul_zero, zero_add] at this
  have hJ0 : ∀ j, s j ∈ Jψ j := fun j => by
    have := hmemJ j 0 ((ch.seg j).sub ⟨le_rfl, zero_le_one⟩); rwa [mul_zero, zero_add] at this
  have hs1 : ∀ j, lam j * 1 + s j = s (j + 1) := fun j => by rw [hss]; ring
  have hJ1 : ∀ j, s (j + 1) ∈ Jψ j := fun j => by
    have := hmemJ j 1 ((ch.seg j).sub ⟨zero_le_one, le_rfl⟩); rwa [hs1] at this
  -- the induction
  have hP : ∀ j, s j ∈ D ∧ G (s j) = ch.y j ∧
      vel (E := E) G (s j) = (lam j)⁻¹ • vel (ch.seg j).γ 0 := by
    intro j
    induction j with
    | zero => exact ⟨by rw [hs0]; exact h0, by rw [hs0, hG0, ch.y0], by rw [hs0, hvel, hlam0]⟩
    | succ j ih =>
      obtain ⟨hsD, hGs, hGv⟩ := ih
      obtain ⟨hJD, hEq⟩ := hG.extend (hψgeo j) (hJ0 j) hsD
        (by rw [hψ0, (ch.seg j).start, hGs]) (by rw [hψv0, hGv])
      refine ⟨hJD (hJ1 j), ?_, ?_⟩
      · rw [← hEq (hJ1 j), ← hs1, hψval, (ch.seg j).stop]
      · have hev : ψ j =ᶠ[𝓝 (s (j + 1))] G :=
          Filter.mem_of_superset ((hψgeo j).1.mem_nhds (hJ1 j)) fun w hw => hEq hw
        rw [← vel_congr_curve (E := E) hev, ← hs1, hψvel, hkv j, hlams, smul_smul]
        congr 1
        field_simp [(hlampos j).ne', (hk j).ne']
  have hext : ∀ j, Jψ j ⊆ D ∧ EqOn (ψ j) G (Jψ j) := fun j =>
    hG.extend (hψgeo j) (hJ0 j) (hP j).1 (by rw [hψ0, (ch.seg j).start, (hP j).2.1])
      (by rw [hψv0, (hP j).2.2])
  have hsmono : StrictMono s := strictMono_nat_of_lt_succ fun j => by
    rw [hss]; linarith [hlampos j]
  -- lengths of the pieces
  have hIcc : ∀ j, Icc (s j) (s (j + 1)) ⊆ Jψ j := by
    intro j w hw
    have e : (lam j)⁻¹ * w + -((lam j)⁻¹ * s j) = (lam j)⁻¹ * (w - s j) := by ring
    show (lam j)⁻¹ * w + -((lam j)⁻¹ * s j) ∈ (ch.seg j).J
    rw [e]
    refine (ch.seg j).sub ⟨mul_nonneg (inv_nonneg.2 (hlampos j).le) (by linarith [hw.1]), ?_⟩
    rw [inv_mul_le_iff₀ (hlampos j)]; rw [hss] at hw; linarith [hw.2]
  have hpiece : ∀ j, S.properTimeC2 G (s j) (s (j + 1)) = ch.ℓ j := by
    intro j
    have hle : s j ≤ s (j + 1) := (hsmono (Nat.lt_succ_self j)).le
    rw [← properTime_congr_piece hle fun w hw => (hext j).2 (hIcc j hw)]
    have := S.properTimeC2_comp_affine (ch.seg j).γ (inv_pos.2 (hlampos j)) (-((lam j)⁻¹ * s j)) 0 1
    have hl := (hlampos j).ne'
    have e1 : (0 - -((lam j)⁻¹ * s j)) / (lam j)⁻¹ = s j := by
      rw [div_eq_iff (inv_ne_zero hl)]; ring
    have e2 : (1 - -((lam j)⁻¹ * s j)) / (lam j)⁻¹ = s (j + 1) := by
      rw [div_eq_iff (inv_ne_zero hl), hss, add_mul, mul_inv_cancel₀ hl]; ring
    rw [e1, e2, (ch.seg j).len] at this
    exact this
  -- Actual causal character over the WHOLE actual maximal domain.
  have hC0 : S.C2ConeAt (G 0) (vel G 0) := by
    have h1 : G 0 = (ch.seg 0).γ 0 := by rw [hG0, (ch.seg 0).start, ch.y0]
    rw [hvel, h1]
    exact ((ch.seg 0).cone 0 ⟨le_rfl, zero_le_one⟩).smul (inv_pos.2 hμ)
  have hCD : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t) :=
    hG.1.future_causal_of_initial h0 hC0.1 hC0.2.1 hC0.2.2
  have hlen : ∀ j, S.properTimeC2 G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
    intro j
    induction j with
    | zero => rw [hs0]; simp [properTimeC2]
    | succ j ih =>
      have hpos : 0 < s (j + 1) := by rw [← hs0]; exact hsmono (Nat.succ_pos j)
      have hsub : Icc 0 (s (j + 1)) ⊆ D := hG.1.2.1.Icc_subset h0 (hP (j + 1)).1
      have hcG : S.IsPWFutureCausalC2 G 0 (s (j + 1)) :=
        PWC2.piece _ (c2_ccPiece_geodesic hG.1 hpos hsub
          (fun w hw => hCD w (hsub hw))) (fun _ _ => rfl)
      rw [properTimeC2_split hcG ⟨by rw [← hs0]; exact hsmono.monotone (Nat.zero_le j),
        (hsmono (Nat.lt_succ_self j)).le⟩, ih, hpiece, Finset.sum_range_succ]
  refine ⟨s, hs0, hsmono, fun j => ⟨(hP j).1, (hP j).2.1⟩, fun τ hτ => ?_, hlen⟩
  by_contra hno
  push Not at hno
  have hbdd : BddAbove (range s) := ⟨τ, by rintro _ ⟨j, rfl⟩; exact hno j⟩
  have htend := tendsto_atTop_ciSup hsmono.monotone hbdd
  set s' := ⨆ j, s j
  have hs'τ : s' ≤ τ := ciSup_le hno
  have hs'0 : 0 ≤ s' := by rw [← hs0]; exact le_ciSup hbdd 0
  have hs'D : s' ∈ D := hG.1.2.1.Icc_subset h0 hτ ⟨hs'0, hs'τ⟩
  have hGc := (hG.1.continuousAt S hs'D).tendsto.comp htend
  exact ch.noLim ⟨G s', hGc.congr fun j => (hP j).2.1⟩
/-- Actual near-maximal input proves the alignment needed for the same actual
maximal geodesic development; no independent alignment/provider is a hypothesis. -/
theorem C2FutureChain.toGeodesic {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (ch : C2FutureChain S 𝒰 c m b x)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D) (hG0 : G 0 = x) {μ : ℝ} (hμ : 0 < μ)
    (hvel : vel (E := E) G 0 = μ⁻¹ • vel (ch.seg 0).γ 0) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
      (∀ j, s j ∈ D ∧ G (s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, τ < s j) ∧
      ∀ j, S.properTimeC2 G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
  exact ch.develop_of_alignment
    (C2FutureChain.positive_alignment hC hc hca hcb hcC hmax h𝒰 hm ch)
    hG h0 hG0 hμ hvel


/-- Select the ONE actual maximal affine geodesic from the first physical segment's
actual velocity. All alignment is proved from the genuine near-maximal family;
no maximal-geodesic/initial-value provider remains in this existence theorem.
The whole actual domain is causal, and the chain parameters are cofinal inside it. -/
theorem C2FutureChain.exists_maximal_development {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (ch : C2FutureChain S 𝒰 c m b x) :
    ∃ (G : ℝ → X) (D : Set ℝ),
      S.IsMaximalSpacetimeGeodesic G D ∧ (0 : ℝ) ∈ D ∧ G 0 = x ∧
      vel (E := E) G 0 = vel (ch.seg 0).γ 0 ∧
      (∀ t ∈ D, S.C2ConeAt (G t) (vel G t)) ∧
      ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
        (∀ j, s j ∈ D ∧ G (s j) = ch.y j) ∧
        (∀ τ ∈ D, ∃ j, τ < s j) ∧
        ∀ j, S.properTimeC2 G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l := by
  let v : E := vel (E := E) (ch.seg 0).γ 0
  let G : ℝ → X := S.maxGeo x v 0
  let D : Set ℝ := S.maxDom x v 0
  obtain ⟨h0, hG0, hGv, hGmax, _⟩ := S.maxGeo_spec x v 0
  have hstart : (ch.seg 0).γ 0 = x := (ch.seg 0).start.trans ch.y0
  have hv : S.C2ConeAt x v := by
    have hh := (ch.seg 0).cone 0 ⟨le_rfl, zero_le_one⟩
    rw [hstart] at hh
    exact hh
  have hC0 : S.C2ConeAt (G 0) (vel G 0) := by
    change S.C2ConeAt (S.maxGeo x v 0 0) (vel (S.maxGeo x v 0) 0)
    rw [hG0, hGv]
    exact hv
  have hCD : ∀ t ∈ D, S.C2ConeAt (G t) (vel G t) :=
    hGmax.1.future_causal_of_initial h0 hC0.1 hC0.2.1 hC0.2.2
  have hvel : vel (E := E) G 0 = (1 : ℝ)⁻¹ • vel (ch.seg 0).γ 0 := by
    change vel (E := E) (S.maxGeo x v 0) 0 = _
    simpa only [inv_one, one_smul] using hGv
  obtain ⟨s, hs0, hsm, hsj, hcof, hlen⟩ :=
    C2FutureChain.toGeodesic hC hc hca hcb hcC hmax h𝒰 hm ch
      hGmax h0 hG0 one_pos hvel
  exact ⟨G, D, hGmax, h0, hG0, hGv, hCD, s, hs0, hsm, hsj, hcof, hlen⟩

end LorentzSpacetimeC2
end SingularityLab.Geometry
