import SingularityLab.Geometry.C2FutureChainDevelopment

/-!
Genuine past-chain development into the SAME actual
maximal G/D as the future chain. Actual revC2, reflected domains and explicit
velocity signs reduce it to the already-proved future affine development.
No completeness, domain=R, past-extension or alignment provider is assumed.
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
variable {S : LorentzSpacetimeC2 E X}

/-- Genuine actual reflection of an S-segment into revC2 S, with the same length. -/
noncomputable def C2GSeg.reverse_c2 {u v : X} {ℓ : ℝ}
    (σ : C2GSeg S u v ℓ) : C2GSeg (revC2 S) v u ℓ where
  γ := fun s => σ.γ (-1 * s + 1)
  J := (fun s => -1 * s + 1) ⁻¹' σ.J
  geo := revC2_isSpacetimeGeodesic.mpr
    (σ.geo.comp_affine' (l := (-1 : ℝ)) (by norm_num) 1)
  sub := fun s hs => σ.sub ⟨by linarith [hs.2], by linarith [hs.1]⟩
  start := by simpa using σ.stop
  stop := by simpa using σ.start
  len := by
    rw [revC2_properTimeC2]
    have heq : (fun s => σ.γ (-1 * s + 1)) =
        fun s => (fun t => σ.γ (t + 1)) (-s) := by
      funext s
      congr 1
      ring
    rw [heq]
    have h1 := S.properTimeC2_comp_neg (fun t => σ.γ (t + 1)) (-1) 0
    have h2 := S.properTimeC2_comp_affine σ.γ one_pos 1 0 1
    norm_num at h1 h2
    rw [h1, h2]
    exact σ.len
  cone := fun s hs => by
    rw [vel_comp_affine_local, neg_one_smul]
    exact revC2_cone_neg (σ.cone (-1 * s + 1)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)

theorem C2GSeg.reverse_c2_vel {u v : X} {ℓ : ℝ}
    (σ : C2GSeg S u v ℓ) (s : ℝ) :
    vel (E := E) σ.reverse_c2.γ s = -vel σ.γ (-1 * s + 1) := by
  change vel (E := E) (fun t => σ.γ (-1 * t + 1)) s = _
  simpa only [neg_one_smul] using vel_comp_affine_local σ.γ (-1) 1 s

/-- The actual past chain becomes a future chain of the genuinely reversed
original family in actual revC2. The physical y/length sequence is unchanged. -/
noncomputable def C2PastChain.reverse_c2 {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2PastChain S 𝒰 c a b x) :
    C2FutureChain (revC2 S) 𝒰 (fun n t => c n (-t))
      (fun n => -b n) (fun n => -a n) x := by
  refine ⟨ch.y, fun j n => -ch.t j n, ch.ℓ, fun j => (ch.seg j).reverse_c2,
    ch.y0, ?_, ?_, ?_, ?_, ch.noLim⟩
  · funext n
    rw [congrFun ch.t0 n]
  · intro j
    simpa only [neg_neg] using ch.lim j
  · intro j
    filter_upwards [ch.mono j] with n hn
    constructor
    · linarith [hn.2.2]
    · constructor <;> linarith [hn.1, hn.2.1]
  · intro j ε hε
    filter_upwards [ch.len j ε hε] with n hn
    have heq : (revC2 S).properTimeC2 (fun t => c n (-t))
        (-ch.t j n) (-ch.t (j + 1) n) =
        S.properTimeC2 (c n) (ch.t (j + 1) n) (ch.t j n) := by
      rw [revC2_properTimeC2, S.properTimeC2_comp_neg]
    rw [heq]
    exact hn

/-- Positive past alignment is converted by true velocity reflection: the
factor is inverted because the original physical segment order is reversed. -/
theorem C2PastChain.reverse_positive_alignment {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2PastChain S 𝒰 c a b x)
    (halign : ∀ j, ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg j).γ 0 =
      k • vel (ch.seg (j + 1)).γ 1) :
    ∀ j, ∃ k : ℝ, 0 < k ∧
      vel (E := E) (ch.reverse_c2.seg (j + 1)).γ 0 =
        k • vel (ch.reverse_c2.seg j).γ 1 := by
  intro j
  obtain ⟨k, hk, hkv⟩ := halign j
  refine ⟨k⁻¹, inv_pos.mpr hk, ?_⟩
  change vel (E := E) (ch.seg (j + 1)).reverse_c2.γ 0 =
    k⁻¹ • vel (ch.seg j).reverse_c2.γ 1
  rw [C2GSeg.reverse_c2_vel, C2GSeg.reverse_c2_vel]
  simp only [mul_zero, zero_add, mul_one, neg_add_cancel]
  rw [hkv, smul_neg, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- Develop a real past chain into the SAME actual maximal G/D. The initial
positive factor comes from the proved physical anchor alignment in the final
consumer. Its true reflected maximal domain is (-)⁻¹ D. -/
theorem C2PastChain.develop_of_alignment {ι : Type*} {𝒰 : Ultrafilter ι}
    {c : ι → ℝ → X} {a b : ι → ℝ} {x : X}
    (ch : C2PastChain S 𝒰 c a b x)
    (halign : ∀ j, ∃ k : ℝ, 0 < k ∧ vel (E := E) (ch.seg j).γ 0 =
      k • vel (ch.seg (j + 1)).γ 1)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D) (hG0 : G 0 = x) {k : ℝ} (hk : 0 < k)
    (hvel : vel (E := E) G 0 = k • vel (ch.seg 0).γ 1) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
      (∀ j, -s j ∈ D ∧ G (-s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, -s j < τ) ∧
      ∀ j, S.properTimeC2 G (-s j) 0 = ∑ l ∈ Finset.range j, ch.ℓ l := by
  let chR := ch.reverse_c2
  have hRmax := hG.reverse_c2
  have hR0 : (0 : ℝ) ∈ (fun u : ℝ => -u) ⁻¹' D := by simpa only [mem_preimage, neg_zero] using h0
  have hRx : (fun u => G (-u)) 0 = x := by simpa only [neg_zero] using hG0
  have hRv : vel (E := E) (fun u => G (-u)) 0 =
      (k⁻¹)⁻¹ • vel (chR.seg 0).γ 0 := by
    rw [c2_vel_comp_neg, neg_zero, hvel, inv_inv]
    change -(k • vel (ch.seg 0).γ 1) = k • vel (ch.seg 0).reverse_c2.γ 0
    rw [C2GSeg.reverse_c2_vel]
    simp only [mul_zero, zero_add, smul_neg]
  obtain ⟨s, hs0, hsm, hsj, hcof, hlen⟩ :=
    C2FutureChain.develop_of_alignment chR (ch.reverse_positive_alignment halign)
      hRmax hR0 hRx (inv_pos.mpr hk) hRv
  refine ⟨s, hs0, hsm, hsj, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨j, hj⟩ := hcof (-τ) (by simpa only [mem_preimage, neg_neg] using hτ)
    exact ⟨j, by linarith⟩
  · intro j
    have hj := hlen j
    change (revC2 S).properTimeC2 (fun u => G (-u)) 0 (s j) =
      ∑ l ∈ Finset.range j, ch.ℓ l at hj
    have heq : (revC2 S).properTimeC2 (fun u => G (-u)) 0 (s j) =
        S.properTimeC2 G (-s j) 0 := by
      rw [revC2_properTimeC2]
      simpa only [neg_zero, neg_neg] using S.properTimeC2_comp_neg G (-s j) 0
    rw [heq] at hj
    exact hj

/-- Public actual near-maximal consumer derives every adjacent alignment;
only the actual physical anchor's positive factor remains to be obtained from
the already-proved mixed first-vertex theorem in the two-sided consumer. -/
theorem C2PastChain.toGeodesic {C : ℕ → Set X}
    (hC : ∀ Q, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ C n)
    {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ}
    (hc : ∀ n, S.IsPWFutureCausalC2 (c n) (a n) (b n))
    (hca : ∀ n, c n (a n) = p n) (hcb : ∀ n, c n (b n) = q n)
    (hcC : ∀ n, ∀ t ∈ Icc (a n) (b n), c n t ∈ C n)
    (hmax : ∀ n ℓ, S.C2CLIn (C n) (p n) (q n) ℓ →
      ℓ < S.properTimeC2 (c n) (a n) (b n) + 1 / ((n : ℝ) + 1))
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {m : ℕ → ℝ} (hm : ∀ n, m n ∈ Icc (a n) (b n)) {x : X}
    (ch : C2PastChain S 𝒰 c a m x)
    {G : ℝ → X} {D : Set ℝ} (hG : S.IsMaximalSpacetimeGeodesic G D)
    (h0 : (0 : ℝ) ∈ D) (hG0 : G 0 = x) {k : ℝ} (hk : 0 < k)
    (hvel : vel (E := E) G 0 = k • vel (ch.seg 0).γ 1) :
    ∃ s : ℕ → ℝ, s 0 = 0 ∧ StrictMono s ∧
      (∀ j, -s j ∈ D ∧ G (-s j) = ch.y j) ∧
      (∀ τ ∈ D, ∃ j, -s j < τ) ∧
      ∀ j, S.properTimeC2 G (-s j) 0 = ∑ l ∈ Finset.range j, ch.ℓ l := by
  exact ch.develop_of_alignment
    (C2PastChain.positive_alignment hC hc hca hcb hcC hmax h𝒰 hm ch)
    hG h0 hG0 hk hvel

end LorentzSpacetimeC2
end SingularityLab.Geometry
