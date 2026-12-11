import SingularityLab.Geometry.C2GeodesicArc
import SingularityLab.Geometry.C2JBarInitial

/-!
Genuine local continuation of a known actual null geodesic
through the junction of an achronal original PW trace. A constructed actual boundary null
arc crosses the junction; checked affine overlap transport identifies it with the SAME
actual maximal geodesic. No affine-alignment, local TLPiece or continuation provider.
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
variable {S : LorentzSpacetimeC2 E X}

/-- Append an ACTUAL causal witness while retaining equality on the whole original prefix. -/
theorem c2_pw_append_caus {c : ℝ → X} {a b : ℝ} (hc : S.IsPWFutureCausalC2 c a b)
    {y : X} (hby : S.C2Caus (c b) y) (hne : c b ≠ y) :
    ∃ (q : ℝ → X) (B : ℝ), b < B ∧ S.IsPWFutureCausalC2 q a B ∧
      EqOn q c (Icc a b) ∧ q B = y := by
  classical
  rcases hby with h | ⟨d, u, v, hd, hdu, hdv, _⟩
  · exact (hne h).elim
  have huv := hd.lt (fun _ _ _ h => h.1)
  have hd' := hd.comp_affine (l := 1) (m := u - b) one_pos
  simp only [one_mul, div_one] at hd'
  rw [show u - (u - b) = b by ring,
    show v - (u - b) = b + (v - u) by ring] at hd'
  let q : ℝ → X := fun t => if t ≤ b then c t else d (t + (u - b))
  have hmatch : c b = d (b + (u - b)) := by
    rw [show b + (u - b) = u by ring]
    exact hdu.symm
  have hleft : EqOn c q (Icc a b) := fun t ht => by simp [q, ht.2]
  have hright : EqOn (fun t => d (t + (u - b))) q (Icc b (b + (v - u))) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp [q, hmatch]
    · simp [q, not_le.2 h]
  have hp1 : S.IsPWFutureCausalC2 q a b :=
    PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hc hleft
  have hp2 : S.IsPWFutureCausalC2 q b (b + (v - u)) :=
    PWC2.congr (fun {σ s t} (h : S.CCPiece σ s t) => h.1) hd' hright
  have hbB : b < b + (v - u) := by linarith
  refine ⟨q, b + (v - u), hbB, PWC2.trans hp1 hp2, hleft.symm, ?_⟩
  simpa only [q, if_neg (not_le.mpr hbB),
    show b + (v - u) + (u - b) = v by ring] using hdv

/-- The known actual null prefix continues a positive amount along the same actual maximal
geodesic; its new point is actually causally before the end of the displayed PW trace. -/
theorem c2_null_geodesic_continues_achronal_trace {G : ℝ → X} {D : Set ℝ}
    (hG : S.IsMaximalSpacetimeGeodesic G D)
    (hC : ∀ r ∈ D, S.C2ConeAt (G r) (vel G r))
    (hnull : ∀ r ∈ D, S.gA G (vel G) (vel G) r = 0)
    {a t b : ℝ} (ha : a ∈ D) (ht : t ∈ D) (hat : a < t) (htb : t < b)
    {c : ℝ → X} (hc : S.IsPWFutureCausalC2 c a b) (heq : EqOn c G (Icc a t))
    (hnot : ¬ S.C2Chron (c a) (c b)) :
    ∃ δ > 0, t + δ ∈ D ∧ S.C2Caus (G (t + δ)) (c b) := by
  have hab : a < b := hat.trans htb
  have hE : c b ∈ S.C2EFut {c a} := by
    refine ⟨⟨c a, mem_singleton _, Or.inr ⟨c, a, b, hc, rfl, rfl,
      fun _ _ => mem_univ _⟩⟩, ?_⟩
    rintro ⟨x, hx, hxb⟩
    exact hnot ((mem_singleton_iff.mp hx) ▸ hxb)
  have htraceE := hc.image_subset_efut (mem_singleton (c a)) hE
  have hfront : ∀ r ∈ Icc a b, c r ∈ frontier (S.C2IFut {c a}) := by
    intro r hr
    exact c2EFut_subset_frontier_c2IFut (S := S) {c a} (htraceE ⟨r, hr, rfl⟩)
  obtain ⟨κ₀, hκ₀, hgeo₀, hcc₀, hnull₀, hdom₀⟩ :=
    c2_geodesic_normalized_null_arc hG.1 hC hnull ha ht hat
  let θ₀ : ℝ → ℝ := fun r => (r - a) / (t - a)
  have hL : 0 < t - a := sub_pos.mpr hat
  have hθ₀c : Continuous θ₀ := (continuous_id.sub continuous_const).div_const _
  have hθ₀m : StrictMono θ₀ := by
    intro r r' hrr'
    exact (div_lt_div_iff_of_pos_right hL).2 (sub_lt_sub_right hrr' a)
  have hgraph₀ : ∀ r ∈ Icc a t, θ₀ r ∈ Icc (0 : ℝ) 1 ∧
      c r = G ((t - a) * θ₀ r + a) := by
    intro r hr
    have harg : (t - a) * ((r - a) / (t - a)) + a = r := by
      field_simp [hL.ne']
      ring
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hr.1) hL.le,
      (div_le_one hL).2 (by linarith [hr.2])⟩, ?_⟩
    change c r = G ((t - a) * ((r - a) / (t - a)) + a)
    rw [harg]
    exact heq hr
  obtain ⟨u, v, hau, hut, htv, hvb, htv', κ₁, γ₁, θ₁, hκ₁, huv, hθ₁c, hθ₁m,
    hθ₁u, hθ₁v, hgraph₁, himage₁, hgeo₁, hcc₁, hnull₁, hbound₁⟩ :=
    c2_boundary_local_null_arc hc hfront ⟨hat, htb.le⟩
  have htvlt : t < v := htv' htb
  let A : ℝ := max a u
  have hAt : A < t := max_lt hat hut
  have hsub₀ : Icc A t ⊆ Icc a t := fun r hr => ⟨(le_max_left _ _).trans hr.1, hr.2⟩
  have hsub₁ : Icc A t ⊆ Icc u v := fun r hr =>
    ⟨(le_max_right _ _).trans hr.1, hr.2.trans htv⟩
  have hintoG := c2_geodesic_into_maxGeo hG.1 ht
  have hinto₀ : ∀ r ∈ Ioo (-κ₀) (1 + κ₀),
      (t - a) * r + (a - t) ∈ S.maxDom (G t) (vel G t) 0 ∧
      G ((t - a) * r + a) = S.maxGeo (G t) (vel G t) 0 ((t - a) * r + (a - t)) := by
    intro r hr
    have h := hintoG ((t - a) * r + a) (hdom₀ r hr)
    simpa only [show (t - a) * r + a - t = (t - a) * r + (a - t) by ring] using h
  obtain ⟨L, M, hLpos, hinto₁, hscalar⟩ := c2_boundary_null_arc_extend_maxGeo
    hAt hκ₀ hκ₁ hgeo₀ hgeo₁ hcc₀ hcc₁
    (hθ₀c.continuousOn.mono hsub₀) (hθ₀m.strictMonoOn (Icc A t))
    (hθ₁c.mono hsub₁) (hθ₁m.mono hsub₁)
    (fun r hr => hgraph₀ r (hsub₀ hr))
    (fun r hr => hfront r ⟨(hsub₀ hr).1, (hsub₀ hr).2.trans htb.le⟩)
    hL hinto₀ (fun r hr => hgraph₁ r (hsub₁ hr))
  have htI : t ∈ Icc u v := ⟨hut.le, htv⟩
  have hvI : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hθ₀t : θ₀ t = 1 := div_self hL.ne'
  have hzero : L * θ₁ t + M = 0 := by
    have h := hscalar ⟨hAt.le, le_rfl⟩
    change (t - a) * θ₀ t + (a - t) = L * θ₁ t + M at h
    rw [hθ₀t] at h
    linarith
  let δ : ℝ := L * θ₁ v + M
  have hδ : 0 < δ := by
    have hθ := hθ₁m htI hvI htvlt
    have hmul := mul_lt_mul_of_pos_left hθ hLpos
    dsimp only [δ]
    linarith
  have hvOpen : θ₁ v ∈ Ioo (-κ₁) (1 + κ₁) := by
    have hv01 := (hgraph₁ v hvI).1
    constructor <;> linarith [hv01.1, hv01.2]
  have hδD : δ ∈ S.maxDom (G t) (vel G t) 0 := (hinto₁ _ hvOpen).1
  have hδpoint : S.maxGeo (G t) (vel G t) 0 δ = c v :=
    (hinto₁ _ hvOpen).2.symm.trans (hgraph₁ v hvI).2.symm
  obtain ⟨hH0, hHp, hHv, hHm, _⟩ := S.maxGeo_spec (G t) (vel G t) 0
  have hψg := hHm.1.comp_affine' one_ne_zero (-t)
  have htJ : t ∈ (fun r => 1 * r + -t) ⁻¹' S.maxDom (G t) (vel G t) 0 := by
    change 1 * t + -t ∈ S.maxDom (G t) (vel G t) 0
    simpa only [one_mul, add_neg_cancel] using hH0
  have hψp : S.maxGeo (G t) (vel G t) 0 (1 * t + -t) = G t := by
    simpa only [one_mul, add_neg_cancel] using hHp
  have hψv : vel (E := E) (fun r => S.maxGeo (G t) (vel G t) 0 (1 * r + -t)) t = vel G t := by
    rw [vel_comp_affine_local, one_mul, add_neg_cancel, one_smul, hHv]
  obtain ⟨hsub, heqψ⟩ := hG.extend hψg htJ ht hψp hψv
  have htδJ : t + δ ∈ (fun r => 1 * r + -t) ⁻¹' S.maxDom (G t) (vel G t) 0 := by
    change 1 * (t + δ) + -t ∈ S.maxDom (G t) (vel G t) 0
    rw [show 1 * (t + δ) + -t = δ by ring]
    exact hδD
  have hpoint : G (t + δ) = c v := by
    rw [← heqψ htδJ]
    change S.maxGeo (G t) (vel G t) 0 (1 * (t + δ) + -t) = c v
    rw [show 1 * (t + δ) + -t = δ by ring]
    exact hδpoint
  refine ⟨δ, hδ, hsub htδJ, ?_⟩
  rw [hpoint]
  exact hc.caus_between ⟨hau.trans huv.le, hvb⟩ ⟨hab.le, le_rfl⟩ hvb

end LorentzSpacetimeC2
end SingularityLab.Geometry
