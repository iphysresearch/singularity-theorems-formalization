import SingularityLab.Geometry.C2DevelopmentEscaping
import SingularityLab.Geometry.C2CausalDisconnectionWitness
import SingularityLab.Geometry.C2StronglyCausalOfHP
import SingularityLab.Geometry.C2Completeness

/-!
Actual HP causal disconnection, constructed from a
nonempty closed achronal source with compact actual EFut. Original chronology
and actual SC are explicit. Endpoint sequences and the hit on EVERY ORIGINAL
finite PW causal connector are proved, rather than stored as unproved inputs.
This is not the final no-compact-disconnection/HP causal core.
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
variable {S : LorentzSpacetimeC2 E X} {Z : Set X}

/-- A genuinely constructed actual causal disconnection by compact EFut Z. -/
theorem c2_causallyDisconnected_of_trapped (hchr : S.C2IsChronological)
    (hsc : S.C2StronglyCausal) (hZn : Z.Nonempty) (hZc : IsClosed Z)
    (hZa : S.C2IsAchronal Z) (hA : IsCompact (S.C2EFut Z)) :
    S.C2CausalDisconnectionBy (S.C2EFut Z) := by
  classical
  let A := S.C2EFut Z
  obtain ⟨a, y, d, hprop, hyesc⟩ := exists_c2_escaping_seq hchr hsc hZn hZc hZa hA
  have haA : ∀ n, a n ∈ A := fun n => (hprop n).1
  have hay : ∀ n, S.C2Chron (a n) (y n) := fun n => (hprop n).2.1
  have hyd : ∀ n, S.C2Chron (y n) (d n) := fun n => (hprop n).2.2.1
  have hdD : ∀ n, d n ∈ S.C2DPlusT A := fun n => (hprop n).2.2.2
  have hyI : ∀ n, y n ∈ S.C2IFut Z := by
    intro n
    obtain ⟨z, hz, hza⟩ := (haA n).1
    exact ⟨z, hz, hza.trans_chron (hay n)⟩
  have hyDP : ∀ n, y n ∈ S.C2DPlus A :=
    fun n => mem_c2DPlus_of_chron hsc hZc (hyI n) (hdD n) (hyd n)
  have hpre : ∀ x : X, ∃ x' : X, S.C2Chron x' x := by
    intro x
    obtain ⟨x', _, h⟩ := S.exists_c2Chron_near_past x univ univ_mem
    exact ⟨x', h⟩
  choose pre hpre using hpre
  obtain ⟨G, hGA, hGcov⟩ := hA.elim_nhds_subcover
    (fun x => {u | S.C2Chron (pre x) u})
    (fun x _ => (S.isOpen_c2ChronFuture _).mem_nhds (hpre x))
  have hray : ∀ x : X, ∃ lam : ℝ → X,
      S.C2IsPastInextTimelike lam ∧ lam 0 = pre x :=
    fun x => S.exists_c2PastInextTimelike (pre x)
  choose lam hlam hlam0 using hray
  have hsel : ∀ n, ∃ g ∈ G, S.C2Chron (pre g) (a n) := by
    intro n
    have hc := hGcov (haA n)
    simp only [mem_iUnion] at hc
    obtain ⟨g, hg, h⟩ := hc
    exact ⟨g, hg, h⟩
  choose g hgG hga using hsel
  refine ⟨fun n => lam (g n) (-(n : ℝ)), y, ?_, hyesc,
    fun n => ?_, fun n c a' b' hc hca hcb => ?_⟩
  · rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨Q, hQ, hQs⟩ := mem_cocompact.1 hs
    have hall : ∀ᶠ n : ℕ in atTop, ∀ x ∈ G, lam x (-(n : ℝ)) ∉ Q := by
      rw [eventually_all_finset]
      intro x _
      exact (hlam x).1.causal.tendsto_cocompact (hlam x).2 hsc
        (hQ.compl_mem_cocompact)
    filter_upwards [hall] with n hn
    exact hQs (hn (g n) (hgG n))
  · have h1 : S.C2Caus (lam (g n) (-(n : ℝ))) (pre (g n)) := by
      rw [← hlam0 (g n)]
      exact (hlam (g n)).1.causal.caus (by simp) le_rfl
    exact h1.trans_chron ((hga n).trans (hay n))
  · have hab : a' < b' := hc.2.lt (fun _ _ _ h => h.1)
    let lam' : ℝ → X := fun t => lam (g n) (t + -(n : ℝ))
    have hlam' : S.C2IsPastInextCausal lam' :=
      ⟨(hlam (g n)).1.causal.shift (by simp), (hlam (g n)).2.shift _⟩
    obtain ⟨t, ht, htA⟩ := hyDP n (c2AppendRay c a' b' lam')
      ⟨C2PastCausalRay.append hc.2 hlam'.1 (by rw [hca]; simp [lam']),
        hlam'.2.append c a' b'⟩
      (by rw [c2AppendRay_zero hab, hcb])
    rcases le_or_gt t (a' - b') with h | h
    · rw [c2AppendRay_of_le h] at htA
      exfalso
      have h1 : S.C2Caus (lam' (t - (a' - b'))) (lam' 0) :=
        hlam'.1.caus (by linarith) le_rfl
      have h2 : S.C2Caus (lam' 0) (pre (g n)) := by
        simp only [lam', zero_add]
        rw [← hlam0 (g n)]
        exact (hlam (g n)).1.causal.caus (by simp) le_rfl
      exact c2IsAchronal_c2EFut (S := S) Z htA (haA n)
        ((h1.trans h2).trans_chron (hga n))
    · rw [c2AppendRay_of_lt h] at htA
      exact ⟨t + b', ⟨by linarith, by linarith⟩, htA⟩

/-- Consumer into the original frozen actual future-trapped-set predicate. -/
theorem C2IsFutureTrapped.causalDisconnection (hZ : S.C2IsFutureTrapped Z)
    (hchr : S.C2IsChronological) (hsc : S.C2StronglyCausal) :
    S.C2CausalDisconnectionBy (S.C2EFut Z) :=
  c2_causallyDisconnected_of_trapped hchr hsc hZ.1 hZ.2.2.1 hZ.2.1 hZ.2.2.2

/-- Original HP causal hypotheses suffice for the actual future-trapped-set disconnection
engine. The independent no-compact-disconnection theorem remains a separate obligation. -/
theorem C2IsFutureTrapped.causalDisconnection_of_HP (hZ : S.C2IsFutureTrapped Z)
    (hchr : S.C2IsChronological) (hconj : S.C2AllCausalGeodesicsConjugate) :
    S.C2CausalDisconnectionBy (S.C2EFut Z) :=
  hZ.causalDisconnection hchr (c2_stronglyCausal_of_HP hchr hconj)

/-- The compact obstruction is the actual EFut of the SAME original embedded carrier.
Strong causality and the faithful trapped inner set are both proved from the original HP
geometric assumptions inside the explicit completeness reductio. -/
theorem C2EmbeddedFutureTrappedSurface.causalDisconnection_of_HP_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) (hcomplete : S.C2IsCausallyComplete) :
    S.C2CausalDisconnectionBy (S.C2EFut D.carrier) := by
  have hsc := c2_stronglyCausal_of_complete_ricci hdim hchr hRic hgen hcomplete
  have hZ := D.isFutureTrapped_inner_of_HP_complete hdim hchr hRic hgen hcomplete
  have hdisc := hZ.causalDisconnection hchr hsc
  simpa only [c2EFut_inner D.compact (D.isLocallyAchronal_of_stronglyCausal hsc)] using hdisc

/-- Stage theorem: an ACTUAL finite unattained maximal affine endpoint, or the constructed
global causal disconnection by the SAME compact carrier's actual EFut. The endpoint may be
upper or lower; this is not a claim of future-only incompleteness or a complete HP theorem. -/
theorem C2EmbeddedFutureTrappedSurface.finite_affine_end_or_causal_disconnection
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hchr : S.C2IsChronological) (hRic : S.C2RicciConvergence)
    (hgen : S.C2CausalGeneric) :
    (∃ (G : ℝ → X) (I : Set ℝ), S.IsMaximalSpacetimeGeodesic G I ∧
      (∀ t ∈ I, S.C2ConeAt (G t) (vel G t)) ∧ ∃ T : ℝ,
        (IsLUB I T ∧ ∀ t ∈ I, t < T) ∨ (IsGLB I T ∧ ∀ t ∈ I, T < t)) ∨
      (IsCompact (S.C2EFut D.carrier) ∧
        S.C2CausalDisconnectionBy (S.C2EFut D.carrier)) := by
  classical
  by_cases hcomplete : S.C2IsCausallyComplete
  · exact Or.inr ⟨D.isCompact_c2EFut_of_complete hdim hRic hcomplete,
      D.causalDisconnection_of_HP_complete hdim hchr hRic hgen hcomplete⟩
  · exact Or.inl (c2_exists_incomplete_end hcomplete)

end LorentzSpacetimeC2
end SingularityLab.Geometry
