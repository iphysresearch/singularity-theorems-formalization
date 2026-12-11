import SingularityLab.Geometry.C2ChronInOpen
import SingularityLab.Geometry.C2RadialNeighborhoodIn

/-!
Actual timelike-then-causal push-up INSIDE ANY OPEN
O, using actual endpoint openness and a constructed small neighborhood whose
radial connectors stay in O. No causal convexity or open-subspacetime provider
is assumed. Both input curves and the output are in the original actual PW class.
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

theorem ChronIn.trans_causIn_open {O : Set X} (hO : IsOpen O) {x y z : X}
    (h₁ : S.ChronIn O x y) (h₂ : S.CausIn O y z) : S.ChronIn O x z := by
  classical
  rcases h₂ with rfl | ⟨c,a,b,hc,rfl,rfl,hcO⟩
  · exact h₁
  have hab := hc.lt (fun _ _ _ hσ => hσ.1)
  have hcc := hc.continuousOn
  by_contra hcon
  set A := {t | t ∈ Icc a b ∧ ¬ S.ChronIn O x (c t)}
  have hAc : IsClosed A := by
    have hpre := hcc.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_chronInFuture (S := S) hO x).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' {u | S.ChronIn O x u}ᶜ := by ext t; simp [A]
    rw [hAeq]
    exact hpre
  have hAne : A.Nonempty := ⟨b, ⟨hab.le,le_rfl⟩, hcon⟩
  have hAb : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set ts := sInf A
  have htsA : ts ∈ A := hAc.csInf_mem hAne hAb
  have hats : a < ts := lt_of_le_of_ne htsA.1.1 fun h => htsA.2 (h ▸ h₁)
  have hbefore : ∀ t ∈ Ico a ts, S.ChronIn O x (c t) := by
    intro t ht
    by_contra hn
    exact absurd (csInf_le hAb ⟨⟨ht.1,ht.2.le.trans htsA.1.2⟩,hn⟩) (not_le.2 ht.2)
  let e := chartAt E (c ts)
  have he : e ∈ atlas E X := chart_mem_atlas E (c ts)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c ts))
  let L : S.C2LocalChart (c ts) := ⟨e, he, ρ, κ, ro, ri, Φ, hcmp⟩
  obtain ⟨r, hr, hrri, hrad⟩ := L.exists_radial_neighborhood_in hO (hcO ts htsA.1)
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO₀,hpU₀,hUR₀,hT,hlegal⟩
  have hsmall : chartBallSet e (e (c ts)) r ⊆ chartBallSet e (e (c ts)) ri :=
    fun u hu => ⟨hu.1, Metric.ball_subset_ball hrri hu.2⟩
  have hUO : IsOpen (chartBallSet e (e (c ts)) r) := e.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : c ts ∈ chartBallSet e (e (c ts)) r :=
    ⟨mem_chart_source E (c ts), Metric.mem_ball_self hr⟩
  have hUR : chartBallSet e (e (c ts)) r ⊆ chartBallSet e (e (c ts)) ro :=
    hsmall.trans hUR₀
  have hconnSmall := fun x (hx : x ∈ chartBallSet e (e (c ts)) r)
      y (hy : y ∈ chartBallSet e (e (c ts)) r) => hconn x (hsmall hx) y (hsmall hy)
  have hcont := hcc ts htsA.1
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let t₁ := max a (ts-δ/2)
  have hat₁ : a ≤ t₁ := le_max_left _ _
  have ht₁s : t₁ < ts := max_lt hats (by linarith)
  have hseg : ∀ t ∈ Icc t₁ ts, c t ∈ chartBallSet e (e (c ts)) r := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨hat₁.trans ht.1,ht.2.trans htsA.1.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right a (ts-δ/2)]
  obtain ⟨d,a',b',hd,hda,hdb,hdO⟩ := hbefore t₁ ⟨hat₁,ht₁s⟩
  have hab' := hd.lt (fun _ _ _ hσ => hσ.1)
  have hdU : d b' ∈ chartBallSet e (e (c ts)) r := by
    rw [hdb]
    exact hseg t₁ ⟨le_rfl,ht₁s.le⟩
  obtain ⟨δ',hδ',hδ'U⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn b' ⟨hab'.le,le_rfl⟩).preimage_mem_nhdsWithin (hUO.mem_nhds hdU))
  let a'' := max ((a'+b')/2) (b'-δ'/2)
  have ha'a'' : a' < a'' := lt_of_lt_of_le (by linarith : a' < (a'+b')/2) (le_max_left _ _)
  have ha''b' : a'' < b' := max_lt (by linarith) (by linarith)
  have hdseg : ∀ t ∈ Icc a'' b', d t ∈ chartBallSet e (e (c ts)) r := by
    intro t ht
    apply hδ'U
    refine ⟨?_,⟨ha'a''.le.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right ((a'+b')/2) (b'-δ'/2)]
  have hqU := hdseg a'' ⟨le_rfl,ha''b'.le⟩
  have hlocalT : S.ChronIn (chartBallSet e (e (c ts)) ro) (d a'') (c t₁) :=
    ⟨d,a'',b',hd.restrict ha'a''.le ha''b' le_rfl,rfl,hdb,
      fun t ht => hUR (hdseg t ht)⟩
  have hrelT := ((hconnSmall (d a'') hqU (c t₁) (hseg t₁ ⟨le_rfl,ht₁s.le⟩)).1).2 hlocalT
  have hrelEnd := (hpwc (d a'') (hUR hqU) c t₁ ts
    (hc.restrict hat₁ ht₁s htsA.1.2) (fun t ht => hUR (hseg t ht)) hrelT.c0).2.2.2 hrelT
  have hlast : S.ChronIn O (d a'') (c ts) :=
    L.chronIn_of_logRelT_radial_in hrri hrad hqU hpU hrelEnd
  have hfirst : S.ChronIn O x (d a'') :=
    ⟨d,a',a'',hd.restrict le_rfl ha'a'' ha''b'.le,hda,rfl,
      fun t ht => hdO t ⟨ht.1, ht.2.trans ha''b'.le⟩⟩
  exact htsA.2 (hfirst.trans hlast)

end LorentzSpacetimeC2
end SingularityLab.Geometry
