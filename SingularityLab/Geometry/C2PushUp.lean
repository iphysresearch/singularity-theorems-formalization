import SingularityLab.Geometry.C2ChronOpen

/-!
# Mixed push-up for actual C² causal and chronological relations

A causal connection followed by a timelike connection, or the reverse, admits a timelike
connection. The relations use actual finite piecewise C¹ curves in an arbitrary C² metric.
A closed set of bad parameter times has an extremum; already-proved local comparison near
that extremum propagates the strict cone relation and contradicts badness. No smooth-source
metric, global causal bridge or time-reversal construction is assumed.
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

/-- Actual C² mixed push-up, causal then timelike. -/
theorem C2Caus.trans_chron {x y z : X} (h₁ : S.C2Caus x y) (h₂ : S.C2Chron y z) :
    S.C2Chron x z := by
  classical
  rcases h₁ with rfl | ⟨c,a,b,hc,rfl,rfl,_⟩
  · exact h₂
  have hab := hc.lt (fun _ _ _ hσ => hσ.1)
  have hcc := hc.continuousOn
  by_contra hcon
  set A := {t | t ∈ Icc a b ∧ ¬ S.C2Chron (c t) z}
  have hAc : IsClosed A := by
    have hpre := hcc.preimage_isClosed_of_isClosed isClosed_Icc
      (S.isOpen_c2ChronPast z).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' {u | S.C2Chron u z}ᶜ := by ext t; simp [A]
    rw [hAeq]
    exact hpre
  have hAne : A.Nonempty := ⟨a, ⟨le_rfl,hab.le⟩, hcon⟩
  have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set ts := sSup A
  have htsA : ts ∈ A := hAc.csSup_mem hAne hAb
  have htsb : ts < b := lt_of_le_of_ne htsA.1.2 fun h => htsA.2 (h ▸ h₂)
  have hafter : ∀ t ∈ Ioc ts b, S.C2Chron (c t) z := by
    intro t ht
    by_contra hn
    exact absurd (le_csSup hAb ⟨⟨htsA.1.1.trans ht.1.le,ht.2⟩,hn⟩) (not_le.2 ht.1)
  let e := chartAt E (c ts)
  have he : e ∈ atlas E X := chart_mem_atlas E (c ts)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c ts))
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hcont := hcc ts htsA.1
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let t₁ := min b (ts+δ/2)
  have hts1 : ts < t₁ := lt_min htsb (by linarith)
  have ht₁b : t₁ ≤ b := min_le_left _ _
  have hseg : ∀ t ∈ Icc ts t₁, c t ∈ chartBallSet e (e (c ts)) ri := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨htsA.1.1.trans ht.1,ht.2.trans ht₁b⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,min_le_right b (ts+δ/2)]
  obtain ⟨d,a',b',hd,hda,hdb,_⟩ := hafter t₁ ⟨hts1,ht₁b⟩
  have hab' := hd.lt (fun _ _ _ hσ => hσ.1)
  have hdU : d a' ∈ chartBallSet e (e (c ts)) ri := by
    rw [hda]
    exact hseg t₁ ⟨hts1.le,le_rfl⟩
  obtain ⟨δ',hδ',hδ'U⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn a' ⟨le_rfl,hab'.le⟩).preimage_mem_nhdsWithin (hUO.mem_nhds hdU))
  let a'' := min ((a'+b')/2) (a'+δ'/2)
  have ha'a'' : a' < a'' := lt_min (by linarith) (by linarith)
  have ha''b' : a'' < b' := lt_of_le_of_lt (min_le_left _ _) (by linarith : (a'+b')/2 < b')
  have hdseg : ∀ t ∈ Icc a' a'', d t ∈ chartBallSet e (e (c ts)) ri := by
    intro t ht
    apply hδ'U
    refine ⟨?_,⟨ht.1,ht.2.trans ha''b'.le⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,min_le_right ((a'+b')/2) (a'+δ'/2)]
  have hlocalC : S.CausIn (chartBallSet e (e (c ts)) ro) (c ts) (c t₁) :=
    Or.inr ⟨c,ts,t₁,hc.restrict htsA.1.1 hts1 ht₁b,rfl,rfl,
      fun t ht => hUR (hseg t ht)⟩
  have hrel := ((hconn (c ts) hpU (c t₁) (hseg t₁ ⟨hts1.le,le_rfl⟩)).2).2 hlocalC
  have hinit : S.logRel0 e he Φ (c ts) (d a') := by rw [hda]; exact hrel
  have hrelT := (hpwt (c ts) (hUR hpU) d a' a''
    (hd.restrict le_rfl ha'a'' ha''b'.le) (fun t ht => hUR (hdseg t ht)) hinit).1
    a'' ⟨ha'a'',le_rfl⟩
  have hlocalT := ((hconn (c ts) hpU (d a'') (hdseg a'' ⟨ha'a''.le,le_rfl⟩)).1).1 hrelT
  obtain ⟨q,u,v,hq,hqu,hqv,_⟩ := hlocalT
  have hfirst : S.C2Chron (c ts) (d a'') := ⟨q,u,v,hq,hqu,hqv,fun _ _ => mem_univ _⟩
  have hlast : S.C2Chron (d a'') z :=
    ⟨d,a'',b',hd.restrict ha'a''.le ha''b' le_rfl,rfl,hdb,fun _ _ => mem_univ _⟩
  exact htsA.2 (hfirst.trans hlast)

/-- Actual C² mixed push-up, timelike then causal; direct forward proof. -/
theorem C2Chron.trans_caus {x y z : X} (h₁ : S.C2Chron x y) (h₂ : S.C2Caus y z) :
    S.C2Chron x z := by
  classical
  rcases h₂ with rfl | ⟨c,a,b,hc,rfl,rfl,_⟩
  · exact h₁
  have hab := hc.lt (fun _ _ _ hσ => hσ.1)
  have hcc := hc.continuousOn
  by_contra hcon
  set A := {t | t ∈ Icc a b ∧ ¬ S.C2Chron x (c t)}
  have hAc : IsClosed A := by
    have hpre := hcc.preimage_isClosed_of_isClosed isClosed_Icc
      (S.isOpen_c2ChronFuture x).isClosed_compl
    have hAeq : A = Icc a b ∩ c ⁻¹' {u | S.C2Chron x u}ᶜ := by ext t; simp [A]
    rw [hAeq]
    exact hpre
  have hAne : A.Nonempty := ⟨b, ⟨hab.le,le_rfl⟩, hcon⟩
  have hAb : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set ts := sInf A
  have htsA : ts ∈ A := hAc.csInf_mem hAne hAb
  have hats : a < ts := lt_of_le_of_ne htsA.1.1 fun h => htsA.2 (h ▸ h₁)
  have hbefore : ∀ t ∈ Ico a ts, S.C2Chron x (c t) := by
    intro t ht
    by_contra hn
    exact absurd (csInf_le hAb ⟨⟨ht.1,ht.2.le.trans htsA.1.2⟩,hn⟩) (not_le.2 ht.2)
  let e := chartAt E (c ts)
  have he : e ∈ atlas E X := chart_mem_atlas E (c ts)
  obtain ⟨ρ,κ,ro,ri,Φ,hcmp⟩ := localComparisonAt_exists S e he (mem_chart_source E (c ts))
  rcases hcmp with ⟨hdata,hv,hq,hspc,hspt,hpwc,hpwt,hconn,hrmax⟩
  rcases hdata with ⟨hρ,hκ,hri,hriro,hroρ,hD,hZ,hL,hR,hG,hRO,hUO,hpU,hUR,hT,hlegal⟩
  have hcont := hcc ts htsA.1
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.preimage_mem_nhdsWithin (hUO.mem_nhds hpU))
  let t₁ := max a (ts-δ/2)
  have hat₁ : a ≤ t₁ := le_max_left _ _
  have ht₁s : t₁ < ts := max_lt hats (by linarith)
  have hseg : ∀ t ∈ Icc t₁ ts, c t ∈ chartBallSet e (e (c ts)) ri := by
    intro t ht
    apply hδU
    refine ⟨?_,⟨hat₁.trans ht.1,ht.2.trans htsA.1.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right a (ts-δ/2)]
  obtain ⟨d,a',b',hd,hda,hdb,_⟩ := hbefore t₁ ⟨hat₁,ht₁s⟩
  have hab' := hd.lt (fun _ _ _ hσ => hσ.1)
  have hdU : d b' ∈ chartBallSet e (e (c ts)) ri := by
    rw [hdb]
    exact hseg t₁ ⟨le_rfl,ht₁s.le⟩
  obtain ⟨δ',hδ',hδ'U⟩ := Metric.mem_nhdsWithin_iff.1
    ((hd.continuousOn b' ⟨hab'.le,le_rfl⟩).preimage_mem_nhdsWithin (hUO.mem_nhds hdU))
  let a'' := max ((a'+b')/2) (b'-δ'/2)
  have ha'a'' : a' < a'' := lt_of_lt_of_le (by linarith : a' < (a'+b')/2) (le_max_left _ _)
  have ha''b' : a'' < b' := max_lt (by linarith) (by linarith)
  have hdseg : ∀ t ∈ Icc a'' b', d t ∈ chartBallSet e (e (c ts)) ri := by
    intro t ht
    apply hδ'U
    refine ⟨?_,⟨ha'a''.le.trans ht.1,ht.2⟩⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,le_max_right ((a'+b')/2) (b'-δ'/2)]
  have hqU := hdseg a'' ⟨le_rfl,ha''b'.le⟩
  have hlocalT : S.ChronIn (chartBallSet e (e (c ts)) ro) (d a'') (c t₁) :=
    ⟨d,a'',b',hd.restrict ha'a''.le ha''b' le_rfl,rfl,hdb,
      fun t ht => hUR (hdseg t ht)⟩
  have hrelT := ((hconn (d a'') hqU (c t₁) (hseg t₁ ⟨le_rfl,ht₁s.le⟩)).1).2 hlocalT
  have hrelEnd := (hpwc (d a'') (hUR hqU) c t₁ ts
    (hc.restrict hat₁ ht₁s htsA.1.2) (fun t ht => hUR (hseg t ht)) hrelT.c0).2.2.2 hrelT
  have hlastLocal := ((hconn (d a'') hqU (c ts) hpU).1).1 hrelEnd
  obtain ⟨q,u,v,hq,hqu,hqv,_⟩ := hlastLocal
  have hlast : S.C2Chron (d a'') (c ts) := ⟨q,u,v,hq,hqu,hqv,fun _ _ => mem_univ _⟩
  have hfirst : S.C2Chron x (d a'') :=
    ⟨d,a',a'',hd.restrict le_rfl ha'a'' ha''b'.le,hda,rfl,fun _ _ => mem_univ _⟩
  exact htsA.2 (hfirst.trans hlast)

end LorentzSpacetimeC2
end SingularityLab.Geometry
