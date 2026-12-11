import SingularityLab.Geometry.SG32P0Ctl

/-!
# SG-32 P0 binding check (not part of the library; elaborated in a fresh process by the P0 run)

1. Each of the twelve C1-P0 targets is closed by its production theorem, by type ascription.
2. Bundle exactness: each premise/conclusion bundle of `SG32P0Spec` is *equivalent* to the
   corresponding frozen SG-31 root (same strength, binder for binder), so the bundles neither
   weaken nor strengthen the roots.
3. Dependency binding: the proof terms of the P0 controls reach the frozen general theorems they
   are meant to apply (transitive closure through P0 constants only).
4. Declaration table: every constant of the two P0 modules with kind, declaration range and axiom
   closure; the run fails unless every closure is inside `{propext, Classical.choice, Quot.sound}`,
   the spec module contains no theorem and the control module contains no user definition.
5. `#print axioms` for the twelve closing theorems and the four `*_fires` lemmas.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32P0Check

open Set MatrixODE SG31Spec SG32P0Spec

/-! ### 1. Closure of the twelve registered targets -/

example : P0NullFrame := p0NullFrame
example : P0PointSource := p0PointSource
example : P0ReconvergingAt := p0ReconvergingAt
example : P0ConsumerPremises := p0ConsumerPremises
example : P0ConsumerOutcome := p0ConsumerOutcome
example : P0PiWitness := p0PiWitness
example : P0GenericNull := p0GenericNull
example : P0TimelikeFrame := p0TimelikeFrame
example : P0GenericTimelike := p0GenericTimelike
example : P0JointPremises := p0JointPremises
example : P0RootsFire := p0RootsFire
example : P0NegControls := p0NegControls

/-! ### 2. Bundle exactness against the frozen SG-31 roots -/

section Exact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) :
    C2ActualTimelikeFocusing S ↔ ∀ (d : ℕ) (γ : ℝ → X), M1Premises S d γ → M1Conclusion S γ :=
  ⟨fun h d γ p => h d p.1 γ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
    fun h d hd γ h1 h2 h3 h4 => h d γ ⟨hd, h1, h2, h3, h4⟩⟩

example (S : LorentzSpacetimeC2 E X) :
    C2ActualNullFocusing S ↔ ∀ (d : ℕ) (γ : ℝ → X), M2Premises S d γ → M2Conclusion S γ :=
  ⟨fun h d γ p => h d p.1 γ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2,
    fun h d hd γ h1 h2 h3 h4 h5 => h d γ ⟨hd, h1, h2, h3, h4, h5⟩⟩

example (S : LorentzSpacetimeC2 E X) :
    CompleteFocusNoMax S ↔ ∀ (d : ℕ) (γ : ℝ → X), M4Premises S d γ → M4Conclusion S γ :=
  ⟨fun h d γ p => h d p.1 γ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2,
    fun h d hd γ h1 h2 h3 h4 h5 => h d γ ⟨hd, h1, h2, h3, h4, h5⟩⟩

example (S : LorentzSpacetimeC2 E X) :
    C2ActualFocusingConsumer S ↔ ∀ (d : ℕ) (G : ℝ → X) (D : Set ℝ) (t₁ θ₁ : ℝ),
      ConsumerPremises S d G D t₁ θ₁ →
        ConsumerFirstAlt S G D t₁ (t₁ + d / (-θ₁)) ∨ ∀ t ∈ D, t < t₁ + d / (-θ₁) :=
  ⟨fun h d G D t₁ θ₁ p => h d p.1 p.2.1 G D t₁ θ₁ p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2,
    fun h d hdim hd G D t₁ θ₁ h1 h2 h3 h4 h5 => h d G D t₁ θ₁ ⟨hdim, hd, h1, h2, h3, h4, h5⟩⟩

end Exact

/-! ### 3–4. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of the P0 modules. -/
partial def reach (env : Environment) (inP0 : Name → Bool) (start : Name) : NameSet :=
  go [start] {}
where
  go : List Name → NameSet → NameSet
    | [], acc => acc
    | n :: rest, acc =>
      if acc.contains n then go rest acc
      else
        let acc := acc.insert n
        if inP0 n then
          match env.find? n with
          | some ci => go (ci.getUsedConstantsAsSet.toList ++ rest) acc
          | none => go rest acc
        else go rest acc

def p0Mods : List Name :=
  [`SingularityLab.Geometry.SG32P0Spec, `SingularityLab.Geometry.SG32P0Ctl]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#sg32p0_bind" : command => do
  let env ← getEnv
  let idxs := p0Mods.filterMap env.getModuleIdx?
  unless idxs.length == 2 do throwError "SG32P0-BIND FAIL: P0 modules not imported"
  let inP0 : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``p0ConsumerOutcome, ``LorentzSpacetimeC2.c2ActualFocusingConsumer),
     (``p0RootsFire, ``LorentzSpacetimeC2.c2ActualTimelikeFocusing),
     (``p0RootsFire, ``LorentzSpacetimeC2.c2ActualNullFocusing),
     (``p0RootsFire, ``LorentzSpacetimeC2.completeFocusNoMax),
     (``p0GenericNull, ``LorentzSpacetimeC2.genericTidalIff),
     (``p0GenericTimelike, ``LorentzSpacetimeC2.genericTidalIff),
     (``p0JointPremises, ``LorentzSpacetimeC2.genericTidalIff),
     (``p0PiWitness, ``LorentzSpacetimeC2.maximalCausalNoInteriorConjugate),
     (``p0PiWitness, ``PlaneWave.pw_conjN),
     (``p0NegControls, ``SG31Spec.ctlNonGenericK)]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inP0 thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG32P0-DEP {thm} reaches {tgt}: {ok}"
  -- declaration table
  let mut nSpec : Nat := 0
  let mut nCtl : Nat := 0
  let mut nonStd : Nat := 0
  let mut specThm : Nat := 0
  let mut ctlUserDef : Nat := 0
  for m in p0Mods do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let names := env.header.moduleData[i.toNat]!.constNames
    for n in names do
      let some ci := env.find? n | throwError "missing constant {n}"
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
        | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOT" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let axs ← liftCoreM (collectAxioms n)
      let extra := axs.filter (fun a => !stdAxioms.contains a)
      unless extra.isEmpty do nonStd := nonStd + 1
      if kind == "AXIOM" || kind == "OPAQUE" then nonStd := nonStd + 1
      let rng ← liftCoreM (findDeclarationRanges? n)
      let lines := match rng with
        | some r => s!"L{r.range.pos.line}-{r.range.endPos.line}"
        | none => "L?"
      if m == `SingularityLab.Geometry.SG32P0Spec then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else
        nCtl := nCtl + 1
        if kind == "def" && !n.isInternalDetail then ctlUserDef := ctlUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG32P0-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG32P0-DECL-SUMMARY spec={nSpec} ctl={nCtl} nonstandard={nonStd} spec_theorems={specThm} ctl_user_defs={ctlUserDef} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && ctlUserDef == 0 do
    throwError "SG32P0-BIND FAIL"
  logInfo "SG32P0-BIND PASS"

#sg32p0_bind

/-! ### 5. Axiom closures of the closing theorems -/

#print axioms p0NullFrame
#print axioms p0PointSource
#print axioms p0ReconvergingAt
#print axioms p0ConsumerPremises
#print axioms p0ConsumerOutcome
#print axioms p0PiWitness
#print axioms p0GenericNull
#print axioms p0TimelikeFrame
#print axioms p0GenericTimelike
#print axioms p0JointPremises
#print axioms p0RootsFire
#print axioms p0NegControls
#print axioms m1_fires
#print axioms m2_fires
#print axioms m4_fires
#print axioms consumer_fires

end SG32P0Check

end SingularityLab.Geometry
