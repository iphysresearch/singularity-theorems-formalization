import SingularityLab.Geometry.SG32Ctl

/-!
# SG-32 main-line binding check (not part of the library; elaborated in a fresh process by the run)

1. Each of the C1 targets (five general targets, the root, five controls and their conjunction) is
   closed by its production theorem, by type ascription.
2. Definitional binding: the registered constructions unfold to the frozen vocabulary they name
   (`maxGeo`/`maxDom`, the actual chart metric, `Γ`, `fderiv`; checked by `rfl` below), and the
   root is exactly the conjunction of the five targets (`Iff.rfl`).  The frozen `IsNullFocalForData`
   and `theta` are referenced by name in the C1 statements (not re-defined); they are not separately
   checked here.
3. Dependency binding: the proof terms reach the frozen general theorems they are meant to apply
   (transitive closure through SG-32 constants only).
4. Declaration table: every constant of the three SG-32 modules with kind, declaration range and
   axiom closure; the run fails unless every closure is inside `{propext, Classical.choice,
   Quot.sound}`, the spec module contains no theorem, the bridge module contains no user
   definition and the control module's user definitions are exactly the helpers `rr`, `ellE`,
   `lineE`.
5. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Check

open Set MatrixODE SG31Spec SG32Spec

/-! ### 1. Closure of the registered targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : WeingartenBridge S := weingartenBridge S
example (S : LorentzSpacetimeC2 E X) : AdaptedNullFrame S := adaptedNullFrame S
example (S : LorentzSpacetimeC2 E X) : NullNormalVariation S := nullNormalVariation S
example (S : LorentzSpacetimeC2 E X) : B0EqChi S := b0EqChi S
example (S : LorentzSpacetimeC2 E X) : TrappedNormalDichotomy S := trappedNormalDichotomy S
example (S : LorentzSpacetimeC2 E X) : SG32MainRoot S := sg32MainRoot S

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG32MainRoot S ↔ (WeingartenBridge S ∧ AdaptedNullFrame S ∧ NullNormalVariation S ∧
      B0EqChi S ∧ TrappedNormalDichotomy S) := Iff.rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) :
    normalGeo S σ ℓ u₀ = S.maxGeo (σ u₀) (ℓ u₀) 0 ∧
      normalDom S σ ℓ u₀ = S.maxDom (σ u₀) (ℓ u₀) 0 := ⟨rfl, rfl⟩

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ v w : Fin d → ℝ) :
    chiForm S σ ℓ u₀ v w = (S.met (σ u₀)).g (chartAt E (σ u₀) (σ u₀))
      (fderiv ℝ (fun u => chartAt E (σ u₀) (σ u)) u₀ v)
      (fderiv ℝ ℓ u₀ w + (S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀))
        (fderiv ℝ (fun u => chartAt E (σ u₀) (σ u)) u₀ w) (ℓ u₀)) := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) :
    nullExpansion S σ ℓ u₀ u = ∑ a, chiForm S σ ℓ u₀ (u a) (u a) := by
  simp [nullExpansion, chiMat, Matrix.trace]

end Closure

example : CtlSphereIn := ctlSphereIn
example : CtlSphereSharp := ctlSphereSharp
example : CtlSphereConsumer := ctlSphereConsumer
example : CtlSphereOut := ctlSphereOut
example : CtlNonNormal := ctlNonNormal
example : SG32Controls := sg32Controls

/-! ### 3–4. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-32 modules. -/
partial def reach (env : Environment) (inSG : Name → Bool) (start : Name) : NameSet :=
  go [start] {}
where
  go : List Name → NameSet → NameSet
    | [], acc => acc
    | n :: rest, acc =>
      if acc.contains n then go rest acc
      else
        let acc := acc.insert n
        if inSG n then
          match env.find? n with
          | some ci => go (ci.getUsedConstantsAsSet.toList ++ rest) acc
          | none => go rest acc
        else go rest acc

def sgMods : List Name :=
  [`SingularityLab.Geometry.SG32Spec, `SingularityLab.Geometry.SG32Bridge,
    `SingularityLab.Geometry.SG32Ctl]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def ctlHelpers : List Name :=
  [``SG32Spec.rr, ``SG32Spec.ellE, ``SG32Spec.lineE]

elab "#sg32_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 3 do throwError "SG32-BIND FAIL: SG-32 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``weingartenBridge, ``LorentzMetricC2.compat),
     (``weingartenBridge, ``LorentzMetricC2.Γ_symm),
     (``adaptedNullFrame, ``LorentzSpacetimeC2.maxGeo_spec),
     (``adaptedNullFrame, ``FormAlg.exists_orthonormal_of_posDef),
     (``adaptedNullFrame, ``FormAlg.exists_null_frame),
     (``adaptedNullFrame, ``LorentzSpacetimeC2.transport_nullFrame),
     (``adaptedNullFrame, ``LorentzSpacetimeC2.exists_jacobiAlong),
     (``nullNormalVariation, ``LorentzSpacetimeC2.compact_segment),
     (``nullNormalVariation, ``LorentzSpacetimeC2.maxGeo_spec),
     (``nullNormalVariation, ``LorentzSpacetimeC2.IsJacobiAlong.eqOn),
     (``b0EqChi, ``FormAlg.null_expand),
     (``b0EqChi, ``LorentzSpacetimeC2.IsJacobiAlong.perp),
     (``trappedNormalDichotomy, ``LorentzSpacetimeC2.surfaceDataFocalNull),
     (``trappedNormalDichotomy, ``LorentzSpacetimeC2.tangent_jacobi),
     (``trappedNormalDichotomy, ``b0EqChi),
     (``ctlSphereConsumer, ``trappedNormalDichotomy),
     (``ctlSphereIn, ``LorentzSpacetimeC2.maxGeo_spec),
     (``ctlSphereSharp, ``LorentzSpacetimeC2.IsJacobiAlong.eqOn),
     (``ctlSphereOut, ``LorentzSpacetimeC2.maxGeo_spec)]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG32-DEP {thm} reaches {tgt}: {ok}"
  let mut nSpec : Nat := 0
  let mut nBridge : Nat := 0
  let mut nCtl : Nat := 0
  let mut nonStd : Nat := 0
  let mut specThm : Nat := 0
  let mut bridgeUserDef : Nat := 0
  let mut ctlOtherDef : Nat := 0
  let mut ctlHelperDef : Nat := 0
  for m in sgMods do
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
      if m == `SingularityLab.Geometry.SG32Spec then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else if m == `SingularityLab.Geometry.SG32Bridge then
        nBridge := nBridge + 1
        if kind == "def" && !n.isInternalDetail then bridgeUserDef := bridgeUserDef + 1
      else
        nCtl := nCtl + 1
        if kind == "def" && !n.isInternalDetail then
          if ctlHelpers.contains n then ctlHelperDef := ctlHelperDef + 1
          else ctlOtherDef := ctlOtherDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG32-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG32-DECL-SUMMARY spec={nSpec} bridge={nBridge} ctl={nCtl} nonstandard={nonStd} spec_theorems={specThm} bridge_user_defs={bridgeUserDef} ctl_helper_defs={ctlHelperDef} ctl_other_defs={ctlOtherDef} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && bridgeUserDef == 0 && ctlOtherDef == 0 &&
      ctlHelperDef == 3 do
    throwError "SG32-BIND FAIL"
  logInfo "SG32-BIND PASS"

#sg32_bind

/-! ### 5. Axiom closures of the closing theorems -/

#print axioms weingartenBridge
#print axioms adaptedNullFrame
#print axioms nullNormalVariation
#print axioms b0EqChi
#print axioms trappedNormalDichotomy
#print axioms sg32MainRoot
#print axioms ctlSphereIn
#print axioms ctlSphereSharp
#print axioms ctlSphereConsumer
#print axioms ctlSphereOut
#print axioms ctlNonNormal
#print axioms sg32Controls

end SG32Check

end SingularityLab.Geometry
