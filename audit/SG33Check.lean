import SingularityLab.Geometry.SG33CtlConsumer

/-!
# SG-33 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each C1 target (three general targets, the root, six controls and their conjunction) is closed
   by its production theorem, by type ascription.
2. Definitional binding (`rfl` / `Iff.rfl`): the root is exactly `G6 ∧ G7 ∧ G8`; `normalVel`,
   `normalVar`, `normalVarDom` unfold to the frozen `trD`/`maxGeo`/`maxDom` with the chart
   `chartAt E (σ u₀)` and the point `σ (u₀ + s • w)`; `IsG3Witness` is literally the body of the
   frozen SG-32 `NullNormalVariation` (`Iff.rfl`).
3. Same-object checks: the central slice of `normalVar` is `normalGeo` with maximal domain
   `normalDom` (closing theorems); **every witness produced by the frozen SG-32 theorem
   `nullNormalVariation` coincides with `normalVar` for small `|s|` and has the same variation field**
   (proved below from the frozen theorem and G6).
4. Dependency binding: the proof terms reach the frozen general theorems they are meant to apply
   (transitive closure through SG-33 constants only); the direct controls do **not** reach any
   SG-33 general theorem, and the module `SG33Ctl` does not import `SG33Bridge`.
5. Declaration table: every constant of the four SG-33 modules with kind, declaration range and
   axiom closure; the run fails unless every closure is inside `{propext, Classical.choice,
   Quot.sound}`, the spec module contains no theorem, and the other three modules contain no user
   definition.
6. `#print axioms` for the closing theorems.
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG33Check

open Set Filter Topology MatrixODE SG31Spec SG32Spec SG33Spec

/-! ### 1. Closure of the registered targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : NormalVarIdentity S := normalVarIdentity S
example (S : LorentzSpacetimeC2 E X) : NormalVarRegular S := normalVarRegular S
example (S : LorentzSpacetimeC2 E X) : FocalVariationPackage S := focalVariationPackage S
example (S : LorentzSpacetimeC2 E X) : SG33MainRoot S := sg33MainRoot S

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG33MainRoot S ↔ (NormalVarIdentity S ∧ NormalVarRegular S ∧ FocalVariationPackage S) :=
  Iff.rfl

example {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) (s : ℝ) :
    normalVel σ ℓ u₀ w s = trD (chartAt E (σ u₀)) (chartAt E (σ (u₀ + s • w)))
      (σ (u₀ + s • w)) (ℓ (u₀ + s • w)) := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) :
    normalVar S σ ℓ u₀ w = (fun s => S.maxGeo (σ (u₀ + s • w))
      (trD (chartAt E (σ u₀)) (chartAt E (σ (u₀ + s • w))) (σ (u₀ + s • w))
        (ℓ (u₀ + s • w))) 0) ∧
    normalVarDom S σ ℓ u₀ w = (fun s => S.maxDom (σ (u₀ + s • w))
      (trD (chartAt E (σ u₀)) (chartAt E (σ (u₀ + s • w))) (σ (u₀ + s • w))
        (ℓ (u₀ + s • w))) 0) := ⟨rfl, rfl⟩

example (S : LorentzSpacetimeC2 E X) :
    NullNormalVariation S ↔
      ∀ (d : ℕ) (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ),
        IsNullNormalSurfaceAt S σ ℓ u₀ → ∀ T : ℝ, 0 ≤ T → Icc 0 T ⊆ normalDom S σ ℓ u₀ →
        ∀ w : Fin d → ℝ, ∃ (L R δ : ℝ) (F : ℝ → ℝ → X), IsG3Witness S σ ℓ u₀ T w L R δ F :=
  Iff.rfl

/-! ### 3. Same-object checks -/

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) :
    normalVar S σ ℓ u₀ w 0 = S.maxGeo (σ u₀) (ℓ u₀) 0 ∧
      normalVarDom S σ ℓ u₀ w 0 = S.maxDom (σ u₀) (ℓ u₀) 0 :=
  ⟨(normalVarIdentity S).1 d σ ℓ u₀ w |>.2.1, (normalVarIdentity S).1 d σ ℓ u₀ w |>.2.2⟩

/-- The witness of the frozen SG-32 G3 theorem is the SG-33 variation. -/
example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (h : IsNullNormalSurfaceAt S σ ℓ u₀) (T : ℝ) (hT : 0 ≤ T)
    (hsub : Icc 0 T ⊆ normalDom S σ ℓ u₀) (w : Fin d → ℝ) :
    ∃ (L R δ : ℝ) (F : ℝ → ℝ → X), IsG3Witness S σ ℓ u₀ T w L R δ F ∧
      ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
        (∀ s ∈ Ioo (-δ') δ', EqOn (F s) (normalVar S σ ℓ u₀ w s) (Ioo L R)) ∧
        ∀ t ∈ Ioo L R, varField (E := E) F t = varField (normalVar S σ ℓ u₀ w) t := by
  obtain ⟨L, R, δ, F, hW⟩ := nullNormalVariation S d σ ℓ u₀ h T hT hsub w
  obtain ⟨δ', h1, h2, h3, h4⟩ := (normalVarIdentity S).2.2 d σ ℓ u₀ h T w L R δ F hT hW
  exact ⟨L, R, δ, F, hW, δ', h1, h2, fun s hs => (h3 s hs).2, h4⟩

end Closure

example : CtlVarSphereIn := ctlVarSphereIn
example : CtlVarFieldIn := ctlVarFieldIn
example : CtlPackageConsumer := ctlPackageConsumer
example : CtlMismatchVar := ctlMismatchVar
example : CtlEndpointIn := ctlEndpointIn
example : CtlVarSphereOut := ctlVarSphereOut
example : SG33Controls := sg33Controls

/-- Anti-control supplement (review finding 4): the fresh family is not tangential at `t = 1`. -/
example (w : Fin 2 → ℝ) (hw : w ≠ 0) (β : ℝ) :
    varField (E := Minkowski.E4) (transVar w) 1 ≠
      β • vel (E := Minkowski.E4) (normalGeo Smink sphS ellIn 0) 1 :=
  transVar_not_tangent hw β

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-33 modules. -/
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
  [`SingularityLab.Geometry.SG33Spec, `SingularityLab.Geometry.SG33Bridge,
    `SingularityLab.Geometry.SG33Ctl, `SingularityLab.Geometry.SG33CtlConsumer]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#sg33_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 4 do throwError "SG33-BIND FAIL: SG-33 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``normalVarIdentity, ``SingularityLab.Geometry.trD_self),
     (``normalVarIdentity, ``LorentzSpacetimeC2.vel_eq_trD_deriv),
     (``normalVarIdentity, ``LorentzSpacetimeC2.maxGeo_spec),
     (``normalVarRegular, ``LorentzSpacetimeC2.compact_segment),
     (``normalVarRegular, ``LorentzSpacetimeC2.maxGeo_spec),
     (``normalVarRegular, ``LorentzSpacetimeC2.vel_eq_trD_deriv),
     (``normalVarRegular, ``LorentzSpacetimeC2.gA_vel_chart),
     (``normalVarRegular, ``LorentzSpacetimeC2.IsSpacetimeGeodesic.gA_vel_const),
     (``normalVarRegular, ``LorentzSpacetimeC2.JacobiAt.congr),
     (``normalVarRegular, ``LorentzSpacetimeC2.covDA_congr),
     (``normalVarRegular, ``LorentzSpacetimeC2.IsJacobiAlong.eqOn),
     (``focalVariationPackage, ``SG32Spec.trappedNormalDichotomy),
     (``focalVariationPackage, ``normalVarRegular),
     (``focalVariationPackage, ``LorentzSpacetimeC2.IsJacobiAlong.sum),
     (``ctlPackageConsumer, ``focalVariationPackage),
     (``ctlPackageConsumer, ``SG32Spec.ctlSphereConsumer),
     (``ctlVarSphereIn, ``LorentzSpacetimeC2.maxGeo_spec),
     (``ctlVarFieldIn, ``LorentzSpacetimeC2.maxGeo_spec),
     (``ctlMismatchVar, ``SG32Spec.line_geod),
     (``ctlEndpointIn, ``LorentzSpacetimeC2.maxGeo_spec),
     (``ctlVarSphereOut, ``LorentzSpacetimeC2.maxGeo_spec)]
  -- direct controls must NOT use any SG-33 general theorem
  let indep : List (Name × Name) :=
    [(``ctlVarSphereIn, ``normalVarRegular), (``ctlVarSphereIn, ``focalVariationPackage),
     (``ctlVarSphereIn, ``normalVarIdentity),
     (``ctlVarFieldIn, ``normalVarRegular), (``ctlVarFieldIn, ``focalVariationPackage),
     (``ctlMismatchVar, ``normalVarRegular), (``ctlMismatchVar, ``focalVariationPackage),
     (``ctlEndpointIn, ``normalVarRegular), (``ctlEndpointIn, ``focalVariationPackage),
     (``ctlVarSphereOut, ``normalVarRegular), (``ctlVarSphereOut, ``focalVariationPackage)]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG33-DEP {thm} reaches {tgt}: {ok}"
  for (thm, tgt) in indep do
    let r := (reach env inSG thm).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG33-INDEP {thm} reaches {tgt}: {r}"
  let some ctlIdx := env.getModuleIdx? `SingularityLab.Geometry.SG33Ctl | throwError "no SG33Ctl"
  let ctlImports := env.header.moduleData[ctlIdx.toNat]!.imports.map (·.module)
  let ctlImportsBridge := ctlImports.contains `SingularityLab.Geometry.SG33Bridge
  if ctlImportsBridge then bad := bad + 1
  logInfo m!"SG33-INDEP SG33Ctl imports SG33Bridge: {ctlImportsBridge}"
  let mut nSpec : Nat := 0
  let mut nOther : Nat := 0
  let mut nonStd : Nat := 0
  let mut specThm : Nat := 0
  let mut otherUserDef : Nat := 0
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
      if m == `SingularityLab.Geometry.SG33Spec then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else
        nOther := nOther + 1
        if kind == "def" && !n.isInternalDetail then otherUserDef := otherUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG33-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG33-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 do
    throwError "SG33-BIND FAIL"
  logInfo "SG33-BIND PASS"

#sg33_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms normalVarIdentity
#print axioms normalVarRegular
#print axioms focalVariationPackage
#print axioms sg33MainRoot
#print axioms ctlVarSphereIn
#print axioms ctlVarFieldIn
#print axioms ctlPackageConsumer
#print axioms ctlMismatchVar
#print axioms ctlEndpointIn
#print axioms ctlVarSphereOut
#print axioms sg33Controls

end SG33Check

end SingularityLab.Geometry
