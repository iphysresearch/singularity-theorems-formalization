import SingularityLab.Geometry.SG34CtlConsumer

/-!
# SG-34 binding check (not part of the library; elaborated in a fresh process by the run)

1. Each C1 target (three general targets, the root, four controls and their conjunction) is closed
   by its production theorem, by type ascription.
2. Definitional binding (`rfl` / `Iff.rfl`): the root is exactly `G9 ∧ G10 ∧ G11`; `focalComb`,
   `screenFocal`, `surfaceIndex` unfold to the frozen vocabulary (`maxGeo`, `vel`, frozen
   `indexForm`/`indexDensity`, SG-32 `chiForm`).
3. Same-object checks: G11 implies the frozen SG-32 `TrappedNormalDichotomy` (same frame, same maximal
   domain, same focal data) by projection; the G10 focal combination is the SG-33 variation field
   (part of the G10 statement, closed above).
4. Dependency binding: the proof terms reach the frozen general theorems they are meant to apply
   (transitive closure through SG-34 constants only); the direct controls do **not** reach any SG-34
   general theorem, and the module `SG34Ctl` does not import `SG34Bridge`.
5. Declaration table: every constant of the four SG-34 modules with kind, declaration range and
   axiom closure; the run fails unless every closure is inside `{propext, Classical.choice,
   Quot.sound}`, the spec module contains no theorem, and the other three modules contain no user
   definition.
6. `#print axioms` for the closing theorems (and the post-review anti-control
   `ctlOutgoingNoNegIndex`, which is not a C1 target).
-/

set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG34Check

open Set Filter Topology MatrixODE SG31Spec SG32Spec SG33Spec SG34Spec

/-! ### 1. Closure of the registered targets -/

section Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

example (S : LorentzSpacetimeC2 E X) : SurfaceFocalScreen S := surfaceFocalScreen S
example (S : LorentzSpacetimeC2 E X) : SurfaceFocalIndex S := surfaceFocalIndex S
example (S : LorentzSpacetimeC2 E X) : TrappedFocalIndexPackage S := trappedFocalIndexPackage S
example (S : LorentzSpacetimeC2 E X) : SG34MainRoot S := sg34MainRoot S

/-! ### 2. Definitional binding -/

example (S : LorentzSpacetimeC2 E X) :
    SG34MainRoot S ↔ (SurfaceFocalScreen S ∧ SurfaceFocalIndex S ∧ TrappedFocalIndexPackage S) :=
  Iff.rfl

example {d : ℕ} (J : Fin d → ℝ → E) (c : Fin d → ℝ) :
    focalComb J c = fun t => ∑ a, c a • J a t := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ : Fin d → ℝ) (J : Fin d → ℝ → E) (c : Fin d → ℝ) (β t₁ : ℝ) :
    screenFocal S σ ℓ u₀ J c β t₁ = fun t => (∑ a, c a • J a t) +
      ((-β / t₁) * t) • vel (E := E) (S.maxGeo (σ u₀) (ℓ u₀) 0) t := rfl

example (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X) (ℓ : (Fin d → ℝ) → E)
    (u₀ w : Fin d → ℝ) (V₁ V₂ : ℝ → E) (t₁ b : ℝ) :
    surfaceIndex S σ ℓ u₀ w V₁ V₂ t₁ b =
      (∫ t in (0 : ℝ)..t₁, (S.gA (S.maxGeo (σ u₀) (ℓ u₀) 0)
          (S.covDA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₁) (S.covDA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₁) t -
        S.gA (S.maxGeo (σ u₀) (ℓ u₀) 0) (S.riemA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₁
          (vel (S.maxGeo (σ u₀) (ℓ u₀) 0)) (vel (S.maxGeo (σ u₀) (ℓ u₀) 0))) V₁ t)) +
      (∫ t in t₁..b, (S.gA (S.maxGeo (σ u₀) (ℓ u₀) 0)
          (S.covDA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₂) (S.covDA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₂) t -
        S.gA (S.maxGeo (σ u₀) (ℓ u₀) 0) (S.riemA (S.maxGeo (σ u₀) (ℓ u₀) 0) V₂
          (vel (S.maxGeo (σ u₀) (ℓ u₀) 0)) (vel (S.maxGeo (σ u₀) (ℓ u₀) 0))) V₂ t)) +
      chiForm S σ ℓ u₀ w w := rfl

/-! ### 3. Same-object checks -/

/-- G11 strengthens the frozen SG-32 G5 (same frame, same maximal domain, same focal data). -/
example (S : LorentzSpacetimeC2 E X) : TrappedFocalIndexPackage S → TrappedNormalDichotomy S := by
  intro hP d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  obtain ⟨n, e, hF, he0, hdich⟩ := hP d hdim hd σ ℓ u₀ u h hu hθ hRic J hJ
  refine ⟨n, e, hF, he0, ?_⟩
  rcases hdich with ⟨t₁, ht₁, hpos, hle, hIcc, hfoc, c, hc, β, hβ, -⟩ | hinc
  · exact Or.inl ⟨t₁, ht₁, hpos, hle, hIcc, hfoc, c, hc, β, hβ⟩
  · exact Or.inr hinc

end Closure

example : CtlFocalZeroIndex := ctlFocalZeroIndex
example : CtlFocalIndexNumbers := ctlFocalIndexNumbers
example : CtlFocalIndexConsumer := ctlFocalIndexConsumer
example : CtlOutgoingIndex := ctlOutgoingIndex
example : SG34Controls := sg34Controls

/-- Anti-control added after the semantic review (finding F1): on the outgoing sphere no admissible
broken screen field has negative surface index. -/
example (w : Fin 2 → ℝ) (t₁ b : ℝ) (h0 : 0 ≤ t₁) (h1 : t₁ ≤ b) (V₁ V₂ : ℝ → Minkowski.E4)
    (hV₁ : C1Along (normalGeo Smink sphS ellOut 0) V₁ (normalDom Smink sphS ellOut 0))
    (hV₂ : C1Along (normalGeo Smink sphS ellOut 0) V₂ (normalDom Smink sphS ellOut 0))
    (hperp : ∀ t ∈ normalDom Smink sphS ellOut 0,
      Smink.gA (normalGeo Smink sphS ellOut 0) V₁ (vel (normalGeo Smink sphS ellOut 0)) t = 0 ∧
      Smink.gA (normalGeo Smink sphS ellOut 0) V₂ (vel (normalGeo Smink sphS ellOut 0)) t = 0) :
    0 ≤ surfaceIndex Smink sphS ellOut 0 w V₁ V₂ t₁ b :=
  ctlOutgoingNoNegIndex w h0 h1 hV₁ hV₂ hperp

/-! ### 4–5. Dependency binding and declaration table -/

open Lean Elab Command

/-- Constants reachable from `start` through the type and value of constants of SG-34 modules. -/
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
  [`SingularityLab.Geometry.SG34Spec, `SingularityLab.Geometry.SG34Bridge,
    `SingularityLab.Geometry.SG34Ctl, `SingularityLab.Geometry.SG34CtlConsumer]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#sg34_bind" : command => do
  let env ← getEnv
  let idxs := sgMods.filterMap env.getModuleIdx?
  unless idxs.length == 4 do throwError "SG34-BIND FAIL: SG-34 modules not imported"
  let inSG : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => idxs.contains i
    | none => false
  let deps : List (Name × Name) :=
    [(``surfaceFocalScreen, ``SG32Spec.jacobi_add_tangent),
     (``surfaceFocalScreen, ``SG32Spec.b0EqChi),
     (``surfaceFocalScreen, ``SG32Spec.exists_adaptedFrame),
     (``surfaceFocalScreen, ``LorentzSpacetimeC2.tangent_jacobi),
     (``surfaceFocalScreen, ``LorentzSpacetimeC2.IsJacobiAlong.eqOn₂),
     (``surfaceFocalScreen, ``IsLorentzian.pos_of_perp_null_not_mem),
     (``surfaceFocalScreen, ``LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi),
     (``surfaceFocalScreen, ``SG33Spec.surfTan_comb_ne),
     (``surfaceFocalIndex, ``surfaceFocalScreen),
     (``surfaceFocalIndex, ``LorentzSpacetimeC2.exists_parallelAlong),
     (``surfaceFocalIndex, ``LorentzSpacetimeC2.indexDensity_add_smul),
     (``surfaceFocalIndex, ``LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi),
     (``surfaceFocalIndex, ``SG33Spec.normalVarRegular),
     (``trappedFocalIndexPackage, ``SG32Spec.trappedNormalDichotomy),
     (``trappedFocalIndexPackage, ``surfaceFocalScreen),
     (``trappedFocalIndexPackage, ``surfaceFocalIndex),
     (``ctlFocalIndexConsumer, ``trappedFocalIndexPackage),
     (``ctlFocalIndexConsumer, ``SG32Spec.ctlSphereConsumer),
     (``ctlFocalZeroIndex, ``SG32Spec.surfJac_ellE),
     (``ctlFocalIndexNumbers, ``SG32Spec.covDA_smink),
     (``ctlOutgoingIndex, ``SG32Spec.no_focal_ellE),
     (``ctlOutgoingNoNegIndex, ``IsLorentzian.nonneg_of_perp_null)]
  -- direct controls must NOT use any SG-34 general theorem
  let indep : List (Name × Name) :=
    [(``ctlFocalZeroIndex, ``surfaceFocalScreen), (``ctlFocalZeroIndex, ``surfaceFocalIndex),
     (``ctlFocalZeroIndex, ``trappedFocalIndexPackage),
     (``ctlFocalIndexNumbers, ``surfaceFocalScreen), (``ctlFocalIndexNumbers, ``surfaceFocalIndex),
     (``ctlFocalIndexNumbers, ``trappedFocalIndexPackage),
     (``ctlOutgoingIndex, ``surfaceFocalScreen), (``ctlOutgoingIndex, ``surfaceFocalIndex),
     (``ctlOutgoingIndex, ``trappedFocalIndexPackage)]
  let mut bad : Nat := 0
  for (thm, tgt) in deps do
    let ok := (reach env inSG thm).contains tgt
    unless ok do bad := bad + 1
    logInfo m!"SG34-DEP {thm} reaches {tgt}: {ok}"
  for (thm, tgt) in indep do
    let r := (reach env inSG thm).contains tgt
    if r then bad := bad + 1
    logInfo m!"SG34-INDEP {thm} reaches {tgt}: {r}"
  let some ctlIdx := env.getModuleIdx? `SingularityLab.Geometry.SG34Ctl | throwError "no SG34Ctl"
  let ctlImports := env.header.moduleData[ctlIdx.toNat]!.imports.map (·.module)
  let ctlImportsBridge := ctlImports.contains `SingularityLab.Geometry.SG34Bridge
  if ctlImportsBridge then bad := bad + 1
  logInfo m!"SG34-INDEP SG34Ctl imports SG34Bridge: {ctlImportsBridge}"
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
      if m == `SingularityLab.Geometry.SG34Spec then
        nSpec := nSpec + 1
        if kind == "theorem" && !n.isInternalDetail then specThm := specThm + 1
      else
        nOther := nOther + 1
        if kind == "def" && !n.isInternalDetail then otherUserDef := otherUserDef + 1
      let axStr := ",".intercalate (axs.toList.map (·.toString))
      logInfo (s!"SG34-DECL {m} {kind} {n} {lines} axioms=[{axStr}]")
  logInfo m!"SG34-DECL-SUMMARY spec={nSpec} other={nOther} nonstandard={nonStd} spec_theorems={specThm} other_user_defs={otherUserDef} dep_failures={bad}"
  unless bad == 0 && nonStd == 0 && specThm == 0 && otherUserDef == 0 do
    throwError "SG34-BIND FAIL"
  logInfo "SG34-BIND PASS"

#sg34_bind

/-! ### 6. Axiom closures of the closing theorems -/

#print axioms surfaceFocalScreen
#print axioms surfaceFocalIndex
#print axioms trappedFocalIndexPackage
#print axioms sg34MainRoot
#print axioms ctlFocalZeroIndex
#print axioms ctlFocalIndexNumbers
#print axioms ctlFocalIndexConsumer
#print axioms ctlOutgoingIndex
#print axioms sg34Controls
#print axioms ctlOutgoingNoNegIndex

end SG34Check

end SingularityLab.Geometry
