# SG-11R 完整类型附录（自动生成自 `logs/sg11r_run4/audit.log`）

审计结论行：

- `SG-ELISIONS: 124 public constants with ⋯ in the default print: 118 proof arguments only, 6 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 126 SingularityLab modules in the import closure, 3947 constants checked (3022 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace; prefix traversal visits 6`
- `SG-DEP PASS: SG-11R modules 59 constants across 4 modules; trigger conversion free of chronology/average/genericity/completeness; original-trigger roots pass through SG-10's matter root; smooth system is the SG-11 system for U.toFun; the R3 budget and conjugate use the actual scalarStress with phiU_scalarEFE and SG-10's point-source lemma; 32 positive controls; minimal root still free of Klein–Gordon`
- `SG-AUDIT-LOCAL PASS: 23 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-11R 新增 4 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.ScalarMatterTrigger`（7 项）

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.originalTriggerDual_implies_matterBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.HPTrappingConditionDual → S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ
```

#### `SingularityLab.Geometry.LorentzSpacetime.originalTrigger_implies_matterBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ → S.HPTrappingCondition → S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric →
            S.HPTrappingConditionDual →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric → S.HPTrappingConditionDual → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalar_nullHalfLine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ → S.ScalarEinsteinEquation φ U κ Λ → S.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_via_matter_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 < κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric →
            S.HPTrappingCondition →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

### 模块 `SingularityLab.Geometry.ScalarPotential`（34 项）

#### `SingularityLab.Geometry.SmoothPotential.rec`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {motive : SingularityLab.Geometry.SmoothPotential → Sort u} →
  ((toFun : ℝ → ℝ) → (contDiff : ContDiff ℝ (↑⊤) toFun) → motive { toFun := toFun, contDiff := contDiff }) →
    (t : SingularityLab.Geometry.SmoothPotential) → motive t
```

#### `SingularityLab.Geometry.SmoothPotential.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Sort u → SingularityLab.Geometry.SmoothPotential → SingularityLab.Geometry.SmoothPotential → Sort u
```

#### `SingularityLab.Geometry.SmoothPotential.contDiff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (self : SingularityLab.Geometry.SmoothPotential), ContDiff ℝ (↑⊤) self.toFun
```

#### `SingularityLab.Geometry.phiZero_smoothUPlusOne_EFE_fails`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬SingularityLab.Geometry.minkowskiSpacetime.SmoothEinsteinKGSystem SingularityLab.Geometry.phiZero
    SingularityLab.Geometry.smoothUPlusOne 1 1
```

#### `SingularityLab.Geometry.SmoothPotential.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (toFun : ℝ → ℝ) (contDiff : ContDiff ℝ (↑⊤) toFun),
  sizeOf { toFun := toFun, contDiff := contDiff } = 1 + sizeOf contDiff
```

#### `SingularityLab.Geometry.SmoothPotential.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {P : Sort u} →
  {t t' : SingularityLab.Geometry.SmoothPotential} →
    t = t' → SingularityLab.Geometry.SmoothPotential.noConfusionType P t t'
```

#### `SingularityLab.Geometry.SmoothPotential.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {toFun : ℝ → ℝ} {contDiff : ContDiff ℝ (↑⊤) toFun} {toFun_1 : ℝ → ℝ} {contDiff_1 : ContDiff ℝ (↑⊤) toFun_1},
  { toFun := toFun, contDiff := contDiff } = { toFun := toFun_1, contDiff := contDiff_1 } → toFun = toFun_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.kleinGordon`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ}, S.SmoothEinsteinKGSystem φ U κ Λ → S.KleinGordon φ U.toFun
```

#### `SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.scalarEinstein`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  S.SmoothEinsteinKGSystem φ U κ Λ → S.ScalarEinsteinEquation φ U.toFun κ Λ
```

#### `SingularityLab.Geometry.smoothUPlusOne`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SmoothPotential
```

#### `SingularityLab.Geometry.SmoothPotential.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (toFun : ℝ → ℝ) (contDiff : ContDiff ℝ (↑⊤) toFun) (toFun_1 : ℝ → ℝ) (contDiff_1 : ContDiff ℝ (↑⊤) toFun_1),
  ({ toFun := toFun, contDiff := contDiff } = { toFun := toFun_1, contDiff := contDiff_1 }) = (toFun = toFun_1)
```

#### `SingularityLab.Geometry.SmoothPotential.differentiableAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (U : SingularityLab.Geometry.SmoothPotential) (u : ℝ), DifferentiableAt ℝ U.toFun u
```

#### `SingularityLab.Geometry.smoothUMinusOne`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SmoothPotential
```

#### `SingularityLab.Geometry.smoothUMinusOne_toFun`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.smoothUMinusOne.toFun = SingularityLab.Geometry.UMinusOne
```

#### `SingularityLab.Geometry.SmoothPotential`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Type
```

#### `SingularityLab.Geometry.SmoothPotential.recOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {motive : SingularityLab.Geometry.SmoothPotential → Sort u} →
  (t : SingularityLab.Geometry.SmoothPotential) →
    ((toFun : ℝ → ℝ) → (contDiff : ContDiff ℝ (↑⊤) toFun) → motive { toFun := toFun, contDiff := contDiff }) → motive t
```

#### `SingularityLab.Geometry.smoothUZero_toFun`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.smoothUZero.toFun = SingularityLab.Geometry.UZero
```

#### `SingularityLab.Geometry.phiU_smoothSystem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.SmoothEinsteinKGSystem SingularityLab.Geometry.phiU
  SingularityLab.Geometry.smoothUZero 2 0
```

#### `SingularityLab.Geometry.SmoothPotential.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {P : Sort u} →
  {toFun : ℝ → ℝ} →
    {contDiff : ContDiff ℝ (↑⊤) toFun} →
      {toFun' : ℝ → ℝ} →
        {contDiff' : ContDiff ℝ (↑⊤) toFun'} →
          { toFun := toFun, contDiff := contDiff } = { toFun := toFun', contDiff := contDiff' } →
            (toFun = toFun' → P) → P
```

#### `SingularityLab.Geometry.smoothUPlusOne_toFun`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.smoothUPlusOne.toFun = SingularityLab.Geometry.UPlusOne
```

#### `SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      SingularityLab.Geometry.LorentzSpacetime E X →
                        SingularityLab.Geometry.ScalarField X → SingularityLab.Geometry.SmoothPotential → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothEinsteinKGSystem_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  (U : SingularityLab.Geometry.SmoothPotential) (κ Λ : ℝ),
  S.SmoothEinsteinKGSystem φ U κ Λ ↔ S.EinsteinKGSystem φ U.toFun κ Λ
```

#### `SingularityLab.Geometry.smoothUPlusOne_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.smoothUPlusOne.toFun u = 0
```

#### `SingularityLab.Geometry.SmoothPotential.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SmoothPotential → ℕ
```

#### `SingularityLab.Geometry.LorentzSpacetime.SmoothEinsteinKGSystem.box_eq_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  S.SmoothEinsteinKGSystem φ U κ Λ →
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
      y ∈ (S.metric e he).U → ∀ (u : ℝ), φ.toFun (↑e.symm y) = u → S.boxChart φ e he y = deriv U.toFun u
```

#### `SingularityLab.Geometry.SmoothPotential.hasDerivAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (U : SingularityLab.Geometry.SmoothPotential) (u : ℝ), HasDerivAt U.toFun (deriv U.toFun u) u
```

#### `SingularityLab.Geometry.smoothUZero`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SmoothPotential
```

#### `SingularityLab.Geometry.smoothUZero_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.smoothUZero.toFun u = 0
```

#### `SingularityLab.Geometry.phiZero_smoothSystem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.SmoothEinsteinKGSystem SingularityLab.Geometry.phiZero
  SingularityLab.Geometry.smoothUMinusOne 1 1
```

#### `SingularityLab.Geometry.SmoothPotential.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {motive : SingularityLab.Geometry.SmoothPotential → Sort u} →
  (t : SingularityLab.Geometry.SmoothPotential) →
    ((toFun : ℝ → ℝ) → (contDiff : ContDiff ℝ (↑⊤) toFun) → motive { toFun := toFun, contDiff := contDiff }) → motive t
```

#### `SingularityLab.Geometry.SmoothPotential.toFun`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SmoothPotential → ℝ → ℝ
```

#### `SingularityLab.Geometry.SmoothPotential.mk`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (toFun : ℝ → ℝ) → ContDiff ℝ (↑⊤) toFun → SingularityLab.Geometry.SmoothPotential
```

#### `SingularityLab.Geometry.SmoothPotential.differentiable`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (U : SingularityLab.Geometry.SmoothPotential), Differentiable ℝ U.toFun
```

#### `SingularityLab.Geometry.smoothUMinusOne_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.smoothUMinusOne.toFun u = 0
```

### 模块 `SingularityLab.Geometry.ScalarKGHP`（7 项）

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  0 ≤ κ →
    S.SmoothEinsteinKGSystem φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U.toFun κ Λ →
          S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.phiU_smoothSystem_inhabited`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.SmoothEinsteinKGSystem SingularityLab.Geometry.phiU
  SingularityLab.Geometry.smoothUZero 2 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  0 ≤ κ →
    S.SmoothEinsteinKGSystem φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U.toFun κ Λ →
          S.CausalGeneric →
            S.HPTrappingConditionDual →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  0 ≤ κ →
    S.SmoothEinsteinKGSystem φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U.toFun κ Λ →
          S.CausalGeneric → S.HPTrappingConditionDual → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  0 ≤ κ →
    S.SmoothEinsteinKGSystem φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U.toFun κ Λ →
          S.CausalGeneric →
            S.HPTrappingCondition →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.phiZero_smoothSystem_inhabited`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.SmoothEinsteinKGSystem SingularityLab.Geometry.phiZero
  SingularityLab.Geometry.smoothUMinusOne 1 1
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalarKG_via_matter`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X}
  {U : SingularityLab.Geometry.SmoothPotential} {κ Λ : ℝ},
  0 < κ →
    S.SmoothEinsteinKGSystem φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U.toFun κ Λ →
          S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

### 模块 `SingularityLab.Geometry.ScalarPointControls`（5 项）

#### `SingularityLab.Geometry.phiU_scalarStress_conjugate_scope`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamN Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.PlaneWave.pw.CCone (SingularityLab.Geometry.PlaneWave.gamN t)
        (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN t)) ∧
    ¬SingularityLab.Geometry.PlaneWave.pw.CausalGeneric
```

#### `SingularityLab.Geometry.phiU_scalarStress_flux_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.fluxT
      (SingularityLab.Geometry.PlaneWave.pw.scalarStress SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero)
      SingularityLab.Geometry.PlaneWave.gamN t =
    1
```

#### `SingularityLab.Geometry.phiU_scalarStress_matterBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget 2
  (SingularityLab.Geometry.PlaneWave.pw.scalarStress SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero) 2
  SingularityLab.Geometry.PlaneWave.gamN (3 * Real.pi / 4)
  (SingularityLab.MatrixODE.theta
    (SingularityLab.Geometry.PlaneWave.pw.jacobiMatA SingularityLab.Geometry.PlaneWave.gamN
      SingularityLab.Geometry.PlaneWave.nE SingularityLab.Geometry.PlaneWave.sinJ (3 * Real.pi / 4))
    (SingularityLab.Geometry.PlaneWave.pw.jacobiMatA' SingularityLab.Geometry.PlaneWave.gamN
      SingularityLab.Geometry.PlaneWave.nE SingularityLab.Geometry.PlaneWave.sinJ (3 * Real.pi / 4)))
```

#### `SingularityLab.Geometry.phiU_scalarStress_indexCost_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {R : ℝ},
  0 < R →
    SingularityLab.Geometry.LorentzSpacetime.matterIndexCost 2
        (SingularityLab.Geometry.PlaneWave.pw.scalarStress SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero) 2
        SingularityLab.Geometry.PlaneWave.gamN (3 * Real.pi / 4) R =
      SingularityLab.MatrixODE.indexCost 2
        (SingularityLab.Geometry.PlaneWave.pw.ricA SingularityLab.Geometry.PlaneWave.gamN) (3 * Real.pi / 4) R
```

#### `SingularityLab.Geometry.phiU_scalarStress_conjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∃ R,
  0 < R ∧
    ∃ b,
      3 * Real.pi / 4 < b ∧
        b ≤ 3 * Real.pi / 4 + 2 * R ∧
          SingularityLab.Geometry.PlaneWave.pw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamN Set.univ 0 b
```

## 2. 全库默认打印中的 `⋯` 逐项分类（124 个公开常量）

| 模块 | 常量 | 分类 |
|---|---|---|
| `SingularityLab.Geometry.Curve` | `SingularityLab.Geometry.LorentzMetric.IsGeodesic.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Curve` | `SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic.match_1_2` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Curve` | `SingularityLab.Geometry.LorentzMetric.IsGeodesic.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Curve` | `SingularityLab.Geometry.LorentzMetric.IsGeodesic.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Jacobi` | `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Jacobi` | `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Jacobi` | `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsNullFrame.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.dualBasis.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsNullFrame.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsNullFrame.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Frame` | `SingularityLab.Geometry.dualBasis.eq_1` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.Focal` | `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Focal` | `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Focal` | `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Minkowski` | `SingularityLab.Geometry.Minkowski.minkowski.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Minkowski` | `SingularityLab.Geometry.LorentzMetric.mk.congr_simp` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.Spacetime` | `SingularityLab.Geometry.LorentzSpacetime.metric.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Spacetime` | `SingularityLab.Geometry.LorentzSpacetime.transitionChart.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Along` | `SingularityLab.Geometry.LorentzSpacetime.met.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.LorentzSpacetime.geodesic_chart_pair` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.subset_of_open_closed.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.glue_exists.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.eqOn.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_3` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongODE` | `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_5` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.matrix_data_of_local` | `default=5 deepTermTruncation=no proofArgs=5 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.AlongFrame` | `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.GeodesicFlow` | `SingularityLab.Geometry.LorentzMetric.maxG.eq_1` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.SecondVariation` | `SingularityLab.Geometry.LorentzMetric.IsVariation.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.SecondVariation` | `SingularityLab.Geometry.LorentzMetric.IsVariation.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.SecondVariation` | `SingularityLab.Geometry.LorentzMetric.IsVariation.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ExpMap` | `SingularityLab.Geometry.LorentzSpacetime.expVar_local` | `default=7 deepTermTruncation=no proofArgs=7 fullPrint=0` |
| `SingularityLab.Geometry.Causal` | `SingularityLab.Geometry.LorentzSpacetime.timeAt.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.Causal` | `SingularityLab.Geometry.LorentzSpacetime.timeField.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.NullFocal` | `SingularityLab.Geometry.LorentzSpacetime.ScreenData.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.NullFocal` | `SingularityLab.Geometry.LorentzSpacetime.ScreenData.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.NullFocal` | `SingularityLab.Geometry.LorentzSpacetime.ScreenData.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.NullNormalPair` | `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.NullNormalPair` | `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale.eq_1` | `default=11 deepTermTruncation=no proofArgs=11 fullPrint=0` |
| `SingularityLab.Geometry.NullNormalPair` | `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.congr_simp` | `default=9 deepTermTruncation=no proofArgs=9 fullPrint=0` |
| `SingularityLab.Geometry.HyperFocalAlong` | `SingularityLab.Geometry.LorentzSpacetime.HyperData.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.HyperFocalAlong` | `SingularityLab.Geometry.LorentzSpacetime.HyperData.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.HyperFocalAlong` | `SingularityLab.Geometry.LorentzSpacetime.HyperData.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.casesOn` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.rec` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.LorentzSpacetime.IsPiece.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.below.casesOn` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.recOn` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.below.trans` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.LorentzSpacetime.IsPiece.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.below.rec` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.PW.below.piece` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalCurve` | `SingularityLab.Geometry.LorentzSpacetime.IsPiece.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ChartCausal` | `SingularityLab.Geometry.LorentzSpacetime.mk.congr_simp` | `default=5 deepTermTruncation=no proofArgs=5 fullPrint=0` |
| `SingularityLab.Geometry.ChartCausal` | `SingularityLab.Geometry.LorentzSpacetime.rev.eq_1` | `default=5 deepTermTruncation=no proofArgs=5 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausal` | `SingularityLab.Geometry.LorentzSpacetime.ChartT.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausal` | `SingularityLab.Geometry.LorentzSpacetime.ChartCb.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausalChart` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.Rel.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausalChart` | `SingularityLab.Geometry.LorentzSpacetime.ChartC.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausalChart` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.hT` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausalChart` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.D` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.LocalCausalChart` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.radial_curve` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CausalSets` | `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EPast.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalSets` | `SingularityLab.Geometry.LorentzSpacetime.IPast_subset_JPast.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalSets` | `SingularityLab.Geometry.LorentzSpacetime.IFut_subset_JFut.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalSets` | `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EFut.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.GeodesicCausal` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.radial_geodesic` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.MaxGeodesic` | `SingularityLab.Geometry.LorentzSpacetime.LCChart.continuousOn_g` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CauchyHorizon` | `SingularityLab.Geometry.LorentzSpacetime.subset_interior_DPlus.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CausalLine` | `SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusion` | `default=1 deepTermTruncation=yes proofArgsInDeepPrint=0 fullPrint=0` |
| `SingularityLab.Geometry.AverageConvergence` | `SingularityLab.Geometry.LorentzSpacetime.plateauAverage_ricA_iff_chart` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.TrappedReduce` | `SingularityLab.Geometry.LorentzSpacetime.EFut_inner.match_1_4` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.TrappedReduce` | `SingularityLab.Geometry.LorentzSpacetime.EFut_inner.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.FocalExit` | `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.mk` | `default=2 deepTermTruncation=yes proofArgsInDeepPrint=0 fullPrint=0` |
| `SingularityLab.Geometry.FocalExit` | `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.casesOn` | `default=4 deepTermTruncation=yes proofArgsInDeepPrint=1 fullPrint=0` |
| `SingularityLab.Geometry.FocalExit` | `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.rec` | `default=3 deepTermTruncation=yes proofArgsInDeepPrint=1 fullPrint=0` |
| `SingularityLab.Geometry.FocalExit` | `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.recOn` | `default=4 deepTermTruncation=yes proofArgsInDeepPrint=1 fullPrint=0` |
| `SingularityLab.Geometry.SpacelikePatch` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.mem_U_metric` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.SpacelikePatch` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.noConfusion` | `default=1 deepTermTruncation=yes proofArgsInDeepPrint=0 fullPrint=0` |
| `SingularityLab.Geometry.SpacelikePatch` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.spacelike` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.SpacelikeLocal` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.exists_nhds_param.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.SpacelikeLocal` | `SingularityLab.Geometry.LorentzSpacetime.exit_of_nonnormal` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.CompactHypersurface` | `SingularityLab.Geometry.exists_not_perp_hypersurface.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.exists_surfaceJacobiData` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.bundle_facts` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.cCone_trD` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.unitNullBundle.eq_1` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.TrappedSurface` | `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.NullHalfAverage` | `SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_iff_chart` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.HalfLineHP` | `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.NullPlateauBudget` | `SingularityLab.Geometry.LorentzSpacetime.normal_cCone` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.NullPlateauBudget` | `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_budget` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.PlaneWaveCurvature` | `SingularityLab.Geometry.PlaneWave.metric.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.PlaneWaveGeodesic` | `SingularityLab.Geometry.PlaneWave.spacetime.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.StressTensor` | `SingularityLab.Geometry.LorentzSpacetime.chartScal.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.StressTensor` | `SingularityLab.Geometry.LorentzSpacetime.traceT.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.StressTensor` | `SingularityLab.Geometry.StressTensorField.T.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.MatterConvergence` | `SingularityLab.Geometry.LorentzSpacetime.traceTA.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.MatterConvergence` | `SingularityLab.Geometry.LorentzSpacetime.matterFormA.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.MatterControls` | `SingularityLab.Geometry.negDt_kappaZero_control` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.MatterKinetic` | `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarStress` | `SingularityLab.Geometry.LorentzSpacetime.scalarStressChart.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarConvergence` | `SingularityLab.Geometry.LorentzSpacetime.scalarStressT.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarConvergence` | `SingularityLab.Geometry.StressTensorField.mk.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.ScalarConvergence` | `SingularityLab.Geometry.LorentzSpacetime.scalarStress.eq_1` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.ScalarHessian` | `SingularityLab.Geometry.LorentzSpacetime.box_chartAt` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarControls` | `ContinuousLinearMap.proj.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarControls` | `SingularityLab.Geometry.LorentzSpacetime.hessChart.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.ScalarControls` | `SingularityLab.Geometry.ScalarField.mk.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |

### 默认打印有深层截断的 6 个常量的深层完整打印

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusion`

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {inst_2 : FiniteDimensional ℝ E} →
          {X : Type u_2} →
            {inst_3 : TopologicalSpace X} →
              {inst_4 : ChartedSpace E X} →
                {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                  {inst_6 : T2Space X} →
                    {inst_7 : SecondCountableTopology X} →
                      {inst_8 : Fact (Module.finrank ℝ E = 4)} →
                        {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                          {𝒰 : Ultrafilter ℕ} →
                            {c : ℕ → ℝ → X} →
                              {a b : ℕ → ℝ} →
                                {x : X} →
                                  {t : S.Chain 𝒰 c a b x} →
                                    {E' : Type u_1} →
                                      {inst' : NormedAddCommGroup E'} →
                                        {inst'_1 : NormedSpace ℝ E'} →
                                          {inst'_2 : FiniteDimensional ℝ E'} →
                                            {X' : Type u_2} →
                                              {inst'_3 : TopologicalSpace X'} →
                                                {inst'_4 : ChartedSpace E' X'} →
                                                  {inst'_5 :
                                                      HasGroupoid X'
                                                        (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                                    {inst'_6 : T2Space X'} →
                                                      {inst'_7 : SecondCountableTopology X'} →
                                                        {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                          {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                            {𝒰' : Ultrafilter ℕ} →
                                                              {c' : ℕ → ℝ → X'} →
                                                                {a' b' : ℕ → ℝ} →
                                                                  {x' : X'} →
                                                                    {t' : S'.Chain 𝒰' c' a' b' x'} →
                                                                      E = E' →
                                                                        inst ≍ inst' →
                                                                          inst_1 ≍ inst'_1 →
                                                                            inst_2 ≍ inst'_2 →
                                                                              X = X' →
                                                                                inst_3 ≍ inst'_3 →
                                                                                  inst_4 ≍ inst'_4 →
                                                                                    inst_5 ≍ inst'_5 →
                                                                                      inst_6 ≍ inst'_6 →
                                                                                        inst_7 ≍ inst'_7 →
                                                                                          inst_8 ≍ inst'_8 →
                                                                                            S ≍ S' →
                                                                                              𝒰 = 𝒰' →
                                                                                                c ≍ c' →
                                                                                                  a = a' →
                                                                                                    b = b' →
                                                                                                      x ≍ x' →
                                                                                                        t ≍ t' →
                                                                                                          SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusionType
                                                                                                            P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.mk`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {φ : F₂ → E} {V : Set F₂} {y₀ : F₂} {k₀ : E} {γ : ℝ → X}
  {I : Set ℝ} {l : ℝ → E} {f : Fin 2 → ℝ → E} {u : Fin 2 → F₂} {J : Fin 2 → ℝ → E},
  IsOpen V →
    ContDiffOn ℝ (↑⊤) φ V →
      y₀ ∈ V →
        S.IsSpacetimeGeodesic γ I →
          0 ∈ I →
            γ 0 ∈ e.source →
              ↑e (γ 0) = φ y₀ →
                SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.vel γ) 0 = k₀ →
                  S.IsNullFrameAlong γ l f I →
                    (∀ (j : Fin 2), SingularityLab.Geometry.rep e γ (f j) 0 = (fderiv ℝ φ y₀) (u j)) →
                      (∀ (i j : Fin 2),
                          (((S.metric e he).g (φ y₀)) ((fderiv ℝ φ y₀) (u i))) ((fderiv ℝ φ y₀) (u j)) =
                            if i = j then 1 else 0) →
                        (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
                          (∀ (j : Fin 2), SingularityLab.Geometry.rep e γ (J j) 0 = (fderiv ℝ φ y₀) (u j)) →
                            (∀ (i j : Fin 2), S.gA γ (f i) (S.covDA γ (J j)) 0 = -S.secondFFv φ y₀ k₀ (u j) (u i)) →
                              (∀ (j : Fin 2), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) 0 = 0) →
                                (∀ (w : F₂), (((S.metric e he).g (φ y₀)) k₀) ((fderiv ℝ φ y₀) w) = 0) →
                                  (((S.metric e he).g (φ y₀)) k₀) k₀ = 0 →
                                    (∀ (w : F₂),
                                        w ≠ 0 →
                                          0 < (((S.metric e he).g (φ y₀)) ((fderiv ℝ φ y₀) w)) ((fderiv ℝ φ y₀) w)) →
                                      SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ V y₀ k₀ γ I l f u J
```

#### `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.casesOn`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {φ : F₂ → E} →
                                    {V : Set F₂} →
                                      {y₀ : F₂} →
                                        {k₀ : E} →
                                          {γ : ℝ → X} →
                                            {I : Set ℝ} →
                                              {l : ℝ → E} →
                                                {f : Fin 2 → ℝ → E} →
                                                  {u : Fin 2 → F₂} →
                                                    {J : Fin 2 → ℝ → E} →
                                                      {motive :
                                                          SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ V
                                                              y₀ k₀ γ I l f u J →
                                                            Sort u} →
                                                        (t :
                                                            SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ
                                                              V y₀ k₀ γ I l f u J) →
                                                          ((isOpen_V : IsOpen V) →
                                                              (smooth : ContDiffOn ℝ (↑⊤) φ V) →
                                                                (mem : y₀ ∈ V) →
                                                                  (geod : S.IsSpacetimeGeodesic γ I) →
                                                                    (zero_mem : 0 ∈ I) →
                                                                      (src : γ 0 ∈ e.source) →
                                                                        (pos : ↑e (γ 0) = φ y₀) →
                                                                          (vel0 :
                                                                              SingularityLab.Geometry.rep e γ
                                                                                  (SingularityLab.Geometry.vel γ) 0 =
                                                                                k₀) →
                                                                            (frame : S.IsNullFrameAlong γ l f I) →
                                                                              (init :
                                                                                  ∀ (j : Fin 2),
                                                                                    SingularityLab.Geometry.rep e γ
                                                                                        (f j) 0 =
                                                                                      (fderiv ℝ φ y₀) (u j)) →
                                                                                (orth :
                                                                                    ∀ (i j : Fin 2),
                                                                                      (((S.metric e he).g (φ y₀))
                                                                                            ((fderiv ℝ φ y₀) (u i)))
                                                                                          ((fderiv ℝ φ y₀) (u j)) =
                                                                                        if i = j then 1 else 0) →
                                                                                  (jac :
                                                                                      ∀ (j : Fin 2),
                                                                                        S.IsJacobiAlong γ (J j) I) →
                                                                                    (jac0 :
                                                                                        ∀ (j : Fin 2),
                                                                                          SingularityLab.Geometry.rep e
                                                                                              γ (J j) 0 =
                                                                                            (fderiv ℝ φ y₀) (u j)) →
                                                                                      (jacD :
                                                                                          ∀ (i j : Fin 2),
                                                                                            S.gA γ (f i)
                                                                                                (S.covDA γ (J j)) 0 =
                                                                                              -S.secondFFv φ y₀ k₀ (u j)
                                                                                                  (u i)) →
                                                                                        (jacDk :
                                                                                            ∀ (j : Fin 2),
                                                                                              S.gA γ
                                                                                                  (SingularityLab.Geometry.vel
                                                                                                    γ)
                                                                                                  (S.covDA γ (J j)) 0 =
                                                                                                0) →
                                                                                          (normal :
                                                                                              ∀ (w : F₂),
                                                                                                (((S.metric e he).g
                                                                                                        (φ y₀))
                                                                                                      k₀)
                                                                                                    ((fderiv ℝ φ y₀)
                                                                                                      w) =
                                                                                                  0) →
                                                                                            (null :
                                                                                                (((S.metric e he).g
                                                                                                        (φ y₀))
                                                                                                      k₀)
                                                                                                    k₀ =
                                                                                                  0) →
                                                                                              (spacelike :
                                                                                                  ∀ (w : F₂),
                                                                                                    w ≠ 0 →
                                                                                                      0 <
                                                                                                        (((S.metric e
                                                                                                                  he).g
                                                                                                              (φ y₀))
                                                                                                            ((fderiv ℝ φ
                                                                                                                y₀)
                                                                                                              w))
                                                                                                          ((fderiv ℝ φ
                                                                                                              y₀)
                                                                                                            w)) →
                                                                                                motive ⋯) →
                                                            motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.rec`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {φ : F₂ → E} →
                                    {V : Set F₂} →
                                      {y₀ : F₂} →
                                        {k₀ : E} →
                                          {γ : ℝ → X} →
                                            {I : Set ℝ} →
                                              {l : ℝ → E} →
                                                {f : Fin 2 → ℝ → E} →
                                                  {u : Fin 2 → F₂} →
                                                    {J : Fin 2 → ℝ → E} →
                                                      {motive :
                                                          SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ V
                                                              y₀ k₀ γ I l f u J →
                                                            Sort u} →
                                                        ((isOpen_V : IsOpen V) →
                                                            (smooth : ContDiffOn ℝ (↑⊤) φ V) →
                                                              (mem : y₀ ∈ V) →
                                                                (geod : S.IsSpacetimeGeodesic γ I) →
                                                                  (zero_mem : 0 ∈ I) →
                                                                    (src : γ 0 ∈ e.source) →
                                                                      (pos : ↑e (γ 0) = φ y₀) →
                                                                        (vel0 :
                                                                            SingularityLab.Geometry.rep e γ
                                                                                (SingularityLab.Geometry.vel γ) 0 =
                                                                              k₀) →
                                                                          (frame : S.IsNullFrameAlong γ l f I) →
                                                                            (init :
                                                                                ∀ (j : Fin 2),
                                                                                  SingularityLab.Geometry.rep e γ (f j)
                                                                                      0 =
                                                                                    (fderiv ℝ φ y₀) (u j)) →
                                                                              (orth :
                                                                                  ∀ (i j : Fin 2),
                                                                                    (((S.metric e he).g (φ y₀))
                                                                                          ((fderiv ℝ φ y₀) (u i)))
                                                                                        ((fderiv ℝ φ y₀) (u j)) =
                                                                                      if i = j then 1 else 0) →
                                                                                (jac :
                                                                                    ∀ (j : Fin 2),
                                                                                      S.IsJacobiAlong γ (J j) I) →
                                                                                  (jac0 :
                                                                                      ∀ (j : Fin 2),
                                                                                        SingularityLab.Geometry.rep e γ
                                                                                            (J j) 0 =
                                                                                          (fderiv ℝ φ y₀) (u j)) →
                                                                                    (jacD :
                                                                                        ∀ (i j : Fin 2),
                                                                                          S.gA γ (f i) (S.covDA γ (J j))
                                                                                              0 =
                                                                                            -S.secondFFv φ y₀ k₀ (u j)
                                                                                                (u i)) →
                                                                                      (jacDk :
                                                                                          ∀ (j : Fin 2),
                                                                                            S.gA γ
                                                                                                (SingularityLab.Geometry.vel
                                                                                                  γ)
                                                                                                (S.covDA γ (J j)) 0 =
                                                                                              0) →
                                                                                        (normal :
                                                                                            ∀ (w : F₂),
                                                                                              (((S.metric e he).g
                                                                                                      (φ y₀))
                                                                                                    k₀)
                                                                                                  ((fderiv ℝ φ y₀) w) =
                                                                                                0) →
                                                                                          (null :
                                                                                              (((S.metric e he).g
                                                                                                      (φ y₀))
                                                                                                    k₀)
                                                                                                  k₀ =
                                                                                                0) →
                                                                                            (spacelike :
                                                                                                ∀ (w : F₂),
                                                                                                  w ≠ 0 →
                                                                                                    0 <
                                                                                                      (((S.metric e
                                                                                                                he).g
                                                                                                            (φ y₀))
                                                                                                          ((fderiv ℝ φ
                                                                                                              y₀)
                                                                                                            w))
                                                                                                        ((fderiv ℝ φ y₀)
                                                                                                          w)) →
                                                                                              motive ⋯) →
                                                          (t :
                                                              SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData
                                                                φ V y₀ k₀ γ I l f u J) →
                                                            motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.recOn`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {φ : F₂ → E} →
                                    {V : Set F₂} →
                                      {y₀ : F₂} →
                                        {k₀ : E} →
                                          {γ : ℝ → X} →
                                            {I : Set ℝ} →
                                              {l : ℝ → E} →
                                                {f : Fin 2 → ℝ → E} →
                                                  {u : Fin 2 → F₂} →
                                                    {J : Fin 2 → ℝ → E} →
                                                      {motive :
                                                          SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ V
                                                              y₀ k₀ γ I l f u J →
                                                            Sort u} →
                                                        (t :
                                                            SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ
                                                              V y₀ k₀ γ I l f u J) →
                                                          ((isOpen_V : IsOpen V) →
                                                              (smooth : ContDiffOn ℝ (↑⊤) φ V) →
                                                                (mem : y₀ ∈ V) →
                                                                  (geod : S.IsSpacetimeGeodesic γ I) →
                                                                    (zero_mem : 0 ∈ I) →
                                                                      (src : γ 0 ∈ e.source) →
                                                                        (pos : ↑e (γ 0) = φ y₀) →
                                                                          (vel0 :
                                                                              SingularityLab.Geometry.rep e γ
                                                                                  (SingularityLab.Geometry.vel γ) 0 =
                                                                                k₀) →
                                                                            (frame : S.IsNullFrameAlong γ l f I) →
                                                                              (init :
                                                                                  ∀ (j : Fin 2),
                                                                                    SingularityLab.Geometry.rep e γ
                                                                                        (f j) 0 =
                                                                                      (fderiv ℝ φ y₀) (u j)) →
                                                                                (orth :
                                                                                    ∀ (i j : Fin 2),
                                                                                      (((S.metric e he).g (φ y₀))
                                                                                            ((fderiv ℝ φ y₀) (u i)))
                                                                                          ((fderiv ℝ φ y₀) (u j)) =
                                                                                        if i = j then 1 else 0) →
                                                                                  (jac :
                                                                                      ∀ (j : Fin 2),
                                                                                        S.IsJacobiAlong γ (J j) I) →
                                                                                    (jac0 :
                                                                                        ∀ (j : Fin 2),
                                                                                          SingularityLab.Geometry.rep e
                                                                                              γ (J j) 0 =
                                                                                            (fderiv ℝ φ y₀) (u j)) →
                                                                                      (jacD :
                                                                                          ∀ (i j : Fin 2),
                                                                                            S.gA γ (f i)
                                                                                                (S.covDA γ (J j)) 0 =
                                                                                              -S.secondFFv φ y₀ k₀ (u j)
                                                                                                  (u i)) →
                                                                                        (jacDk :
                                                                                            ∀ (j : Fin 2),
                                                                                              S.gA γ
                                                                                                  (SingularityLab.Geometry.vel
                                                                                                    γ)
                                                                                                  (S.covDA γ (J j)) 0 =
                                                                                                0) →
                                                                                          (normal :
                                                                                              ∀ (w : F₂),
                                                                                                (((S.metric e he).g
                                                                                                        (φ y₀))
                                                                                                      k₀)
                                                                                                    ((fderiv ℝ φ y₀)
                                                                                                      w) =
                                                                                                  0) →
                                                                                            (null :
                                                                                                (((S.metric e he).g
                                                                                                        (φ y₀))
                                                                                                      k₀)
                                                                                                    k₀ =
                                                                                                  0) →
                                                                                              (spacelike :
                                                                                                  ∀ (w : F₂),
                                                                                                    w ≠ 0 →
                                                                                                      0 <
                                                                                                        (((S.metric e
                                                                                                                  he).g
                                                                                                              (φ y₀))
                                                                                                            ((fderiv ℝ φ
                                                                                                                y₀)
                                                                                                              w))
                                                                                                          ((fderiv ℝ φ
                                                                                                              y₀)
                                                                                                            w)) →
                                                                                                motive ⋯) →
                                                            motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.noConfusion`

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {inst_2 : FiniteDimensional ℝ E} →
          {X : Type u_2} →
            {inst_3 : TopologicalSpace X} →
              {inst_4 : ChartedSpace E X} →
                {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                  {inst_6 : T2Space X} →
                    {inst_7 : SecondCountableTopology X} →
                      {inst_8 : Fact (Module.finrank ℝ E = 4)} →
                        {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                          {Sg : Set X} →
                            {F : Type u_4} →
                              {inst_9 : NormedAddCommGroup F} →
                                {inst_10 : NormedSpace ℝ F} →
                                  {t : S.SpacelikePatch Sg F} →
                                    {E' : Type u_1} →
                                      {inst' : NormedAddCommGroup E'} →
                                        {inst'_1 : NormedSpace ℝ E'} →
                                          {inst'_2 : FiniteDimensional ℝ E'} →
                                            {X' : Type u_2} →
                                              {inst'_3 : TopologicalSpace X'} →
                                                {inst'_4 : ChartedSpace E' X'} →
                                                  {inst'_5 :
                                                      HasGroupoid X'
                                                        (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                                    {inst'_6 : T2Space X'} →
                                                      {inst'_7 : SecondCountableTopology X'} →
                                                        {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                          {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                            {Sg' : Set X'} →
                                                              {F' : Type u_4} →
                                                                {inst'_9 : NormedAddCommGroup F'} →
                                                                  {inst'_10 : NormedSpace ℝ F'} →
                                                                    {t' : S'.SpacelikePatch Sg' F'} →
                                                                      E = E' →
                                                                        inst ≍ inst' →
                                                                          inst_1 ≍ inst'_1 →
                                                                            inst_2 ≍ inst'_2 →
                                                                              X = X' →
                                                                                inst_3 ≍ inst'_3 →
                                                                                  inst_4 ≍ inst'_4 →
                                                                                    inst_5 ≍ inst'_5 →
                                                                                      inst_6 ≍ inst'_6 →
                                                                                        inst_7 ≍ inst'_7 →
                                                                                          inst_8 ≍ inst'_8 →
                                                                                            S ≍ S' →
                                                                                              Sg ≍ Sg' →
                                                                                                F = F' →
                                                                                                  inst_9 ≍ inst'_9 →
                                                                                                    inst_10 ≍ inst'_10 →
                                                                                                      t ≍ t' →
                                                                                                        SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.noConfusionType
                                                                                                          P t t'
```

## 3. 审计日志尾段原文（按模块归属的依赖检查 `[dep]`/`[dep-cmp]`/`SG-DEP`/`SG-DEP-PRIVATE`；SG-11R 结果的 `#print axioms`；SG-11R 四个新模块的谓词与其绑定定义的完整 `#print`；主根、曲面退出与矩阵层主引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text

```

