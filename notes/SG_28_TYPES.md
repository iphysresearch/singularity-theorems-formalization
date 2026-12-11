# SG-28 完整类型附录（自动生成自 `logs/sg28_run2/audit.log`）

审计结论行：

- `SG-ELISIONS: 201 public constants with ⋯ in the default print: 194 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 282 SingularityLab modules in the import closure, 7518 constants checked (5678 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-28 modules 97 constants across 13 modules; 27 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 35, all on the reuse list; Lorentz/LeviCivita algebra constants: 71); 27 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (0 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 15 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 36 positive calls`
- `SG-REG-INPUT PASS: 6 general SG-28 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 76 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders`
- `SG-AUDIT-LOCAL PASS: 28 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-28 新增 13 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.SG28Spec`（8 项）

#### `SingularityLab.Geometry.SG28Spec.SpliceProps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop
```

#### `SingularityLab.Geometry.SG28Spec.splice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {X : Type u_2} → (ℝ → X) → (ℝ → X) → ℝ → ℝ → X
```

#### `SingularityLab.Geometry.SG28Spec.shift`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {X : Type u_2} → (ℝ → X) → ℝ → X
```

#### `SingularityLab.Geometry.SG28Spec.CornerStrictProps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop
```

#### `SingularityLab.Geometry.SG28Spec.CornerEqualityProps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop
```

#### `SingularityLab.Geometry.SG28Spec.RadialChainProps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop
```

#### `SingularityLab.Geometry.SG28Spec.LocalCornerComparison`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop
```

#### `SingularityLab.Geometry.SG28Spec.CornerShrinkProps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop
```

### 模块 `SingularityLab.Geometry.SG28CtlSpec`（7 项）

#### `SingularityLab.Geometry.SG28Spec.nullA`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG28Spec.nullChain`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG28Spec.ControlSHNullCorner`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG28Spec.nullB`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

### 模块 `SingularityLab.Geometry.SG28Splice`（4 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_gt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {σ₀ σ₁ : ℝ → X} {m t : ℝ},
  m < t → SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m t = σ₁ t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.splice_join`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {σ₀ σ₁ : ℝ → X} {m : ℝ},
  σ₀ m = σ₁ m →
    SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m m = σ₀ m ∧ SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m m = σ₁ m
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG28Spec.SpliceProps S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {σ₀ σ₁ : ℝ → X} {m t : ℝ},
  t ≤ m → SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m t = σ₀ t
```

### 模块 `SingularityLab.Geometry.SG28Sat`（10 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.parallel_of_discQ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
        SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
          SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
            ∀ {x : E},
              x ∈ Metric.ball x₀ r →
                ∀ {η : ℝ → E} {t : ℝ},
                  η t ∈ Metric.ball x₀ r →
                    S.coneC e he x (Φ x (η t)) →
                      S.coneC e he (η t) (deriv η t) →
                        SingularityLab.Geometry.LorentzSpacetimeC2.discQ x η t = 0 →
                          ∃ c, 0 < c ∧ deriv η t = c • (fderiv ℝ (S.expRead e x) (Φ x (η t))) (Φ x (η t))
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.discQ_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
        SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
          SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
            ∀ {x : E},
              x ∈ Metric.ball x₀ r →
                ∀ {η : ℝ → E} {t : ℝ},
                  η t ∈ Metric.ball x₀ r →
                    S.coneT e he x (Φ x (η t)) →
                      S.coneC0 e he (η t) (deriv η t) →
                        -(2 *
                                    (((S.metric e he).g (η t)) (deriv η t))
                                      ((fderiv ℝ (S.expRead e x) (Φ x (η t))) (Φ x (η t)))) /
                                (2 * √(-(((S.metric e he).g x) (Φ x (η t))) (Φ x (η t)))) -
                              S.chartSpeedC2 e he η t =
                            0 →
                          SingularityLab.Geometry.LorentzSpacetimeC2.discQ x η t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_logQ'`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
    ∀ {x : E},
      x ∈ Metric.ball x₀ r →
        ∀ {η : ℝ → E} {t : ℝ},
          η t ∈ Metric.ball x₀ r →
            ContDiffAt ℝ 1 η t → ContinuousAt (fun s => (((S.metric e he).g x) (Φ x (η s))) (Φ x (η s))) t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.discQ_zero_of_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
        SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
          SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
            ∀ {x : E},
              x ∈ Metric.ball x₀ r →
                ∀ {η : ℝ → E} {c d : ℝ},
                  c < d →
                    (∀ t ∈ Set.Icc c d, ContDiffAt ℝ 1 η t) →
                      (∀ t ∈ Set.Icc c d, η t ∈ Metric.ball x₀ r) →
                        (∀ t ∈ Set.Icc c d, S.coneC0 e he (η t) (deriv η t)) →
                          (∀ t ∈ Set.Ioc c d, S.coneT e he x (Φ x (η t))) →
                            ∫ (t : ℝ) in c..d, S.chartSpeedC2 e he η t =
                                √(-(((S.metric e he).g x) (Φ x (η d))) (Φ x (η d))) -
                                  √(-(((S.metric e he).g x) (Φ x (η c))) (Φ x (η c))) →
                              ∀ t ∈ Set.Ioo c d, SingularityLab.Geometry.LorentzSpacetimeC2.discQ x η t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.discQ.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {Φ : E → E → E} (x : E) (η : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetimeC2.discQ x η t =
    (((S.metric e he).g (η t)) ((fderiv ℝ (S.expRead e x) (Φ x (η t))) (Φ x (η t)))) (deriv η t) ^ 2 -
      (((S.metric e he).g x) (Φ x (η t))) (Φ x (η t)) * (((S.metric e he).g (η t)) (deriv η t)) (deriv η t)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_expReadRadial`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {x₀ : E} {ρ κ : ℝ},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    ∀ {x : E}, x ∈ Metric.ball x₀ ρ → ContinuousOn (fun w => (fderiv ℝ (S.expRead e x) w) w) (Metric.ball 0 ρ)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_logSpeed`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ : ℝ},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    ∀ {η : ℝ → E} {t : ℝ}, η t ∈ Metric.ball x₀ ρ → ContDiffAt ℝ 1 η t → ContinuousAt (S.chartSpeedC2 e he η) t
```

#### `SingularityLab.Geometry.eq_smul_of_reverse_cs_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E},
      (b T) T < 0 →
        ∀ {P v : E},
          (b P) P ≤ 0 →
            P ≠ 0 →
              (b v) v ≤ 0 →
                v ≠ 0 →
                  (b T) P < 0 → (b T) v < 0 → (b P) v ≤ 0 → (b P) P * (b v) v = (b P) v ^ 2 → ∃ c, 0 < c ∧ v = c • P
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.discQ`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} →
                      {e : OpenPartialHomeomorph X E} → {he : e ∈ atlas E X} → {Φ : E → E → E} → E → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_discQ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
      ∀ {x : E},
        x ∈ Metric.ball x₀ r →
          ∀ {η : ℝ → E} {t : ℝ},
            η t ∈ Metric.ball x₀ r →
              ContDiffAt ℝ 1 η t → ContinuousAt (SingularityLab.Geometry.LorentzSpacetimeC2.discQ x η) t
```

### 模块 `SingularityLab.Geometry.SG28Corner`（2 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.eq_start_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpZeroProps S e x₀ ρ →
        SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
          SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
            SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
              ∀ {T₀ : E},
                (∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀) →
                  ∀ {x : E},
                    x ∈ Metric.ball x₀ r →
                      ∀ {η : ℝ → E} {a b : ℝ},
                        a < b →
                          (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
                            (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ r) →
                              (∀ t ∈ Set.Icc a b, S.coneC0 e he (η t) (deriv η t)) →
                                S.coneC0 e he x (Φ x (η a)) →
                                  ∫ (t : ℝ) in a..b, S.chartSpeedC2 e he η t =
                                      √(-(((S.metric e he).g x) (Φ x (η b))) (Φ x (η b))) -
                                        √(-(((S.metric e he).g x) (Φ x (η a))) (Φ x (η a))) →
                                    Φ x (η a) ≠ 0 →
                                      deriv η a ≠ 0 →
                                        ∃ c, 0 < c ∧ deriv η a = c • (fderiv ℝ (S.expRead e x) (Φ x (η a))) (Φ x (η a))
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.eq_end_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpZeroProps S e x₀ ρ →
        SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
          SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
            SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
              ∀ {T₀ : E},
                (∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀) →
                  ∀ {x : E},
                    x ∈ Metric.ball x₀ r →
                      ∀ {η : ℝ → E} {a b : ℝ},
                        a < b →
                          (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
                            (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ r) →
                              (∀ t ∈ Set.Icc a b, S.coneC0 e he (η t) (deriv η t)) →
                                S.coneC0 e he x (Φ x (η a)) →
                                  ∫ (t : ℝ) in a..b, S.chartSpeedC2 e he η t =
                                      √(-(((S.metric e he).g x) (Φ x (η b))) (Φ x (η b))) -
                                        √(-(((S.metric e he).g x) (Φ x (η a))) (Φ x (η a))) →
                                    Φ x (η b) ≠ 0 →
                                      deriv η b ≠ 0 →
                                        ∃ c, 0 < c ∧ deriv η b = c • (fderiv ℝ (S.expRead e x) (Φ x (η b))) (Φ x (η b))
```

### 模块 `SingularityLab.Geometry.SG28Strict`（5 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.corner_saturation`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  {ρ κ r : ℝ} {Φ : E → E → E},
  SingularityLab.Geometry.SG26Spec.ExpDomainProps S e x₀ ρ κ →
    0 < κ →
      SingularityLab.Geometry.SG26Spec.ExpZeroProps S e x₀ ρ →
        SingularityLab.Geometry.SG26Spec.ExpLogProps S e x₀ ρ r Φ →
          SingularityLab.Geometry.SG26Spec.ExpRadialProps S e x₀ ρ →
            SingularityLab.Geometry.SG26Spec.ExpGaussProps S e he x₀ ρ κ →
              ∀ {T₀ : E},
                (∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀) →
                  SingularityLab.Geometry.SG27Spec.PWCausalCompareProps S e he x₀ r Φ →
                    ∀ {σ₀ σ₁ : ℝ → X} {a m b : ℝ},
                      a < m →
                        m < b →
                          S.CCPiece σ₀ a m →
                            S.CCPiece σ₁ m b →
                              σ₀ m = σ₁ m →
                                (∀ t ∈ Set.Icc a m, σ₀ t ∈ SingularityLab.Geometry.chartBallSet e x₀ r) →
                                  (∀ t ∈ Set.Icc m b, σ₁ t ∈ SingularityLab.Geometry.chartBallSet e x₀ r) →
                                    σ₀ a ≠ σ₀ m →
                                      S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b =
                                          S.logRho e he Φ (σ₀ a) (σ₁ b) →
                                        ∃ c,
                                          0 < c ∧
                                            SingularityLab.Geometry.vel σ₁ m = c • SingularityLab.Geometry.vel σ₀ m
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.cornerEqualityProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {ρ κ : ℝ}
  {Φ : E → E → E} {p : X} {ro ri : ℝ},
  SingularityLab.Geometry.SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ →
    SingularityLab.Geometry.SG27Spec.PWCausalCompareProps S e he (↑e p) ro Φ →
      SingularityLab.Geometry.SG28Spec.CornerEqualityProps S e he (↑e p) ro ri Φ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {ρ κ : ℝ}
  {Φ : E → E → E} {p : X} {ro ri : ℝ},
  SingularityLab.Geometry.SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ →
    SingularityLab.Geometry.SG27Spec.PWCausalCompareProps S e he (↑e p) ro Φ →
      SingularityLab.Geometry.SG27Spec.RadialMaxProps S e he (↑e p) ro ri Φ →
        SingularityLab.Geometry.SG28Spec.CornerStrictProps S e he (↑e p) ro ri Φ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTime_chartSpeed`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {σ : ℝ → X}
  {a b : ℝ},
  S.CCPiece σ a b →
    e ∈ atlas E X →
      (∀ t ∈ Set.Icc a b, σ t ∈ e.source) →
        S.properTimeC2 σ a b = ∫ (t : ℝ) in a..b, S.chartSpeedC2 e he (fun s => ↑e (σ s)) t
```

#### `SingularityLab.Geometry.logVec.eq_1`

theorem；公理 []；省略 `none`

```lean
  ∀ {E : Type u_1} {X : Type u_2} (e : X → E) (Φ : E → E → E) (x y : X),
  SingularityLab.Geometry.logVec e Φ x y = Φ (e x) (e y)
```

### 模块 `SingularityLab.Geometry.SG28Radial`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.vel_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (r : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.vel (SingularityLab.Geometry.SG28Spec.shift r) t = SingularityLab.Geometry.vel r (t - 1)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTime_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {r : ℝ → X} {a b : ℝ},
  S.properTimeC2 (SingularityLab.Geometry.SG28Spec.shift r) (a + 1) (b + 1) = S.properTimeC2 r a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {ρ κ : ℝ}
  {Φ : E → E → E} {p : X} {ro ri : ℝ},
  SingularityLab.Geometry.SG27Spec.LocalCausalDataProps S e he p ρ κ ro ri Φ →
    SingularityLab.Geometry.SG27Spec.PWCausalCompareProps S e he (↑e p) ro Φ →
      SingularityLab.Geometry.SG27Spec.RadialMaxProps S e he (↑e p) ro ri Φ →
        SingularityLab.Geometry.SG28Spec.RadialChainProps S e he (↑e p) ro ri Φ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.gA_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} (r : ℝ → X) (t : ℝ),
  S.gA (SingularityLab.Geometry.SG28Spec.shift r)
      (SingularityLab.Geometry.vel (SingularityLab.Geometry.SG28Spec.shift r))
      (SingularityLab.Geometry.vel (SingularityLab.Geometry.SG28Spec.shift r)) t =
    S.gA r (SingularityLab.Geometry.vel r) (SingularityLab.Geometry.vel r) (t - 1)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.ccPiece_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {r : ℝ → X} {a b : ℝ},
  S.CCPiece r a b → S.CCPiece (SingularityLab.Geometry.SG28Spec.shift r) (a + 1) (b + 1)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.shift_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] (r : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.SG28Spec.shift r t = r (t - 1)
```

### 模块 `SingularityLab.Geometry.SG28Shrink`（1 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.shrinkProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG28Spec.CornerShrinkProps S
```

### 模块 `SingularityLab.Geometry.SG28Root`（1 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG28Spec.LocalCornerComparison S
```

### 模块 `SingularityLab.Geometry.SG28CtlHalf`（9 项）

#### `SingularityLab.Geometry.HalfSpace.norm_smul_wzm_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a : ℝ}, 0 ≤ a → ‖a • (SingularityLab.Geometry.StrictC2.ev 0 - SingularityLab.Geometry.StrictC2.ev 2)‖ ≤ a
```

#### `SingularityLab.Geometry.SG28Spec.nullB.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀
  (Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4)
  (lam : ℝ),
  SingularityLab.Geometry.SG28Spec.nullB Φ lam =
    SingularityLab.Geometry.SG28Spec.shift
      (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
        (SingularityLab.Geometry.SG27Spec.qNH lam) (SingularityLab.Geometry.SG27Spec.qTH (2 * lam)))
```

#### `SingularityLab.Geometry.HalfSpace.vel_radial_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀
  {Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4}
  {x y : SingularityLab.Geometry.HalfSpace.HX} {p q : SingularityLab.Geometry.StrictC2.E4},
  ↑SingularityLab.Geometry.HalfSpace.chart x = p →
    ↑SingularityLab.Geometry.HalfSpace.chart y = q →
      p 1 < 1 →
        q 1 = 0 →
          Φ p q 1 = 0 →
            ∀ {t : ℝ},
              t ∈ Set.Ioo (-1) 2 →
                SingularityLab.Geometry.vel
                    (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ x y) t =
                  Φ p q
```

#### `SingularityLab.Geometry.HalfSpace.log_flat`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {ρ κ ro ri : ℝ}
  {Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4},
  SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
      SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
      (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ →
    ∀ {p q : SingularityLab.Geometry.StrictC2.E4}, p 1 = 0 → q 1 = 0 → ‖p‖ < ro → ‖q‖ < ro → ‖q - p‖ < ρ → Φ p q = q - p
```

#### `SingularityLab.Geometry.HalfSpace.chart_expCurve_flat`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {x v : SingularityLab.Geometry.StrictC2.E4},
  x 1 < 1 →
    v 1 = 0 →
      ∀ {t : ℝ},
        t ∈ Set.Ioo (-1) 2 →
          ↑SingularityLab.Geometry.HalfSpace.chart
              (SingularityLab.Geometry.HalfSpace.SH.expCurve SingularityLab.Geometry.HalfSpace.chart x v t) =
            x + t • v
```

#### `SingularityLab.Geometry.HalfSpace.controlSHNullCorner`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG28Spec.ControlSHNullCorner
```

#### `SingularityLab.Geometry.HalfSpace.expRead_flat_gen`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {x v : SingularityLab.Geometry.StrictC2.E4},
  x 1 < 1 → v 1 = 0 → SingularityLab.Geometry.HalfSpace.SH.expRead SingularityLab.Geometry.HalfSpace.chart x v = x + v
```

#### `SingularityLab.Geometry.HalfSpace.norm_smul_wz_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a : ℝ}, 0 ≤ a → ‖a • (SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2)‖ ≤ a
```

#### `SingularityLab.Geometry.HalfSpace.norm_smul_ev0_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a : ℝ}, 0 ≤ a → ‖a • SingularityLab.Geometry.StrictC2.ev 0‖ ≤ a
```

### 模块 `SingularityLab.Geometry.SG28CtlHalf2`（3 项）

#### `SingularityLab.Geometry.HalfSpace.chart_sigH1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam t : ℝ),
  ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.SG27Spec.sigH1 lam t) =
    t • SingularityLab.Geometry.StrictC2.ev 0 + ((lam - t) / 2) • SingularityLab.Geometry.StrictC2.ev 2
```

#### `SingularityLab.Geometry.HalfSpace.chart_sigH0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.SG27Spec.sigH0 t) =
    t • (SingularityLab.Geometry.StrictC2.ev 0 + (1 / 2) • SingularityLab.Geometry.StrictC2.ev 2)
```

#### `SingularityLab.Geometry.HalfSpace.controlSHTimelikeCorner`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner
```

### 模块 `SingularityLab.Geometry.SG28CtlHalf3`（1 项）

#### `SingularityLab.Geometry.HalfSpace.controlSHProportionalEquality`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality
```

### 模块 `SingularityLab.Geometry.SG28CtlTwo`（15 项）

#### `SingularityLab.Geometry.TwoChart.vel_sigT1_half`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    SingularityLab.Geometry.vel (SingularityLab.Geometry.SG27Spec.sigT1 lam) (lam / 2) =
      SingularityLab.Geometry.StrictC2.ev 0 + (lam - 1 / 4) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.chartAt_sigT0_half`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2)) =
      SingularityLab.Geometry.TwoChart.ePlus
```

#### `SingularityLab.Geometry.TwoChart.ePlus_sigT0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT0 s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + (s / 4 + s ^ 2) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.ePlus_sigT1_split`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT1 lam s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + ((lam - s) / 4) • SingularityLab.Geometry.StrictC2.ev 1 +
      s ^ 2 • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.ePlus_sigT0_split`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT0 s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + (s / 4) • SingularityLab.Geometry.StrictC2.ev 1 +
      s ^ 2 • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.eMinus_sigT1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT1 lam s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + ((lam - s) / 4) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.controlTwoChartStrict`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict
```

#### `SingularityLab.Geometry.TwoChart.vel_sigT0_half`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    SingularityLab.Geometry.vel SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2) =
      SingularityLab.Geometry.StrictC2.ev 0 + (1 / 4 + lam) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.eMinus_sigT0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT0 s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + (s / 4) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.chartAt_sigT1_half`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.SG27Spec.sigT1 lam (lam / 2)) =
      SingularityLab.Geometry.TwoChart.ePlus
```

#### `SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam : ℝ),
  deriv (fun s => ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT0 s)) (lam / 2) =
    SingularityLab.Geometry.StrictC2.ev 0 + (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.H_sigT0_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.TwoChart.H (SingularityLab.Geometry.SG27Spec.sigT0 t) 0 = t
```

#### `SingularityLab.Geometry.TwoChart.H_sigT1_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam t : ℝ), SingularityLab.Geometry.TwoChart.H (SingularityLab.Geometry.SG27Spec.sigT1 lam t) 0 = t
```

#### `SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam : ℝ),
  deriv (fun s => ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT1 lam s)) (lam / 2) =
    SingularityLab.Geometry.StrictC2.ev 0 - (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.ePlus_sigT1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (lam s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT1 lam s) =
    s • SingularityLab.Geometry.StrictC2.ev 0 + ((lam - s) / 4 + s ^ 2) • SingularityLab.Geometry.StrictC2.ev 1
```

## 2. 全库默认打印中的 `⋯` 逐项分类（201 个公开常量）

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
| `SingularityLab.Geometry.PointConeVariation` | `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.PointConeVariation` | `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.PointConeVariation` | `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.FlrwCausal` | `SingularityLab.Geometry.Flrw.no_complete_future_null_geodesic.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.FlrwCausal` | `SingularityLab.Geometry.Flrw.no_complete_future_timelike_geodesic.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.FlrwTrapped` | `SingularityLab.Geometry.Flrw.patch_exists_orthonormal` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.FlrwTrapped` | `SingularityLab.Geometry.Flrw.normal_trace` | `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0` |
| `SingularityLab.Geometry.FlrwTrapped` | `SingularityLab.Geometry.Flrw.quarter_bad` | `default=5 deepTermTruncation=no proofArgs=5 fullPrint=0` |
| `SingularityLab.Geometry.FlrwTrapped` | `SingularityLab.Geometry.Flrw.future_null_normal_trace` | `default=5 deepTermTruncation=no proofArgs=5 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwCurvature` | `SingularityLab.Geometry.CosmicFlrw.metric.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwRigidity` | `SingularityLab.Geometry.CosmicFlrw.spacetime.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.exp_not_TPA` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.one_line` | `default=6 deepTermTruncation=no proofArgs=6 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.exp_ricA_line` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.one_not_causalGeneric` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.one_new` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.CosmicFlrwControls` | `SingularityLab.Geometry.CosmicFlrw.exp_not_TPA_via_iff` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyConditions` | `SingularityLab.Geometry.TypeI.IsFrame.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyConditions` | `SingularityLab.Geometry.TypeI.IsFrame.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyConditions` | `SingularityLab.Geometry.TypeI.IsFrame.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyConditions` | `SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.noConfusion` | `default=1 deepTermTruncation=yes proofArgsInDeepPrint=0 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControlData` | `SingularityLab.Geometry.StressTensorField.mk.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_EFE` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_line_ricci` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_not_lambdaThreshold` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_ricci_eq` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_zero_energy` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_not_ricciConvergence` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.TypeI.minkowski_future_e0` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_scalar` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.CosmicFlrw.exp_ricciForm` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.EnergyControls` | `SingularityLab.Geometry.minkowski_trace_crosscheck` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Defs` | `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Defs` | `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Defs` | `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2TwoChartDefs` | `SingularityLab.Geometry.TwoChart.physChart.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Spacetime` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.eqOn.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Spacetime` | `SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic.match_1_3` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Spacetime` | `SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic.match_1_5` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Spacetime` | `SingularityLab.Geometry.LorentzSpacetimeC2.geodesic_chart_pair` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2Spacetime` | `SingularityLab.Geometry.LorentzSpacetimeC2.exists_maximal_spacetimeGeodesic.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2SpacetimeBridge` | `SingularityLab.Geometry.LorentzSpacetimeC2.metric.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2AlongDefs` | `SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Along` | `SingularityLab.Geometry.LorentzSpacetimeC2.metric.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2Along` | `SingularityLab.Geometry.LorentzSpacetimeC2.met.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2FlowDefs` | `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2FlowDefs` | `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2FlowDefs` | `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Analysis.C1FlowVar` | `SingularityLab.Analysis.LocalFlowData.rec` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Analysis.C1FlowVar` | `SingularityLab.Analysis.LocalFlowData.casesOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Analysis.C1FlowVar` | `SingularityLab.Analysis.LocalFlowData.recOn` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2HalfDefs` | `SingularityLab.Geometry.HalfSpace.mk_coord` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2HalfDefs` | `SingularityLab.Geometry.HalfSpace.chart_target.match_1_2` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2RadialTime` | `SingularityLab.Geometry.LorentzSpacetimeC2.timeVecC2.eq_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2RadialTime` | `SingularityLab.Geometry.LorentzSpacetimeC2.timeField.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2RadialCtlHalf` | `SingularityLab.Geometry.HalfSpace.lineH.congr_simp` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2RadialCtlHalf` | `SingularityLab.Geometry.HalfSpace.radialVar_H` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2ConjCtlPW` | `SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2ConjCtlHalf` | `SingularityLab.Geometry.negativeFlatNoConjugate.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2NullCtlHalf` | `SingularityLab.Geometry.negativeFlatNullNoConnection.match_1_1` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.recOn` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.below.piece` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.below.casesOn` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.below.rec` | `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.rec` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.below.trans` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalDefs` | `SingularityLab.Geometry.PWC2.casesOn` | `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalPiece` | `SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalPiece` | `SingularityLab.Geometry.LorentzSpacetimeC2.coneT.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalPiece` | `SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalMain` | `SingularityLab.Geometry.LorentzSpacetimeC2.logQ.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |
| `SingularityLab.Geometry.C2CausalCtlHalf` | `SingularityLab.Geometry.LorentzSpacetimeC2.logRho.congr_simp` | `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0` |

### 默认打印有深层截断的 7 个常量的深层完整打印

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

#### `SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.noConfusion`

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
                          {T : SingularityLab.Geometry.StressTensorField X} →
                            {e : OpenPartialHomeomorph X E} →
                              {he : e ∈ atlas E X} →
                                {y : E} →
                                  {t : S.TypeIFrame T e he y} →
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
                                                            {T' : SingularityLab.Geometry.StressTensorField X'} →
                                                              {e' : OpenPartialHomeomorph X' E'} →
                                                                {he' : e' ∈ atlas E' X'} →
                                                                  {y' : E'} →
                                                                    {t' : S'.TypeIFrame T' e' he' y'} →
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
                                                                                              T ≍ T' →
                                                                                                e ≍ e' →
                                                                                                  he ≍ he' →
                                                                                                    y ≍ y' →
                                                                                                      t ≍ t' →
                                                                                                        SingularityLab.Geometry.LorentzSpacetime.TypeIFrame.noConfusionType
                                                                                                          P t t'
```

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-28 名称不含撇号的全部 68 个声明的 `#print axioms`（名称含撇号的 1 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-28 的纯构造与透明具名块（`splice`、`shift`、`SpliceProps`、`CornerStrictProps`、`CornerEqualityProps`、`RadialChainProps`、`CornerShrinkProps`、`LocalCornerComparison`，控制输入 `nullA`/`nullB`/`nullChain` 与四个控制目标）的深层 `#print`；角点主根 `localCornerComparison`、splice 块、§4 严格/等号块、§6 两径向链、§6a 缩段根、饱和与判别式桥、端点/起端平行、平移引理，以及 §7.1/§7.2/§7.3 控制与关键控制引理的 `pp.all` 类型）

该段共 24 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.SG28Splice declares 4 constants
[dep-mod] SingularityLab.Geometry.SG28Sat declares 20 constants
[dep-mod] SingularityLab.Geometry.SG28Corner declares 2 constants
[dep-mod] SingularityLab.Geometry.SG28Strict declares 5 constants
[dep-mod] SingularityLab.Geometry.SG28Radial declares 6 constants
[dep-mod] SingularityLab.Geometry.SG28Shrink declares 1 constants
[dep-mod] SingularityLab.Geometry.SG28Root declares 1 constants
[dep-mod] SingularityLab.Geometry.SG28CtlHalf declares 10 constants
[dep-mod] SingularityLab.Geometry.SG28CtlHalf2 declares 3 constants
[dep-mod] SingularityLab.Geometry.SG28CtlHalf3 declares 1 constants
[dep-mod] SingularityLab.Geometry.SG28CtlTwo declares 17 constants
[dep-mod] SingularityLab.Geometry.SG28Spec declares 9 constants
[dep-mod] SingularityLab.Geometry.SG28CtlSpec declares 18 constants
[dep-reuse] frozen metric-independent tools reached by the core: [SingularityLab.Geometry.trD,
 SingularityLab.Geometry.curveDiffAt_of_chart,
 SingularityLab.Geometry.rep_eventuallyEq,
 SingularityLab.Geometry.differentiableAt_chart,
 SingularityLab.Geometry.CurveDiffAt,
 SingularityLab.Geometry.mem_transition_source._simp_1_1,
 SingularityLab.Geometry.trD_injective,
 SingularityLab.Geometry.transition_contDiffAt,
 SingularityLab.Geometry.transition_apply_chart,
 SingularityLab.Geometry.vel_congr,
 SingularityLab.Geometry.rep,
 SingularityLab.Geometry.subset_of_open_closed.match_1_1,
 SingularityLab.Geometry.mem_transition_source,
 SingularityLab.Geometry.transition,
 SingularityLab.Geometry.subset_of_open_closed,
 SingularityLab.Geometry.eventually_mem_source,
 SingularityLab.Geometry.chart_curve_eventuallyEq,
 SingularityLab.Geometry.deriv_chart,
 SingularityLab.Geometry.rep_chartAt,
 SingularityLab.Geometry.transition.eq_1,
 SingularityLab.Geometry.rep_congr,
 SingularityLab.Geometry.vel,
 SingularityLab.Geometry.transition_comp_eventuallyEq,
 SingularityLab.Geometry.transition_isInvertible,
 SingularityLab.Geometry.transition_comp_eventuallyEq._simp_1_1,
 SingularityLab.Geometry.trD_comp,
 SingularityLab.Geometry.trD_inv,
 SingularityLab.Geometry.hasDerivAt_chart,
 SingularityLab.Geometry.trD_self,
 SingularityLab.Geometry.isPreconnected_inter_real,
 SingularityLab.Geometry.differentiableAt_rep,
 SingularityLab.Geometry.transition_apply,
 SingularityLab.Geometry.differentiableAt_fderiv_transition,
 SingularityLab.Geometry.transition_contDiffOn,
 SingularityLab.Geometry.mem_transition_source._simp_1_2]
[dep-frozen] Lorentz/LeviCivita constants reached by the core: [SingularityLab.Geometry.rot3L._proof_35,
 SingularityLab.Geometry.rot3L._proof_28,
 SingularityLab.Geometry.IsLorentzian.isInvertible,
 SingularityLab.Geometry.rot3L._proof_34,
 SingularityLab.Geometry.rot3L._proof_37,
 SingularityLab.Geometry.rot3L._proof_25,
 SingularityLab.Geometry.koszulL._proof_6,
 SingularityLab.Geometry.rot3L,
 SingularityLab.Geometry.rot3L._proof_27,
 SingularityLab.Geometry.IsLorentzian.pos_of_perp_timelike,
 SingularityLab.Geometry.rot3L._proof_11,
 SingularityLab.Geometry.rot3L._proof_13,
 SingularityLab.Geometry.koszulL,
 SingularityLab.Geometry.rot3L._proof_31,
 SingularityLab.Geometry.rot3L._proof_7,
 SingularityLab.Geometry.IsLorentzian.injective,
 SingularityLab.Geometry.rot3L._proof_20,
 SingularityLab.Geometry.rot3L._proof_14,
 SingularityLab.Geometry.rot3L._proof_23,
 SingularityLab.Geometry.rot3L._proof_18,
 SingularityLab.Geometry.fderiv_apply₂,
 SingularityLab.Geometry.koszulL._proof_1,
 SingularityLab.Geometry.rot3L._proof_22,
 SingularityLab.Geometry.koszulL._proof_7,
 SingularityLab.Geometry.koszulL._proof_9,
 SingularityLab.Geometry.symm_form_comb,
 SingularityLab.Geometry.rot3L._proof_33,
 SingularityLab.Geometry.rot3L._proof_9,
 SingularityLab.Geometry.IsSymmForm._proof_3,
 SingularityLab.Geometry.rot3L._proof_38,
 SingularityLab.Geometry.IsLorentzian,
 SingularityLab.Geometry.exists_comb_perp,
 SingularityLab.Geometry.rot3L._proof_4,
 SingularityLab.Geometry.koszulL._proof_5,
 SingularityLab.Geometry.koszulL._proof_3,
 SingularityLab.Geometry.rot3L._proof_6,
 SingularityLab.Geometry.rot3L._proof_30,
 SingularityLab.Geometry.rot3L._proof_1,
 SingularityLab.Geometry.koszulL._proof_4,
 SingularityLab.Geometry.hasFDerivAt_apply₂,
 SingularityLab.Geometry.IsSymmForm._proof_2,
 SingularityLab.Geometry.rot3L._proof_26,
 SingularityLab.Geometry.IsSymmForm._proof_1,
 SingularityLab.Geometry.rot3L._proof_39,
 SingularityLab.Geometry.rot3L._proof_8,
 SingularityLab.Geometry.rot3L._proof_36,
 SingularityLab.Geometry.koszulL._proof_8,
 SingularityLab.Geometry.koszulL._proof_13,
 SingularityLab.Geometry.rot3L._proof_5,
 SingularityLab.Geometry.rot3L._proof_12,
 SingularityLab.Geometry.rot3L._proof_32,
 SingularityLab.Geometry.rot3L._proof_29,
 SingularityLab.Geometry.rot3L._proof_2,
 SingularityLab.Geometry.rot3L._proof_17,
 SingularityLab.Geometry.rot3L._proof_19,
 SingularityLab.Geometry.rot3L._proof_21,
 SingularityLab.Geometry.rot3L._proof_3,
 SingularityLab.Geometry.koszulL._proof_11,
 SingularityLab.Geometry.rot3L._proof_10,
 SingularityLab.Geometry.IsLorentzian.symm,
 SingularityLab.Geometry.koszulL._proof_10,
 SingularityLab.Geometry.koszulL._proof_12,
 SingularityLab.Geometry.koszulL._proof_14,
 SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null,
 SingularityLab.Geometry.rot3L._proof_15,
 SingularityLab.Geometry.koszulL._proof_2,
 SingularityLab.Geometry.IsLorentzian.eq_zero_of_forall,
 SingularityLab.Geometry.koszulL_apply,
 SingularityLab.Geometry.IsSymmForm,
 SingularityLab.Geometry.rot3L._proof_24,
 SingularityLab.Geometry.rot3L._proof_16]
[dep-fields] LorentzSpacetimeC2 fields [metric,
 domain,
 compat,
 timeField,
 timeField_timelike,
 timeField_cont,
 timeField_compat]
SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6
SG-DEP PASS: SG-28 modules 97 constants across 13 modules; 27 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 35, all on the reuse list; Lorentz/LeviCivita algebra constants: 71); 27 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (0 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 15 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 36 positive calls
[reg-input] target SingularityLab.Geometry.SG28Spec.LocalCornerComparison (closed by SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison)
  (e : OpenPartialHomeomorph X E)  [an arbitrary chart (data)]
  (he : e ∈ atlas E X)  [membership]
  (p : X)  [data]
  (a✝ : p ∈ e.source)  [membership]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.SpliceProps: a✝² : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.SpliceProps: a✝¹ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] target SingularityLab.Geometry.SG28Spec.SpliceProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps)
  (σ₀ : ℝ → X)  [data]
  (σ₁ : ℝ → X)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁴ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝³ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝² : S.CCPiece σ₀ a m)  [data]
  (a✝¹ : S.CCPiece σ₁ m b)  [data]
  (a✝ : σ₀ m = σ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝⁹ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝⁸ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝⁶ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝⁵ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝⁴ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerStrictProps: a✝³ : SingularityLab.Geometry.chartBallSet
[reg-input] target SingularityLab.Geometry.SG28Spec.CornerStrictProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps)
  (σ₀ : ℝ → X)  [data]
  (σ₁ : ℝ → X)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝¹¹ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝¹⁰ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁹ : S.CCPiece σ₀ a m)  [data]
  (a✝⁸ : S.CCPiece σ₁ m b)  [data]
  (a✝⁷ : σ₀ m = σ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝⁶ : ∀ t ∈ Set.Icc a m, σ₀ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro)  [data]
  (a✝⁵ : ∀ t ∈ Set.Icc m b, σ₁ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro)  [data]
  (a✝⁴ : σ₀ a ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (a✝³ : σ₁ b ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (a✝² : σ₀ a ≠ σ₀ m)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝¹ : σ₁ m ≠ σ₁ b)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝ : ∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m)  [data]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝⁹ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝⁸ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝⁶ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝⁵ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝⁴ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerEqualityProps: a✝³ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed contract IF-clause of SingularityLab.Geometry.SG28Spec.CornerEqualityProps (hypothesis, never an output): a✝
[reg-input] allowed contract IF-clause of SingularityLab.Geometry.SG28Spec.CornerEqualityProps (hypothesis, never an output): a✝
[reg-input] target SingularityLab.Geometry.SG28Spec.CornerEqualityProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.cornerEqualityProps)
  (σ₀ : ℝ → X)  [data]
  (σ₁ : ℝ → X)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝¹¹ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝¹⁰ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁹ : S.CCPiece σ₀ a m)  [data]
  (a✝⁸ : S.CCPiece σ₁ m b)  [data]
  (a✝⁷ : σ₀ m = σ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝⁶ : ∀ t ∈ Set.Icc a m, σ₀ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro)  [data]
  (a✝⁵ : ∀ t ∈ Set.Icc m b, σ₁ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro)  [data]
  (a✝⁴ : σ₀ a ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (a✝³ : σ₁ b ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (a✝² : σ₀ a ≠ σ₀ m)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝¹ : σ₁ m ≠ σ₁ b)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝ : S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b = S.logRho e he Φ (σ₀ a) (σ₁ b))  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.RadialChainProps: a✝⁷ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.RadialChainProps: a✝⁶ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.RadialChainProps: a✝⁵ : SingularityLab.Geometry.chartBallSet
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.RadialChainProps: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.logRel0
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.RadialChainProps: a✝³ : SingularityLab.Geometry.LorentzSpacetimeC2.logRel0
[reg-input] allowed contract IF-clause of SingularityLab.Geometry.SG28Spec.RadialChainProps (hypothesis, never an output): a✝
[reg-input] target SingularityLab.Geometry.SG28Spec.RadialChainProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps)
  (x : X)  [data]
  (a✝⁷ : x ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (z : X)  [data]
  (a✝⁶ : z ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (y : X)  [data]
  (a✝⁵ : y ∈ SingularityLab.Geometry.chartBallSet e x₀ ri)  [membership]
  (a✝⁴ : S.logRel0 e he Φ x z)  [data]
  (a✝³ : S.logRel0 e he Φ z y)  [data]
  (a✝² : x ≠ z)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝¹ : z ≠ y)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝ : ∀ (c : ℝ),
  0 < c →
    SingularityLab.Geometry.vel (SingularityLab.Geometry.SG28Spec.shift (S.radialC e Φ z y)) 1 ≠
      c • SingularityLab.Geometry.vel (S.radialC e Φ x z) 1)  [data]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerShrinkProps: a✝³ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG28Spec.CornerShrinkProps: a✝² : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] target SingularityLab.Geometry.SG28Spec.CornerShrinkProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.shrinkProps)
  (σ₀ : ℝ → X)  [data]
  (σ₁ : ℝ → X)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (α : ℝ)  [data]
  (β : ℝ)  [data]
  (a✝⁹ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁸ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁷ : a < α)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁶ : α < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁵ : m < β)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁴ : β < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝³ : S.CCPiece σ₀ a m)  [data]
  (a✝² : S.CCPiece σ₁ m b)  [data]
  (a✝¹ : σ₀ m = σ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝ : ∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m)  [data]
[reg-input] C1Along := fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X] γ V
    I =>
  ∀ t ∈ I, ContDiffAt ℝ 1 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t
[reg-input] control SingularityLab.Geometry.HalfSpace.controlSHNullCorner :
  SingularityLab.Geometry.SG28Spec.ControlSHNullCorner
[reg-input] control SingularityLab.Geometry.HalfSpace.controlSHTimelikeCorner :
  SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner
[reg-input] control SingularityLab.Geometry.HalfSpace.controlSHProportionalEquality :
  SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality
[reg-input] control SingularityLab.Geometry.TwoChart.controlTwoChartStrict :
  SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict
SG-REG-INPUT PASS: 6 general SG-28 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 76 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders
'SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.splice_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.eq_smul_of_reverse_cs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_expReadRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_logSpeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.discQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_discQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.discQ_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.discQ_zero_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.parallel_of_discQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.eq_end_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.eq_start_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTime_chartSpeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.corner_saturation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.cornerEqualityProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.shift_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.vel_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.gA_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.ccPiece_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTime_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.shrinkProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.HalfSpace.expRead_flat_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_expCurve_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.log_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.vel_radial_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.norm_smul_wz_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.norm_smul_ev0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.norm_smul_wzm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.controlSHNullCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_sigH0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_sigH1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.controlSHTimelikeCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.controlSHProportionalEquality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.TwoChart.H_sigT0_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.H_sigT1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.ePlus_sigT0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.ePlus_sigT1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.eMinus_sigT0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.eMinus_sigT1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.chartAt_sigT0_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.chartAt_sigT1_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.ePlus_sigT0_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.ePlus_sigT1_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.vel_sigT0_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.vel_sigT1_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.controlTwoChartStrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.splice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.SpliceProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.CornerStrictProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.CornerEqualityProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.RadialChainProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.CornerShrinkProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.LocalCornerComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.nullA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.nullB' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.nullChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.ControlSHNullCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.SG28Spec.splice.{u_2} : {X : Type u_2} → (ℝ → X) → (ℝ → X) → ℝ → ℝ → X :=
fun {X} σ₀ σ₁ m t => if t ≤ m then σ₀ t else σ₁ t
def SingularityLab.Geometry.SG28Spec.shift.{u_2} : {X : Type u_2} → (ℝ → X) → ℝ → X :=
fun {X} r t => r (t - 1)
def SingularityLab.Geometry.SG28Spec.SpliceProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    S =>
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ),
    a < m →
      m < b →
        S.CCPiece σ₀ a m →
          S.CCPiece σ₁ m b →
            σ₀ m = σ₁ m →
              Set.EqOn (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) σ₀ (Set.Icc a m) ∧
                Set.EqOn (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) σ₁ (Set.Icc m b) ∧
                  S.IsPWFutureCausalC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b ∧
                    SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m a = σ₀ a ∧
                      SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m b = σ₁ b ∧
                        S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b =
                          S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b
def SingularityLab.Geometry.SG28Spec.CornerStrictProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e he x₀ ro ri Φ =>
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ),
    a < m →
      m < b →
        S.CCPiece σ₀ a m →
          S.CCPiece σ₁ m b →
            σ₀ m = σ₁ m →
              (∀ t ∈ Set.Icc a m, σ₀ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro) →
                (∀ t ∈ Set.Icc m b, σ₁ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro) →
                  σ₀ a ∈ SingularityLab.Geometry.chartBallSet e x₀ ri →
                    σ₁ b ∈ SingularityLab.Geometry.chartBallSet e x₀ ri →
                      σ₀ a ≠ σ₀ m →
                        σ₁ m ≠ σ₁ b →
                          (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m) →
                            S.IsPWFutureCausalC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b ∧
                              S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b =
                                  S.properTimeC2 σ₀ a m + S.properTimeC2 σ₁ m b ∧
                                S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b <
                                    S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
                                  S.logRelT e he Φ (σ₀ a) (σ₁ b) ∧
                                    S.TLPiece (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 ∧
                                      S.properTimeC2 (S.radialC e Φ (σ₀ a) (σ₁ b)) 0 1 = S.logRho e he Φ (σ₀ a) (σ₁ b) ∧
                                        ∀ t ∈ Set.Icc 0 1,
                                          S.radialC e Φ (σ₀ a) (σ₁ b) t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro
def SingularityLab.Geometry.SG28Spec.CornerEqualityProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e he x₀ ro ri Φ =>
  ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ),
    a < m →
      m < b →
        S.CCPiece σ₀ a m →
          S.CCPiece σ₁ m b →
            σ₀ m = σ₁ m →
              (∀ t ∈ Set.Icc a m, σ₀ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro) →
                (∀ t ∈ Set.Icc m b, σ₁ t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro) →
                  σ₀ a ∈ SingularityLab.Geometry.chartBallSet e x₀ ri →
                    σ₁ b ∈ SingularityLab.Geometry.chartBallSet e x₀ ri →
                      σ₀ a ≠ σ₀ m →
                        σ₁ m ≠ σ₁ b →
                          S.properTimeC2 (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b =
                              S.logRho e he Φ (σ₀ a) (σ₁ b) →
                            ∃ c, 0 < c ∧ SingularityLab.Geometry.vel σ₁ m = c • SingularityLab.Geometry.vel σ₀ m
def SingularityLab.Geometry.SG28Spec.RadialChainProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X →
                      (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ → ℝ → (E → E → E) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e he x₀ ro ri Φ =>
  ∀ x ∈ SingularityLab.Geometry.chartBallSet e x₀ ri,
    ∀ z ∈ SingularityLab.Geometry.chartBallSet e x₀ ri,
      ∀ y ∈ SingularityLab.Geometry.chartBallSet e x₀ ri,
        S.logRel0 e he Φ x z →
          S.logRel0 e he Φ z y →
            x ≠ z →
              z ≠ y →
                (∀ (c : ℝ),
                    0 < c →
                      SingularityLab.Geometry.vel (SingularityLab.Geometry.SG28Spec.shift (S.radialC e Φ z y)) 1 ≠
                        c • SingularityLab.Geometry.vel (S.radialC e Φ x z) 1) →
                  S.properTimeC2
                        (SingularityLab.Geometry.SG28Spec.splice (S.radialC e Φ x z)
                          (SingularityLab.Geometry.SG28Spec.shift (S.radialC e Φ z y)) 1)
                        0 2 =
                      S.logRho e he Φ x z + S.logRho e he Φ z y ∧
                    S.properTimeC2
                          (SingularityLab.Geometry.SG28Spec.splice (S.radialC e Φ x z)
                            (SingularityLab.Geometry.SG28Spec.shift (S.radialC e Φ z y)) 1)
                          0 2 <
                        S.logRho e he Φ x y ∧
                      S.logRelT e he Φ x y ∧
                        S.TLPiece (S.radialC e Φ x y) 0 1 ∧
                          S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y ∧
                            ∀ t ∈ Set.Icc 0 1, S.radialC e Φ x y t ∈ SingularityLab.Geometry.chartBallSet e x₀ ro
def SingularityLab.Geometry.SG28Spec.CornerShrinkProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    S =>
  ∀ (σ₀ σ₁ : ℝ → X) (a m b α β : ℝ),
    a < m →
      m < b →
        a < α →
          α < m →
            m < β →
              β < b →
                S.CCPiece σ₀ a m →
                  S.CCPiece σ₁ m b →
                    σ₀ m = σ₁ m →
                      (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m) →
                        ∃ e,
                          ∃ (he : e ∈ atlas E X),
                            ∃ p ρ κ ro ri Φ a' b',
                              p ∈ e.source ∧
                                SingularityLab.Geometry.SG27Spec.LocalComparisonAt S e he p ρ κ ro ri Φ ∧
                                  α < a' ∧
                                    a' < m ∧
                                      m < b' ∧
                                        b' < β ∧
                                          S.CCPiece σ₀ a' m ∧
                                            S.CCPiece σ₁ m b' ∧
                                              σ₀ a' ≠ σ₀ m ∧
                                                σ₁ m ≠ σ₁ b' ∧
                                                  σ₀ a' ∈ SingularityLab.Geometry.chartBallSet e (↑e p) ri ∧
                                                    σ₁ b' ∈ SingularityLab.Geometry.chartBallSet e (↑e p) ri ∧
                                                      (∀ t ∈ Set.Icc a' m,
                                                          σ₀ t ∈ SingularityLab.Geometry.chartBallSet e (↑e p) ro) ∧
                                                        (∀ t ∈ Set.Icc m b',
                                                            σ₁ t ∈ SingularityLab.Geometry.chartBallSet e (↑e p) ro) ∧
                                                          S.properTimeC2
                                                                (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a'
                                                                b' =
                                                              S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' ∧
                                                            S.properTimeC2
                                                                  (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a'
                                                                  b' <
                                                                S.logRho e he Φ (σ₀ a') (σ₁ b') ∧
                                                              S.logRelT e he Φ (σ₀ a') (σ₁ b') ∧
                                                                S.TLPiece (S.radialC e Φ (σ₀ a') (σ₁ b')) 0 1 ∧
                                                                  S.properTimeC2 (S.radialC e Φ (σ₀ a') (σ₁ b')) 0 1 =
                                                                      S.logRho e he Φ (σ₀ a') (σ₁ b') ∧
                                                                    ∀ t ∈ Set.Icc 0 1,
                                                                      S.radialC e Φ (σ₀ a') (σ₁ b') t ∈
                                                                        SingularityLab.Geometry.chartBallSet e (↑e p) ro
def SingularityLab.Geometry.SG28Spec.LocalCornerComparison.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    S =>
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
    ∀ p ∈ e.source,
      ∃ ρ κ ro ri Φ,
        SingularityLab.Geometry.SG27Spec.LocalComparisonAt S e he p ρ κ ro ri Φ ∧
          SingularityLab.Geometry.SG28Spec.SpliceProps S ∧
            SingularityLab.Geometry.SG28Spec.CornerStrictProps S e he (↑e p) ro ri Φ ∧
              SingularityLab.Geometry.SG28Spec.CornerEqualityProps S e he (↑e p) ro ri Φ ∧
                SingularityLab.Geometry.SG28Spec.RadialChainProps S e he (↑e p) ro ri Φ ∧
                  SingularityLab.Geometry.SG28Spec.CornerShrinkProps S
def SingularityLab.Geometry.SG28Spec.nullA : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
    (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) (SingularityLab.Geometry.SG27Spec.qNH lam)
def SingularityLab.Geometry.SG28Spec.nullB : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.SG28Spec.shift
    (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
      (SingularityLab.Geometry.SG27Spec.qNH lam) (SingularityLab.Geometry.SG27Spec.qTH (2 * lam)))
def SingularityLab.Geometry.SG28Spec.nullChain : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.SG28Spec.splice (SingularityLab.Geometry.SG28Spec.nullA Φ lam)
    (SingularityLab.Geometry.SG28Spec.nullB Φ lam) 1
def SingularityLab.Geometry.SG28Spec.ControlSHNullCorner : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              have x := ↑SingularityLab.Geometry.HalfSpace.chart.symm 0;
              have z := SingularityLab.Geometry.SG27Spec.qNH lam;
              have y := SingularityLab.Geometry.SG27Spec.qTH (2 * lam);
              x ∈
                  SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                    (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ri ∧
                z ∈
                    SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                      (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ri ∧
                  y ∈
                      SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                        (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                        ri ∧
                    x ≠ z ∧
                      z ≠ y ∧
                        SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ x z =
                            lam • (SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2) ∧
                          SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ z y =
                              lam • (SingularityLab.Geometry.StrictC2.ev 0 - SingularityLab.Geometry.StrictC2.ev 2) ∧
                            SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ x z ≠ 0 ∧
                              SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ z y ≠ 0 ∧
                                SingularityLab.Geometry.HalfSpace.SH.logRel0 SingularityLab.Geometry.HalfSpace.chart
                                    SingularityLab.Geometry.HalfSpace.chart_mem Φ x z ∧
                                  SingularityLab.Geometry.HalfSpace.SH.logRel0 SingularityLab.Geometry.HalfSpace.chart
                                      SingularityLab.Geometry.HalfSpace.chart_mem Φ z y ∧
                                    SingularityLab.Geometry.HalfSpace.SH.logQ SingularityLab.Geometry.HalfSpace.chart
                                          SingularityLab.Geometry.HalfSpace.chart_mem Φ x z =
                                        0 ∧
                                      SingularityLab.Geometry.HalfSpace.SH.logQ SingularityLab.Geometry.HalfSpace.chart
                                            SingularityLab.Geometry.HalfSpace.chart_mem Φ z y =
                                          0 ∧
                                        SingularityLab.Geometry.HalfSpace.SH.logQ
                                              SingularityLab.Geometry.HalfSpace.chart
                                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x y =
                                            -(2 * lam) ^ 2 ∧
                                          SingularityLab.Geometry.HalfSpace.SH.logRho
                                                SingularityLab.Geometry.HalfSpace.chart
                                                SingularityLab.Geometry.HalfSpace.chart_mem Φ x z =
                                              0 ∧
                                            SingularityLab.Geometry.HalfSpace.SH.logRho
                                                  SingularityLab.Geometry.HalfSpace.chart
                                                  SingularityLab.Geometry.HalfSpace.chart_mem Φ z y =
                                                0 ∧
                                              SingularityLab.Geometry.HalfSpace.SH.logRho
                                                    SingularityLab.Geometry.HalfSpace.chart
                                                    SingularityLab.Geometry.HalfSpace.chart_mem Φ x y =
                                                  2 * lam ∧
                                                SingularityLab.Geometry.HalfSpace.SH.CCPiece
                                                    (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                      SingularityLab.Geometry.HalfSpace.chart Φ x z)
                                                    0 1 ∧
                                                  SingularityLab.Geometry.HalfSpace.SH.CCPiece
                                                      (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                        SingularityLab.Geometry.HalfSpace.chart Φ z y)
                                                      0 1 ∧
                                                    SingularityLab.Geometry.vel
                                                          (SingularityLab.Geometry.SG28Spec.nullB Φ lam) 1 =
                                                        lam •
                                                          (SingularityLab.Geometry.StrictC2.ev 0 -
                                                            SingularityLab.Geometry.StrictC2.ev 2) ∧
                                                      SingularityLab.Geometry.vel
                                                            (SingularityLab.Geometry.SG28Spec.nullA Φ lam) 1 =
                                                          lam •
                                                            (SingularityLab.Geometry.StrictC2.ev 0 +
                                                              SingularityLab.Geometry.StrictC2.ev 2) ∧
                                                        (∀ (c : ℝ),
                                                            0 < c →
                                                              SingularityLab.Geometry.vel
                                                                  (SingularityLab.Geometry.SG28Spec.nullB Φ lam) 1 ≠
                                                                c •
                                                                  SingularityLab.Geometry.vel
                                                                    (SingularityLab.Geometry.SG28Spec.nullA Φ lam) 1) ∧
                                                          SingularityLab.Geometry.SG28Spec.nullA Φ lam 0 = x ∧
                                                            SingularityLab.Geometry.SG28Spec.nullA Φ lam 1 = z ∧
                                                              SingularityLab.Geometry.SG28Spec.nullB Φ lam 1 = z ∧
                                                                SingularityLab.Geometry.SG28Spec.nullB Φ lam 2 = y ∧
                                                                  SingularityLab.Geometry.HalfSpace.SH.IsPWFutureCausalC2
                                                                      (SingularityLab.Geometry.SG28Spec.nullChain Φ lam)
                                                                      0 2 ∧
                                                                    SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                                                          (SingularityLab.Geometry.SG28Spec.nullChain Φ
                                                                            lam)
                                                                          0 2 =
                                                                        0 ∧
                                                                      SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                                                            (SingularityLab.Geometry.SG28Spec.nullChain
                                                                              Φ lam)
                                                                            0 2 <
                                                                          SingularityLab.Geometry.HalfSpace.SH.logRho
                                                                            SingularityLab.Geometry.HalfSpace.chart
                                                                            SingularityLab.Geometry.HalfSpace.chart_mem
                                                                            Φ x y ∧
                                                                        SingularityLab.Geometry.HalfSpace.SH.logRelT
                                                                            SingularityLab.Geometry.HalfSpace.chart
                                                                            SingularityLab.Geometry.HalfSpace.chart_mem
                                                                            Φ x y ∧
                                                                          SingularityLab.Geometry.HalfSpace.SH.TLPiece
                                                                              (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                                                SingularityLab.Geometry.HalfSpace.chart
                                                                                Φ x y)
                                                                              0 1 ∧
                                                                            SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                                                                  (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                                                    SingularityLab.Geometry.HalfSpace.chart
                                                                                    Φ x y)
                                                                                  0 1 =
                                                                                2 * lam ∧
                                                                              ∃ e,
                                                                                ∃ (he :
                                                                                  e ∈
                                                                                    atlas
                                                                                      SingularityLab.Geometry.StrictC2.E4
                                                                                      SingularityLab.Geometry.HalfSpace.HX),
                                                                                  ∃ p ρ', ⋯
def SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              have x := ↑SingularityLab.Geometry.HalfSpace.chart.symm 0;
              have y := SingularityLab.Geometry.SG27Spec.qTH lam;
              x ∈
                  SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                    (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ri ∧
                y ∈
                    SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                      (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ri ∧
                  SingularityLab.Geometry.HalfSpace.SH.CCPiece SingularityLab.Geometry.SG27Spec.sigH0 0 (lam / 2) ∧
                    SingularityLab.Geometry.HalfSpace.SH.CCPiece (SingularityLab.Geometry.SG27Spec.sigH1 lam) (lam / 2)
                        lam ∧
                      SingularityLab.Geometry.SG27Spec.sigH0 (lam / 2) =
                          SingularityLab.Geometry.SG27Spec.sigH1 lam (lam / 2) ∧
                        (∀ t ∈ Set.Icc 0 (lam / 2),
                            SingularityLab.Geometry.SG27Spec.sigH0 t ∈
                              SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                                (↑SingularityLab.Geometry.HalfSpace.chart
                                  (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                                ro) ∧
                          (∀ t ∈ Set.Icc (lam / 2) lam,
                              SingularityLab.Geometry.SG27Spec.sigH1 lam t ∈
                                SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                                  (↑SingularityLab.Geometry.HalfSpace.chart
                                    (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                                  ro) ∧
                            SingularityLab.Geometry.SG27Spec.sigH0 0 ≠
                                SingularityLab.Geometry.SG27Spec.sigH0 (lam / 2) ∧
                              SingularityLab.Geometry.SG27Spec.sigH1 lam (lam / 2) ≠
                                  SingularityLab.Geometry.SG27Spec.sigH1 lam lam ∧
                                (∀ (c : ℝ),
                                    0 < c →
                                      SingularityLab.Geometry.vel (SingularityLab.Geometry.SG27Spec.sigH1 lam)
                                          (lam / 2) ≠
                                        c •
                                          SingularityLab.Geometry.vel SingularityLab.Geometry.SG27Spec.sigH0
                                            (lam / 2)) ∧
                                  SingularityLab.Geometry.HalfSpace.SH.IsPWFutureCausalC2
                                      (SingularityLab.Geometry.SG27Spec.cornerH lam) 0 lam ∧
                                    SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                          (SingularityLab.Geometry.SG27Spec.cornerH lam) 0 lam =
                                        SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                            SingularityLab.Geometry.SG27Spec.sigH0 0 (lam / 2) +
                                          SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                            (SingularityLab.Geometry.SG27Spec.sigH1 lam) (lam / 2) lam ∧
                                      SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                            (SingularityLab.Geometry.SG27Spec.cornerH lam) 0 lam =
                                          √3 / 2 * lam ∧
                                        SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                              (SingularityLab.Geometry.SG27Spec.cornerH lam) 0 lam <
                                            SingularityLab.Geometry.HalfSpace.SH.logRho
                                              SingularityLab.Geometry.HalfSpace.chart
                                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x y ∧
                                          SingularityLab.Geometry.HalfSpace.SH.logRelT
                                              SingularityLab.Geometry.HalfSpace.chart
                                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x y ∧
                                            SingularityLab.Geometry.HalfSpace.SH.TLPiece
                                                (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                  SingularityLab.Geometry.HalfSpace.chart Φ x y)
                                                0 1 ∧
                                              SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                                  (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                    SingularityLab.Geometry.HalfSpace.chart Φ x y)
                                                  0 1 =
                                                lam
def SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              have x := ↑SingularityLab.Geometry.HalfSpace.chart.symm 0;
              have zT := SingularityLab.Geometry.SG27Spec.qTH lam;
              have yT := SingularityLab.Geometry.SG27Spec.qTH (3 * lam);
              have zN := SingularityLab.Geometry.SG27Spec.qNH lam;
              have yN := SingularityLab.Geometry.SG27Spec.qNH (3 * lam);
              SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ x zT =
                  lam • SingularityLab.Geometry.StrictC2.ev 0 ∧
                SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ zT yT =
                    (2 * lam) • SingularityLab.Geometry.StrictC2.ev 0 ∧
                  SingularityLab.Geometry.vel
                        (SingularityLab.Geometry.SG28Spec.shift
                          (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ zT
                            yT))
                        1 =
                      (2 * lam) • SingularityLab.Geometry.StrictC2.ev 0 ∧
                    SingularityLab.Geometry.vel
                          (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ x zT)
                          1 =
                        lam • SingularityLab.Geometry.StrictC2.ev 0 ∧
                      SingularityLab.Geometry.vel
                            (SingularityLab.Geometry.SG28Spec.shift
                              (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ zT
                                yT))
                            1 =
                          2 •
                            SingularityLab.Geometry.vel
                              (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ x
                                zT)
                              1 ∧
                        SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x zT =
                            lam ∧
                          SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                                SingularityLab.Geometry.HalfSpace.chart_mem Φ zT yT =
                              2 * lam ∧
                            SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                                  SingularityLab.Geometry.HalfSpace.chart_mem Φ x yT =
                                3 * lam ∧
                              SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                    (SingularityLab.Geometry.SG28Spec.splice
                                      (SingularityLab.Geometry.HalfSpace.SH.radialC
                                        SingularityLab.Geometry.HalfSpace.chart Φ x zT)
                                      (SingularityLab.Geometry.SG28Spec.shift
                                        (SingularityLab.Geometry.HalfSpace.SH.radialC
                                          SingularityLab.Geometry.HalfSpace.chart Φ zT yT))
                                      1)
                                    0 2 =
                                  SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                                    SingularityLab.Geometry.HalfSpace.chart_mem Φ x yT ∧
                                SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ x zN =
                                    lam •
                                      (SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2) ∧
                                  SingularityLab.Geometry.logVec (↑SingularityLab.Geometry.HalfSpace.chart) Φ zN yN =
                                      (2 * lam) •
                                        (SingularityLab.Geometry.StrictC2.ev 0 +
                                          SingularityLab.Geometry.StrictC2.ev 2) ∧
                                    SingularityLab.Geometry.vel
                                          (SingularityLab.Geometry.SG28Spec.shift
                                            (SingularityLab.Geometry.HalfSpace.SH.radialC
                                              SingularityLab.Geometry.HalfSpace.chart Φ zN yN))
                                          1 =
                                        2 •
                                          SingularityLab.Geometry.vel
                                            (SingularityLab.Geometry.HalfSpace.SH.radialC
                                              SingularityLab.Geometry.HalfSpace.chart Φ x zN)
                                            1 ∧
                                      SingularityLab.Geometry.HalfSpace.SH.logQ SingularityLab.Geometry.HalfSpace.chart
                                            SingularityLab.Geometry.HalfSpace.chart_mem Φ x yN =
                                          0 ∧
                                        SingularityLab.Geometry.HalfSpace.SH.logRho
                                              SingularityLab.Geometry.HalfSpace.chart
                                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x yN =
                                            0 ∧
                                          SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                                (SingularityLab.Geometry.SG28Spec.splice
                                                  (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                    SingularityLab.Geometry.HalfSpace.chart Φ x zN)
                                                  (SingularityLab.Geometry.SG28Spec.shift
                                                    (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                      SingularityLab.Geometry.HalfSpace.chart Φ zN yN))
                                                  1)
                                                0 2 =
                                              0 ∧
                                            SingularityLab.Geometry.HalfSpace.SH.logRel0
                                                SingularityLab.Geometry.HalfSpace.chart
                                                SingularityLab.Geometry.HalfSpace.chart_mem Φ x yN ∧
                                              ¬SingularityLab.Geometry.HalfSpace.SH.logRelT
                                                  SingularityLab.Geometry.HalfSpace.chart
                                                  SingularityLab.Geometry.HalfSpace.chart_mem Φ x yN
def SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict : Prop :=
¬ContDiffAt ℝ 3
      (SingularityLab.Geometry.TwoChart.S.metric SingularityLab.Geometry.TwoChart.eMinus
          SingularityLab.Geometry.TwoChart.eMinus_mem).g
      0 ∧
  ∃ ρm κm rom rim Φm ρp κp rop rip Φp ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.TwoChart.S
        SingularityLab.Geometry.TwoChart.eMinus SingularityLab.Geometry.TwoChart.eMinus_mem
        (SingularityLab.Geometry.TwoChart.H.symm 0) ρm κm rom rim Φm ∧
      SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.TwoChart.S
          SingularityLab.Geometry.TwoChart.ePlus SingularityLab.Geometry.TwoChart.ePlus_mem
          (SingularityLab.Geometry.TwoChart.H.symm 0) ρp κp rop rip Φp ∧
        0 < ε ∧
          ∀ (lam : ℝ),
            0 < lam →
              lam < ε →
                have x := SingularityLab.Geometry.TwoChart.H.symm 0;
                have y := SingularityLab.Geometry.TwoChart.gamma lam;
                x ∈
                    SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.eMinus
                      (↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.TwoChart.H.symm 0)) rim ∧
                  y ∈
                      SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.eMinus
                        (↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.TwoChart.H.symm 0)) rim ∧
                    x ∈
                        SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.ePlus
                          (↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.TwoChart.H.symm 0)) rip ∧
                      y ∈
                          SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.ePlus
                            (↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.TwoChart.H.symm 0)) rip ∧
                        SingularityLab.Geometry.TwoChart.S.CCPiece SingularityLab.Geometry.SG27Spec.sigT0 0 (lam / 2) ∧
                          SingularityLab.Geometry.TwoChart.S.CCPiece (SingularityLab.Geometry.SG27Spec.sigT1 lam)
                              (lam / 2) lam ∧
                            SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2) =
                                SingularityLab.Geometry.SG27Spec.sigT1 lam (lam / 2) ∧
                              SingularityLab.Geometry.TwoChart.S.logRho SingularityLab.Geometry.TwoChart.eMinus
                                    SingularityLab.Geometry.TwoChart.eMinus_mem Φm x y =
                                  lam ∧
                                SingularityLab.Geometry.TwoChart.S.logRho SingularityLab.Geometry.TwoChart.ePlus
                                      SingularityLab.Geometry.TwoChart.ePlus_mem Φp x y =
                                    lam ∧
                                  chartAt SingularityLab.Geometry.TwoChart.E4
                                        (SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2)) =
                                      SingularityLab.Geometry.TwoChart.ePlus ∧
                                    deriv
                                          (fun s =>
                                            ↑SingularityLab.Geometry.TwoChart.eMinus
                                              (SingularityLab.Geometry.SG27Spec.sigT0 s))
                                          (lam / 2) =
                                        SingularityLab.Geometry.StrictC2.ev 0 +
                                          (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                      deriv
                                            (fun s =>
                                              ↑SingularityLab.Geometry.TwoChart.eMinus
                                                (SingularityLab.Geometry.SG27Spec.sigT1 lam s))
                                            (lam / 2) =
                                          SingularityLab.Geometry.StrictC2.ev 0 -
                                            (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                        (fderiv ℝ
                                                (↑(SingularityLab.Geometry.transition
                                                    SingularityLab.Geometry.TwoChart.eMinus
                                                    SingularityLab.Geometry.TwoChart.ePlus))
                                                (↑SingularityLab.Geometry.TwoChart.eMinus
                                                  (SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2))))
                                              (SingularityLab.Geometry.StrictC2.ev 0 +
                                                (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1) =
                                            SingularityLab.Geometry.vel SingularityLab.Geometry.SG27Spec.sigT0
                                              (lam / 2) ∧
                                          (fderiv ℝ
                                                  (↑(SingularityLab.Geometry.transition
                                                      SingularityLab.Geometry.TwoChart.eMinus
                                                      SingularityLab.Geometry.TwoChart.ePlus))
                                                  (↑SingularityLab.Geometry.TwoChart.eMinus
                                                    (SingularityLab.Geometry.SG27Spec.sigT1 lam (lam / 2))))
                                                (SingularityLab.Geometry.StrictC2.ev 0 -
                                                  (1 / 4) • SingularityLab.Geometry.StrictC2.ev 1) =
                                              SingularityLab.Geometry.vel (SingularityLab.Geometry.SG27Spec.sigT1 lam)
                                                (lam / 2) ∧
                                            SingularityLab.Geometry.vel SingularityLab.Geometry.SG27Spec.sigT0
                                                  (lam / 2) =
                                                SingularityLab.Geometry.StrictC2.ev 0 +
                                                  (1 / 4 + lam) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                              SingularityLab.Geometry.vel (SingularityLab.Geometry.SG27Spec.sigT1 lam)
                                                    (lam / 2) =
                                                  SingularityLab.Geometry.StrictC2.ev 0 +
                                                    (lam - 1 / 4) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                                (∀ (c : ℝ),
                                                    0 < c →
                                                      SingularityLab.Geometry.vel
                                                          (SingularityLab.Geometry.SG27Spec.sigT1 lam) (lam / 2) ≠
                                                        c •
                                                          SingularityLab.Geometry.vel
                                                            SingularityLab.Geometry.SG27Spec.sigT0 (lam / 2)) ∧
                                                  SingularityLab.Geometry.TwoChart.S.IsPWFutureCausalC2
                                                      (SingularityLab.Geometry.SG27Spec.cornerT lam) 0 lam ∧
                                                    SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                          (SingularityLab.Geometry.SG27Spec.cornerT lam) 0 lam =
                                                        SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                            SingularityLab.Geometry.SG27Spec.sigT0 0 (lam / 2) +
                                                          SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                            (SingularityLab.Geometry.SG27Spec.sigT1 lam) (lam / 2) lam ∧
                                                      SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                            (SingularityLab.Geometry.SG27Spec.cornerT lam) 0 lam <
                                                          SingularityLab.Geometry.TwoChart.S.logRho
                                                            SingularityLab.Geometry.TwoChart.eMinus
                                                            SingularityLab.Geometry.TwoChart.eMinus_mem Φm x y ∧
                                                        SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                              (SingularityLab.Geometry.SG27Spec.cornerT lam) 0 lam <
                                                            SingularityLab.Geometry.TwoChart.S.logRho
                                                              SingularityLab.Geometry.TwoChart.ePlus
                                                              SingularityLab.Geometry.TwoChart.ePlus_mem Φp x y ∧
                                                          SingularityLab.Geometry.TwoChart.S.logRelT
                                                              SingularityLab.Geometry.TwoChart.eMinus
                                                              SingularityLab.Geometry.TwoChart.eMinus_mem Φm x y ∧
                                                            SingularityLab.Geometry.TwoChart.S.logRelT
                                                                SingularityLab.Geometry.TwoChart.ePlus
                                                                SingularityLab.Geometry.TwoChart.ePlus_mem Φp x y ∧
                                                              SingularityLab.Geometry.TwoChart.S.TLPiece
                                                                  (SingularityLab.Geometry.TwoChart.S.radialC
                                                                    SingularityLab.Geometry.TwoChart.eMinus Φm x y)
                                                                  0 1 ∧
                                                                SingularityLab.Geometry.TwoChart.S.TLPiece
                                                                    (SingularityLab.Geometry.TwoChart.S.radialC
                                                                      SingularityLab.Geometry.TwoChart.ePlus Φp x y)
                                                                    0 1 ∧
                                                                  SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                                        (SingularityLab.Geometry.TwoChart.S.radialC
                                                                          SingularityLab.Geometry.TwoChart.eMinus Φm x
                                                                          y)
                                                                        0 1 =
                                                                      lam ∧
                                                                    SingularityLab.Geometry.TwoChart.S.properTimeC2
                                                                        (SingularityLab.Geometry.TwoChart.S.radialC
                                                                          SingularityLab.Geometry.TwoChart.ePlus Φp x y)
                                                                        0 1 =
                                                                      lam
@SingularityLab.Geometry.LorentzSpacetimeC2.localCornerComparison.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7),
  @SingularityLab.Geometry.SG28Spec.LocalCornerComparison.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.spliceProps.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7),
  @SingularityLab.Geometry.SG28Spec.SpliceProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.cornerStrictProps.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {ρ κ : Real} {Φ : E → E → E} {p : X} {ro ri : Real}
  (hdata :
    @SingularityLab.Geometry.SG27Spec.LocalCausalDataProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he p ρ κ ro ri Φ)
  (hPWC :
    @SingularityLab.Geometry.SG27Spec.PWCausalCompareProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he
      (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        e p)
      ro Φ)
  (hRM :
    @SingularityLab.Geometry.SG27Spec.RadialMaxProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he
      (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        e p)
      ro ri Φ),
  @SingularityLab.Geometry.SG28Spec.CornerStrictProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S e he
    (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      e p)
    ro ri Φ
@SingularityLab.Geometry.LorentzSpacetimeC2.cornerEqualityProps.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {ρ κ : Real} {Φ : E → E → E} {p : X} {ro ri : Real}
  (hdata :
    @SingularityLab.Geometry.SG27Spec.LocalCausalDataProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he p ρ κ ro ri Φ)
  (hPWC :
    @SingularityLab.Geometry.SG27Spec.PWCausalCompareProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he
      (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        e p)
      ro Φ),
  @SingularityLab.Geometry.SG28Spec.CornerEqualityProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S e he
    (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      e p)
    ro ri Φ
@SingularityLab.Geometry.LorentzSpacetimeC2.radialChainProps.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {ρ κ : Real} {Φ : E → E → E} {p : X} {ro ri : Real}
  (hdata :
    @SingularityLab.Geometry.SG27Spec.LocalCausalDataProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he p ρ κ ro ri Φ)
  (hPWC :
    @SingularityLab.Geometry.SG27Spec.PWCausalCompareProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he
      (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        e p)
      ro Φ)
  (hRM :
    @SingularityLab.Geometry.SG27Spec.RadialMaxProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he
      (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        e p)
      ro ri Φ),
  @SingularityLab.Geometry.SG28Spec.RadialChainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S e he
    (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      e p)
    ro ri Φ
@SingularityLab.Geometry.LorentzSpacetimeC2.shrinkProps.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7),
  @SingularityLab.Geometry.SG28Spec.CornerShrinkProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_le.{u_1} : ∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X]
  [@T2Space.{u_1} X inst] [@SecondCountableTopology.{u_1} X inst] {σ₀ σ₁ : Real → X} {m t : Real}
  (ht : @LE.le.{0} Real Real.instLE t m),
  @Eq.{u_1 + 1} X (@SingularityLab.Geometry.SG28Spec.splice.{u_1} X σ₀ σ₁ m t) (σ₀ t)
@SingularityLab.Geometry.LorentzSpacetimeC2.splice_of_gt.{u_1} : ∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X]
  [@T2Space.{u_1} X inst] [@SecondCountableTopology.{u_1} X inst] {σ₀ σ₁ : Real → X} {m t : Real}
  (ht : @LT.lt.{0} Real Real.instLT m t),
  @Eq.{u_1 + 1} X (@SingularityLab.Geometry.SG28Spec.splice.{u_1} X σ₀ σ₁ m t) (σ₁ t)
@SingularityLab.Geometry.LorentzSpacetimeC2.splice_join.{u_1} : ∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X]
  [@T2Space.{u_1} X inst] [@SecondCountableTopology.{u_1} X inst] {σ₀ σ₁ : Real → X} {m : Real}
  (h : @Eq.{u_1 + 1} X (σ₀ m) (σ₁ m)),
  And (@Eq.{u_1 + 1} X (@SingularityLab.Geometry.SG28Spec.splice.{u_1} X σ₀ σ₁ m m) (σ₀ m))
    (@Eq.{u_1 + 1} X (@SingularityLab.Geometry.SG28Spec.splice.{u_1} X σ₀ σ₁ m m) (σ₁ m))
@SingularityLab.Geometry.LorentzSpacetimeC2.properTime_chartSpeed.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {σ : Real → X} {a b : Real}
  (hc :
    @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ a b)
  (hae :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e)
  (hsrc :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
          (@PartialEquiv.source.{u_2, u_1} X E
            (@PartialHomeomorph.toPartialEquiv.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@OpenPartialHomeomorph.toPartialHomeomorph.{u_2, u_1} X E inst_3
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                e)))
          (σ t)),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ a b)
    (@intervalIntegral.{0} Real Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (fun (t : Real) =>
        @SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S e he
          (fun (s : Real) =>
            @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              e (σ s))
          t)
      a b (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace))
@SingularityLab.Geometry.LorentzSpacetimeC2.corner_saturation.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hZ :
    @SingularityLab.Geometry.SG26Spec.ExpZeroProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e x₀ ρ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {T₀ : E}
  (hT₀ :
    ∀ (y : E),
      @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          y →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneT.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he y T₀)
  (hPWC :
    @SingularityLab.Geometry.SG27Spec.PWCausalCompareProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he x₀ r Φ)
  {σ₀ σ₁ : Real → X} {a m b : Real} (ham : @LT.lt.{0} Real Real.instLT a m) (hmb : @LT.lt.{0} Real Real.instLT m b)
  (hσ₀ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ₀ a m)
  (hσ₁ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ₁ m b)
  (hjoin : @Eq.{u_2 + 1} X (σ₀ m) (σ₁ m))
  (hR₀ :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a m) t →
        @Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
          (@SingularityLab.Geometry.chartBallSet.{u_1, u_2} E inst X inst_3 e x₀ r) (σ₀ t))
  (hR₁ :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder m b) t →
        @Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
          (@SingularityLab.Geometry.chartBallSet.{u_1, u_2} E inst X inst_3 e x₀ r) (σ₁ t))
  (hxz : @Ne.{u_2 + 1} X (σ₀ a) (σ₀ m))
  (heq :
    @Eq.{1} Real
      (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 S (@SingularityLab.Geometry.SG28Spec.splice.{u_2} X σ₀ σ₁ m) a b)
      (@SingularityLab.Geometry.LorentzSpacetimeC2.logRho.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e he Φ (σ₀ a) (σ₁ b))),
  @Exists.{1} Real fun (c : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
      (@Eq.{u_1 + 1} E (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ₁ m)
        (@HSMul.hSMul.{0, u_1, u_1} Real E E
          (@instHSMul.{0, u_1} Real E
            (@SMulZeroClass.toSMul.{0, u_1} Real E
              (@AddZero.toZero.{u_1} E
                (@AddZeroClass.toAddZero.{u_1} E
                  (@AddMonoid.toAddZeroClass.{u_1} E
                    (@SubNegMonoid.toAddMonoid.{u_1} E
                      (@AddGroup.toSubNegMonoid.{u_1} E
                        (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
              (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                (@AddMonoid.toAddZeroClass.{u_1} E
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E Real.instMonoid
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))))
          c (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ₀ m)))
@SingularityLab.Geometry.LorentzSpacetimeC2.discQ.{u_1,
    u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 : @T2Space.{u_2} X inst_3] →
              [inst_5 : @SecondCountableTopology.{u_2} X inst_3] →
                [inst_6 :
                    @ChartedSpace.{u_1, u_2} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      X inst_3] →
                  [inst_7 :
                      @HasGroupoid.{u_1, u_2} E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        X inst_3 inst_6
                        (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1
                          E
                          (@UniformSpace.toTopologicalSpace.{u_1} E
                            (@PseudoMetricSpace.toUniformSpace.{u_1} E
                              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                          (@modelWithCornersSelf.{0, u_1} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                            inst_1))] →
                    {S :
                        @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                          inst_5 inst_6 inst_7} →
                      {e :
                          @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))} →
                        {he :
                            @Membership.mem.{max u_1 u_2, max u_1 u_2}
                              (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
                                (@UniformSpace.toTopologicalSpace.{u_1} E
                                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                              (Set.{max u_1 u_2}
                                (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
                              (@Set.instMembership.{max u_1 u_2}
                                (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
                              (@atlas.{u_1, u_2} E
                                (@UniformSpace.toTopologicalSpace.{u_1} E
                                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                X inst_3 inst_6)
                              e} →
                          {Φ : E → E → E} → (x : E) → (η : Real → E) → (t : Real) → Real
@SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_discQ.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {t : Real}
  (hηt :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      (η t))
  (hd :
    @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      E inst inst_1
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      η t),
  @ContinuousAt.{0, 0} Real Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.discQ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he Φ x η)
    t
@SingularityLab.Geometry.LorentzSpacetimeC2.discQ_eq_zero.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {t : Real}
  (hηt :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      (η t))
  (hct :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneT.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he x (Φ x (η t)))
  (hv :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he (η t)
      (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        η t))
  (h0 :
    @Eq.{1} Real
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@Neg.neg.{0} Real Real.instNeg
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
                (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@Semiring.toModule.{0} Real Real.semiring))
                E (fun (x : E) => Real)
                (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@Semiring.toModule.{0} Real Real.semiring))
                (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                  (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@Semiring.toModule.{0} Real Real.semiring))
                    (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      instIsTopologicalAddGroupReal)
                    (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@Semiring.toModule.{0} Real Real.semiring)
                      (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                      Real.semiring E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                      (@Semiring.toModule.{0} Real Real.semiring)
                      (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                        (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                        (@Algebra.id.{0} Real Real.instCommSemiring))
                      (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instMul
                        (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal))))
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                      (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal)))))
                  E
                  (fun (x : E) =>
                    @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@Semiring.toModule.{0} Real Real.semiring))
                    (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      instIsTopologicalAddGroupReal)
                    (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@Semiring.toModule.{0} Real Real.semiring)
                      (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                      Real.semiring E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                      (@Semiring.toModule.{0} Real Real.semiring)
                      (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                        (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                        (@Algebra.id.{0} Real Real.instCommSemiring))
                      (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instMul
                        (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal))))
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                      (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal)))))
                  (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                    (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                      inst_5 inst_6 inst_7 S e he)
                    (η t))
                  (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                    E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    η t))
                (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                  (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@RingHom.id.{0} Real
                      (@Semiring.toNonAssocSemiring.{0} Real
                        (@DivisionSemiring.toSemiring.{0} Real
                          (@Semifield.toDivisionSemiring.{0} Real
                            (@Field.toSemifield.{0} Real
                              (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0} Real
                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                    Real.denselyNormedField))))))))
                    E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  E (fun (x : E) => E)
                  (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@RingHom.id.{0} Real
                      (@Semiring.toNonAssocSemiring.{0} Real
                        (@DivisionSemiring.toSemiring.{0} Real
                          (@Semifield.toDivisionSemiring.{0} Real
                            (@Field.toSemifield.{0} Real
                              (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0} Real
                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                    Real.denselyNormedField))))))))
                    E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@fderiv.{0, u_1, u_1} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                      inst_5 inst_6 inst_7 S e x)
                    (Φ x (η t)))
                  (Φ x (η t))))))
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@OfNat.ofNat.{0} Real (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
            (Real.sqrt
              (@Neg.neg.{0} Real Real.instNeg
                (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  E (fun (x : E) => Real)
                  (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                    (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        (@Semiring.toModule.{0} Real Real.semiring))
                      (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        instIsTopologicalAddGroupReal)
                      (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        (@Semiring.toModule.{0} Real Real.semiring)
                        (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal))))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                        Real.semiring E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                        (@Semiring.toModule.{0} Real Real.semiring)
                        (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                          (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                          (@Algebra.id.{0} Real Real.instCommSemiring))
                        (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          Real.instMul
                          (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                            (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                                (@UniformSpace.toTopologicalSpace.{0} Real
                                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                    (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                                instIsTopologicalRingReal))))
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                        (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal)))))
                    E
                    (fun (x : E) =>
                      @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        (@Semiring.toModule.{0} Real Real.semiring))
                    (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        (@Semiring.toModule.{0} Real Real.semiring))
                      (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        instIsTopologicalAddGroupReal)
                      (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        (@Semiring.toModule.{0} Real Real.semiring)
                        (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal))))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                        Real.semiring E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                        Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                        (@Semiring.toModule.{0} Real Real.semiring)
                        (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                          (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                          (@Algebra.id.{0} Real Real.instCommSemiring))
                        (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          Real.instMul
                          (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                            (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                                (@UniformSpace.toTopologicalSpace.{0} Real
                                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                    (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                                instIsTopologicalRingReal))))
                        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                        (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                          (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                              (@UniformSpace.toTopologicalSpace.{0} Real
                                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                              (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                                (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                  (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                              instIsTopologicalRingReal)))))
                    (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                      (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                        inst_4 inst_5 inst_6 inst_7 S e he)
                      x)
                    (Φ x (η t)))
                  (Φ x (η t)))))))
        (@SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S e he η t))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.discQ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he Φ x η t)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
@SingularityLab.Geometry.LorentzSpacetimeC2.discQ_zero_of_eq.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {c d : Real} (hcd : @LT.lt.{0} Real Real.instLT c d)
  (hη :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder c d) t →
        @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          Real Real.normedAddCommGroup
          (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
          E inst inst_1
          (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
            (@One.toOfNat1.{0} (WithTop.{0} ENat)
              (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
          η t)
  (hW :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder c d) t →
        @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          (η t))
  (hcone :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder c d) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he (η t)
          (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            η t))
  (hT :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Ioc.{0} Real Real.instPreorder c d) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneT.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he x (Φ x (η t)))
  (heq :
    @Eq.{1} Real
      (@intervalIntegral.{0} Real Real.normedAddCommGroup
        (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (fun (t : Real) =>
          @SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
            inst_5 inst_6 inst_7 S e he η t)
        c d (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η d)))
              (Φ x (η d)))))
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η c)))
              (Φ x (η c)))))))
  (t : Real),
  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Ioo.{0} Real Real.instPreorder c d)
      t →
    @Eq.{1} Real
      (@SingularityLab.Geometry.LorentzSpacetimeC2.discQ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e he Φ x η t)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
@SingularityLab.Geometry.LorentzSpacetimeC2.parallel_of_discQ.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {t : Real}
  (hηt :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      (η t))
  (hwc :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he x (Φ x (η t)))
  (hv :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he (η t)
      (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        η t))
  (h :
    @Eq.{1} Real
      (@SingularityLab.Geometry.LorentzSpacetimeC2.discQ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e he Φ x η t)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Exists.{1} Real fun (c : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
      (@Eq.{u_1 + 1} E
        (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          η t)
        (@HSMul.hSMul.{0, u_1, u_1} Real E E
          (@instHSMul.{0, u_1} Real E
            (@SMulZeroClass.toSMul.{0, u_1} Real E
              (@AddZero.toZero.{u_1} E
                (@AddZeroClass.toAddZero.{u_1} E
                  (@AddMonoid.toAddZeroClass.{u_1} E
                    (@SubNegMonoid.toAddMonoid.{u_1} E
                      (@AddGroup.toSubNegMonoid.{u_1} E
                        (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
              (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                (@AddMonoid.toAddZeroClass.{u_1} E
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E Real.instMonoid
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))))
          c
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            E (fun (x : E) => E)
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@fderiv.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                inst_5 inst_6 inst_7 S e x)
              (Φ x (η t)))
            (Φ x (η t)))))
@SingularityLab.Geometry.LorentzSpacetimeC2.eq_end_parallel.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hZ :
    @SingularityLab.Geometry.SG26Spec.ExpZeroProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e x₀ ρ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {T₀ : E}
  (hT₀ :
    ∀ (y : E),
      @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          y →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneT.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he y T₀)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {a b : Real} (hab : @LT.lt.{0} Real Real.instLT a b)
  (hη :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          Real Real.normedAddCommGroup
          (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
          E inst inst_1
          (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
            (@One.toOfNat1.{0} (WithTop.{0} ENat)
              (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
          η t)
  (hW :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          (η t))
  (hcone :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he (η t)
          (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            η t))
  (h0 :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he x (Φ x (η a)))
  (heq :
    @Eq.{1} Real
      (@intervalIntegral.{0} Real Real.normedAddCommGroup
        (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (fun (t : Real) =>
          @SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
            inst_5 inst_6 inst_7 S e he η t)
        a b (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η b)))
              (Φ x (η b)))))
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η a)))
              (Φ x (η a)))))))
  (hwb :
    @Ne.{u_1 + 1} E (Φ x (η b))
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
  (hvb :
    @Ne.{u_1 + 1} E
      (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        η b)
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))),
  @Exists.{1} Real fun (c : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
      (@Eq.{u_1 + 1} E
        (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          η b)
        (@HSMul.hSMul.{0, u_1, u_1} Real E E
          (@instHSMul.{0, u_1} Real E
            (@SMulZeroClass.toSMul.{0, u_1} Real E
              (@AddZero.toZero.{u_1} E
                (@AddZeroClass.toAddZero.{u_1} E
                  (@AddMonoid.toAddZeroClass.{u_1} E
                    (@SubNegMonoid.toAddMonoid.{u_1} E
                      (@AddGroup.toSubNegMonoid.{u_1} E
                        (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
              (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                (@AddMonoid.toAddZeroClass.{u_1} E
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E Real.instMonoid
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))))
          c
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            E (fun (x : E) => E)
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@fderiv.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                inst_5 inst_6 inst_7 S e x)
              (Φ x (η b)))
            (Φ x (η b)))))
@SingularityLab.Geometry.LorentzSpacetimeC2.eq_start_parallel.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ r : Real} {Φ : E → E → E}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hZ :
    @SingularityLab.Geometry.SG26Spec.ExpZeroProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e x₀ ρ)
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  (hR :
    @SingularityLab.Geometry.SG26Spec.ExpRadialProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ)
  (hG :
    @SingularityLab.Geometry.SG26Spec.ExpGaussProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S e he x₀ ρ κ)
  {T₀ : E}
  (hT₀ :
    ∀ (y : E),
      @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          y →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneT.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he y T₀)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {a b : Real} (hab : @LT.lt.{0} Real Real.instLT a b)
  (hη :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          Real Real.normedAddCommGroup
          (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
          E inst inst_1
          (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
            (@One.toOfNat1.{0} (WithTop.{0} ENat)
              (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
          η t)
  (hW :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
          (@Metric.ball.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            x₀ r)
          (η t))
  (hcone :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e he (η t)
          (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            η t))
  (h0 :
    @SingularityLab.Geometry.LorentzSpacetimeC2.coneC0.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e he x (Φ x (η a)))
  (heq :
    @Eq.{1} Real
      (@intervalIntegral.{0} Real Real.normedAddCommGroup
        (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (fun (t : Real) =>
          @SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
            inst_5 inst_6 inst_7 S e he η t)
        a b (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η b)))
              (Φ x (η b)))))
        (Real.sqrt
          (@Neg.neg.{0} Real Real.instNeg
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              E (fun (x : E) => Real)
              (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring))
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    instIsTopologicalAddGroupReal)
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                    (@Semiring.toModule.{0} Real Real.semiring)
                    (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                      (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                      (@Algebra.id.{0} Real Real.instCommSemiring))
                    (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      Real.instMul
                      (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                        (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                            (@UniformSpace.toTopologicalSpace.{0} Real
                              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                            instIsTopologicalRingReal))))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                      (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                          (@UniformSpace.toTopologicalSpace.{0} Real
                            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                          instIsTopologicalRingReal)))))
                (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  x)
                (Φ x (η a)))
              (Φ x (η a)))))))
  (hwa :
    @Ne.{u_1 + 1} E (Φ x (η a))
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
  (hva :
    @Ne.{u_1 + 1} E
      (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        η a)
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))),
  @Exists.{1} Real fun (c : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
      (@Eq.{u_1 + 1} E
        (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          η a)
        (@HSMul.hSMul.{0, u_1, u_1} Real E E
          (@instHSMul.{0, u_1} Real E
            (@SMulZeroClass.toSMul.{0, u_1} Real E
              (@AddZero.toZero.{u_1} E
                (@AddZeroClass.toAddZero.{u_1} E
                  (@AddMonoid.toAddZeroClass.{u_1} E
                    (@SubNegMonoid.toAddMonoid.{u_1} E
                      (@AddGroup.toSubNegMonoid.{u_1} E
                        (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
              (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                (@AddMonoid.toAddZeroClass.{u_1} E
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E Real.instMonoid
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))))
          c
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            E (fun (x : E) => E)
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@RingHom.id.{0} Real
                (@Semiring.toNonAssocSemiring.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@fderiv.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                inst_5 inst_6 inst_7 S e x)
              (Φ x (η a)))
            (Φ x (η a)))))
@SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_expReadRadial.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {x₀ : E} {ρ κ : Real}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ ρ)
      x),
  @ContinuousOn.{u_1, u_1} E E
    (@UniformSpace.toTopologicalSpace.{u_1} E
      (@PseudoMetricSpace.toUniformSpace.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
    (@UniformSpace.toTopologicalSpace.{u_1} E
      (@PseudoMetricSpace.toUniformSpace.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
    (fun (w : E) =>
      @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
        (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@RingHom.id.{0} Real
            (@Semiring.toNonAssocSemiring.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        E (fun (x : E) => E)
        (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@RingHom.id.{0} Real
            (@Semiring.toNonAssocSemiring.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@fderiv.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 S e x)
          w)
        w)
    (@Metric.ball.{u_1} E
      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      ρ)
@SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_logQ'.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ r : Real} {Φ : E → E → E}
  (hL :
    @SingularityLab.Geometry.SG26Spec.ExpLogProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      e x₀ ρ r Φ)
  {x : E}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      x)
  {η : Real → E} {t : Real}
  (hηt :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ r)
      (η t))
  (hd :
    @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      E inst inst_1
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      η t),
  @ContinuousAt.{0, 0} Real Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (fun (s : Real) =>
      @DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
        (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        E (fun (x : E) => Real)
        (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
          (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          E
          (fun (x : E) =>
            @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
          (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          (@SingularityLab.Geometry.LorentzMetricC2.g.{u_1} E inst inst_1
            (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e he)
            x)
          (Φ x (η s)))
        (Φ x (η s)))
    t
@SingularityLab.Geometry.LorentzSpacetimeC2.continuousAt_logSpeed.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {he :
    @Membership.mem.{max u_1 u_2, max u_1 u_2}
      (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
      (Set.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@Set.instMembership.{max u_1 u_2}
        (@OpenPartialHomeomorph.{u_2, u_1} X E inst_3
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
      (@atlas.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6)
      e}
  {x₀ : E} {ρ κ : Real}
  (hD :
    @SingularityLab.Geometry.SG26Spec.ExpDomainProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e x₀ ρ κ)
  {η : Real → E} {t : Real}
  (hηt :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@Metric.ball.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        x₀ ρ)
      (η t))
  (hd :
    @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      E inst inst_1
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      η t),
  @ContinuousAt.{0, 0} Real Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.chartSpeedC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S e he η)
    t
@SingularityLab.Geometry.LorentzSpacetimeC2.shift_apply.{u_1} : ∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X]
  [@T2Space.{u_1} X inst] [@SecondCountableTopology.{u_1} X inst] (r : Real → X) (t : Real),
  @Eq.{u_1 + 1} X (@SingularityLab.Geometry.SG28Spec.shift.{u_1} X r t)
    (r
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
@SingularityLab.Geometry.LorentzSpacetimeC2.vel_shift.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [@T2Space.{u_2} X inst_3] [@SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [@HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  (r : Real → X) (t : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
      (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r) t)
    (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 r
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
@SingularityLab.Geometry.LorentzSpacetimeC2.gA_shift.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  (r : Real → X) (t : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r)
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
        (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r))
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
        (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r))
      t)
    (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S r (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 r)
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 r)
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
@SingularityLab.Geometry.LorentzSpacetimeC2.ccPiece_shift.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {r : Real → X} {a b : Real}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S r a b),
  @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) b
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
@SingularityLab.Geometry.LorentzSpacetimeC2.properTime_shift.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X] [inst_4 : @T2Space.{u_2} X inst_3]
  [inst_5 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_6 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_7 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_6
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  {S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7}
  {r : Real → X} {a b : Real},
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S (@SingularityLab.Geometry.SG28Spec.shift.{u_2} X r)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) b
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S r a b)
@SingularityLab.Geometry.eq_smul_of_reverse_cs_eq.{u_1} : ∀ {E : ⋯} [inst : ⋯] [inst_1 : ⋯] [⋯] {b : ⋯} (hb : ⋯) {T : ⋯}
  (hT : ⋯) {P v : ⋯} (hP : ⋯) (hP0 : ⋯) (hv : ⋯) (hv0 : ⋯)
  (hTP :
    @LT.lt.{0} Real Real.instLT
      (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
        (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        E (fun (x : E) => Real)
        (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
          (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          E
          (fun (x : E) =>
            @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
          (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E ⋯) ⋯ ⋯ ⋯ ⋯ ⋯)
          ⋯ ⋯)
        ⋯)
      ⋯)
  (hTv :
    @LT.lt.{0} Real Real.instLT
      (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
        (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        E (fun (x : E) => Real)
        (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
          (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          E
          (fun (x : E) =>
            @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
          (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          b T)
        v)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hin :
    @LE.le.{0} Real Real.instLE
      (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
        (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        E (fun (x : E) => Real)
        (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          Real.instAddCommMonoid
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@Semiring.toModule.{0} Real Real.semiring))
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
          (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          E
          (fun (x : E) =>
            @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
          (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              instIsTopologicalAddGroupReal)
            (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal))))
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
              (@Semiring.toModule.{0} Real Real.semiring)
              (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring) (@Algebra.id.{0} Real Real.instCommSemiring))
              (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instMul
                (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
              (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                      (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                  (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    instIsTopologicalRingReal)))))
          b P)
        v)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hid :
    @Eq.{1} Real
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
          (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          E (fun (x : E) => Real)
          (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            E
            (fun (x : E) =>
              @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            b P)
          P)
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
          (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          E (fun (x : E) => Real)
          (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            E
            (fun (x : E) =>
              @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            b v)
          v))
      (@HPow.hPow.{0, 0, 0} Real Nat Real
        (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
        (@DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
          (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          E (fun (x : E) => Real)
          (@ContinuousLinearMap.funLike.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
            (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real.instAddCommMonoid
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
            (@Semiring.toModule.{0} Real Real.semiring))
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            E
            (fun (x : E) =>
              @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, 0} Real Real Real.normedField Real.normedField
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E Real
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                instIsTopologicalAddGroupReal)
              (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                Real.instAddCommMonoid (@Semiring.toModule.{0} Real Real.semiring)
                (@Semiring.toModule.{0} Real Real.semiring)
                (@Algebra.to_smulCommClass.{0, 0} Real Real Real.instCommSemiring
                  (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)
                  (@Algebra.id.{0} Real Real.instCommSemiring))
                (@SeparatelyContinuousMul.to_continuousSMul.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instMul
                  (@IsSemitopologicalSemiring.toSeparatelyContinuousMul.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                    (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                        (@UniformSpace.toTopologicalSpace.{0} Real
                          (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                        (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                          (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                            (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                        instIsTopologicalRingReal))))
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                (@IsSemitopologicalSemiring.toContinuousAdd.{0} Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))))
                  (@IsSemitopologicalRing.toIsSemitopologicalSemiring.{0} Real
                    (@UniformSpace.toTopologicalSpace.{0} Real
                      (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                        (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                    (@IsTopologicalRing.toIsSemitopologicalRing.{0} Real
                      (@UniformSpace.toTopologicalSpace.{0} Real
                        (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                          (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                      instIsTopologicalRingReal)))))
            b P)
          v)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))),
  @Exists.{1} Real fun (c : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
      (@Eq.{u_1 + 1} E v
        (@HSMul.hSMul.{0, u_1, u_1} Real E E
          (@instHSMul.{0, u_1} Real E
            (@SMulZeroClass.toSMul.{0, u_1} Real E
              (@AddZero.toZero.{u_1} E
                (@AddZeroClass.toAddZero.{u_1} E
                  (@AddMonoid.toAddZeroClass.{u_1} E
                    (@SubNegMonoid.toAddMonoid.{u_1} E
                      (@AddGroup.toSubNegMonoid.{u_1} E
                        (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
              (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                (@AddMonoid.toAddZeroClass.{u_1} E
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E Real.instMonoid
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))))
          c P))
SingularityLab.Geometry.HalfSpace.controlSHNullCorner : SingularityLab.Geometry.SG28Spec.ControlSHNullCorner
SingularityLab.Geometry.HalfSpace.controlSHTimelikeCorner : SingularityLab.Geometry.SG28Spec.ControlSHTimelikeCorner
SingularityLab.Geometry.HalfSpace.controlSHProportionalEquality : SingularityLab.Geometry.SG28Spec.ControlSHProportionalEquality
SingularityLab.Geometry.TwoChart.controlTwoChartStrict : SingularityLab.Geometry.SG28Spec.ControlTwoChartStrict
@SingularityLab.Geometry.HalfSpace.expRead_flat_gen : ∀ {x v : SingularityLab.Geometry.StrictC2.E4}
  (hx1 :
    @LT.lt.{0} Real Real.instLT
      (x
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (hv1 :
    @Eq.{1} Real
      (v
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
    (@SingularityLab.Geometry.LorentzSpacetimeC2.expRead.{0, 0} SingularityLab.Geometry.HalfSpace.E4
      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
      (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (@FiniteDimensional.finiteDimensional_pi'.{0, 0, 0} Real Real.instDivisionRing
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NormedSpace.toModule.{0, 0} Real
            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.normedField
            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                      (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
              i)
            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              i))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @FiniteDimensional.rclike_to_real.{0} Real Real.instRCLike)
      SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
      SingularityLab.Geometry.HalfSpace.instT2SpaceHX SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
      SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
      SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.chart x v)
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      x v)
@SingularityLab.Geometry.HalfSpace.chart_expCurve_flat : ∀ {x v : SingularityLab.Geometry.StrictC2.E4}
  (hx1 :
    @LT.lt.{0} Real Real.instLT
      (x
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (hv1 :
    @Eq.{1} Real
      (v
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@Set.Ioo.{0} Real Real.instPreorder
        (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
      t),
  @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
      SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.HalfSpace.chart
      (@SingularityLab.Geometry.LorentzSpacetimeC2.expCurve.{0, 0} SingularityLab.Geometry.HalfSpace.E4
        (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
        (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (@FiniteDimensional.finiteDimensional_pi'.{0, 0, 0} Real Real.instDivisionRing
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NormedSpace.toModule.{0, 0} Real
              ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.normedField
              ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                i)
              ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                i))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @FiniteDimensional.rclike_to_real.{0} Real Real.instRCLike)
        SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
        SingularityLab.Geometry.HalfSpace.instT2SpaceHX SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
        SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
        SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
        SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.chart x v t))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      x
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        t v))
@SingularityLab.Geometry.HalfSpace.log_flat : ∀ {ρ κ ro ri : Real}
  {Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4}
  (hA :
    @SingularityLab.Geometry.SG27Spec.LocalComparisonAt.{0, 0} SingularityLab.Geometry.HalfSpace.E4
      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
      (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (@FiniteDimensional.finiteDimensional_pi'.{0, 0, 0} Real Real.instDivisionRing
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NormedSpace.toModule.{0, 0} Real
            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.normedField
            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                  (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                    (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                      (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
              i)
            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              i))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @FiniteDimensional.rclike_to_real.{0} Real Real.instRCLike)
      SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
      SingularityLab.Geometry.HalfSpace.instT2SpaceHX SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
      SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
      SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.chart
      SingularityLab.Geometry.HalfSpace.chart_mem
      (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
        (@OpenPartialHomeomorph.symm.{0, 0} SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
          SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          SingularityLab.Geometry.HalfSpace.chart)
        (@OfNat.ofNat.{0} SingularityLab.Geometry.HalfSpace.E4 (nat_lit 0)
          (@Zero.toOfNat0.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero))))
      ρ κ ro ri Φ)
  {p q : SingularityLab.Geometry.StrictC2.E4}
  (hp1 :
    @Eq.{1} Real
      (p
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hq1 :
    @Eq.{1} Real
      (q
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hp :
    @LT.lt.{0} Real Real.instLT
      (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
        (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
          (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
        p)
      ro)
  (hq :
    @LT.lt.{0} Real Real.instLT
      (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
        (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
          (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
        q)
      ro)
  (hqp :
    @LT.lt.{0} Real Real.instLT
      (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
        (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
          (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
        (@HSub.hSub.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          SingularityLab.Geometry.StrictC2.E4
          (@instHSub.{0} SingularityLab.Geometry.StrictC2.E4
            (@Pi.instSub.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instSub))
          q p))
      ρ),
  @Eq.{1} SingularityLab.Geometry.StrictC2.E4 (Φ p q)
    (@HSub.hSub.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHSub.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instSub.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instSub))
      q p)
@SingularityLab.Geometry.HalfSpace.vel_radial_chart : ∀
  {Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4}
  {x y : SingularityLab.Geometry.HalfSpace.HX} {p q : SingularityLab.Geometry.StrictC2.E4}
  (hxp :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
        SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        SingularityLab.Geometry.HalfSpace.chart x)
      p)
  (hyq :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
        SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        SingularityLab.Geometry.HalfSpace.chart y)
      q)
  (hp1 :
    @LT.lt.{0} Real Real.instLT
      (p
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (_hq1 :
    @Eq.{1} Real
      (q
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hw1 :
    @Eq.{1} Real
      (Φ p q
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@Set.Ioo.{0} Real Real.instPreorder
        (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
      t),
  @Eq.{1} SingularityLab.Geometry.StrictC2.E4
    (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.StrictC2.E4
      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
      (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
      SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
      (@SingularityLab.Geometry.LorentzSpacetimeC2.radialC.{0, 0} SingularityLab.Geometry.HalfSpace.E4
        (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
        (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (@FiniteDimensional.finiteDimensional_pi'.{0, 0, 0} Real Real.instDivisionRing
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (@Finite.of_fintype.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @NormedSpace.toModule.{0, 0} Real
              ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i) Real.normedField
              ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                i)
              ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                i))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @FiniteDimensional.rclike_to_real.{0} Real Real.instRCLike)
        SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
        SingularityLab.Geometry.HalfSpace.instT2SpaceHX SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
        SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
        SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
        SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.chart Φ x y)
      t)
    (Φ p q)
@SingularityLab.Geometry.HalfSpace.norm_smul_wz_le : ∀ {a : Real}
  (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a),
  @LE.le.{0} Real Real.instLE
    (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
      (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        a
        (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          SingularityLab.Geometry.StrictC2.E4
          (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
            (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))))
    a
@SingularityLab.Geometry.HalfSpace.norm_smul_ev0_le : ∀ {a : Real}
  (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a),
  @LE.le.{0} Real Real.instLE
    (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
      (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        a
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))))
    a
@SingularityLab.Geometry.HalfSpace.norm_smul_wzm_le : ∀ {a : Real}
  (ha : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) a),
  @LE.le.{0} Real Real.instLE
    (@Norm.norm.{0} SingularityLab.Geometry.StrictC2.E4
      (@NormedRing.toNorm.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.normedRing.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NormedCommRing.toNormedRing.{0} Real Real.normedCommRing))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        a
        (@HSub.hSub.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          SingularityLab.Geometry.StrictC2.E4
          (@instHSub.{0} SingularityLab.Geometry.StrictC2.E4
            (@Pi.instSub.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instSub))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))))
    a
SingularityLab.Geometry.TwoChart.H_sigT0_zero : ∀ (t : Real),
  @Eq.{1} Real
    (@DFunLike.coe.{1, 1, 1}
      (@Homeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      SingularityLab.Geometry.TwoChart.Carrier
      (fun (x : SingularityLab.Geometry.TwoChart.Carrier) => SingularityLab.Geometry.TwoChart.E4)
      (@EquivLike.toFunLike.{1, 1, 1}
        (@Homeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        (@Homeomorph.instEquivLike.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      SingularityLab.Geometry.TwoChart.H (SingularityLab.Geometry.SG27Spec.sigT0 t)
      (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
    t
SingularityLab.Geometry.TwoChart.H_sigT1_zero : ∀ (lam t : Real),
  @Eq.{1} Real
    (@DFunLike.coe.{1, 1, 1}
      (@Homeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      SingularityLab.Geometry.TwoChart.Carrier
      (fun (x : SingularityLab.Geometry.TwoChart.Carrier) => SingularityLab.Geometry.TwoChart.E4)
      (@EquivLike.toFunLike.{1, 1, 1}
        (@Homeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        (@Homeomorph.instEquivLike.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      SingularityLab.Geometry.TwoChart.H (SingularityLab.Geometry.SG27Spec.sigT1 lam t)
      (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
    t
SingularityLab.Geometry.TwoChart.ePlus_sigT0 : ∀ (s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT0 s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.TwoChart.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        s
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            s
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          (@HPow.hPow.{0, 0, 0} Real Nat Real
            (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) s
            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.ePlus_sigT1 : ∀ (lam s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT1 lam s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.TwoChart.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        s
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) lam s)
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          (@HPow.hPow.{0, 0, 0} Real Nat Real
            (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) s
            (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.eMinus_sigT0 : ∀ (s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT0 s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        s
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) s
          (@OfNat.ofNat.{0} Real (nat_lit 4)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.eMinus_sigT1 : ∀ (lam s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT1 lam s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        s
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) lam s)
          (@OfNat.ofNat.{0} Real (nat_lit 4)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
@SingularityLab.Geometry.TwoChart.chartAt_sigT0_half : ∀ {lam : Real}
  (hlam : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) lam),
  @Eq.{1}
    (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (@chartAt.{0, 0} SingularityLab.Geometry.TwoChart.E4
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      (SingularityLab.Geometry.SG27Spec.sigT0
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          lam
          (@OfNat.ofNat.{0} Real (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))))
    SingularityLab.Geometry.TwoChart.ePlus
@SingularityLab.Geometry.TwoChart.chartAt_sigT1_half : ∀ {lam : Real}
  (hlam : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) lam),
  @Eq.{1}
    (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    (@chartAt.{0, 0} SingularityLab.Geometry.TwoChart.E4
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      (SingularityLab.Geometry.SG27Spec.sigT1 lam
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          lam
          (@OfNat.ofNat.{0} Real (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))))
    SingularityLab.Geometry.TwoChart.ePlus
SingularityLab.Geometry.TwoChart.ePlus_sigT0_split : ∀ (s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT0 s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        SingularityLab.Geometry.StrictC2.E4
        (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
          (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          s
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            s
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) s
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.ePlus_sigT1_split : ∀ (lam s : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.SG27Spec.sigT1 lam s))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        SingularityLab.Geometry.StrictC2.E4
        (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
          (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          s
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) lam s)
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) s
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
@SingularityLab.Geometry.TwoChart.vel_sigT0_half : ∀ {lam : Real}
  (hlam : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) lam),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.TwoChart.E4
      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
      (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier SingularityLab.Geometry.SG27Spec.sigT0
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) lam
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (SingularityLab.Geometry.StrictC2.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          lam)
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
@SingularityLab.Geometry.TwoChart.vel_sigT1_half : ∀ {lam : Real}
  (hlam : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) lam),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.TwoChart.E4
      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
      (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier (SingularityLab.Geometry.SG27Spec.sigT1 lam)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) lam
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (SingularityLab.Geometry.StrictC2.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) lam
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT0 : ∀ (lam : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.TwoChart.E4
      (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
      (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
        (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
        (@Semiring.toModule.{0} Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (fun (s : Real) =>
        @OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT0 s))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) lam
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
    (@HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHAdd.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
      (SingularityLab.Geometry.StrictC2.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@OfNat.ofNat.{0} Real (nat_lit 4)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
SingularityLab.Geometry.TwoChart.deriv_eMinus_sigT1 : ∀ (lam : Real),
  @Eq.{1} SingularityLab.Geometry.TwoChart.E4
    (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.TwoChart.E4
      (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
      (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
        (@Semiring.toAddCommMonoid.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))
        (@Semiring.toModule.{0} Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (fun (s : Real) =>
        @OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.SG27Spec.sigT1 lam s))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) lam
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
    (@HSub.hSub.{0, 0, 0} SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
      SingularityLab.Geometry.StrictC2.E4
      (@instHSub.{0} SingularityLab.Geometry.StrictC2.E4
        (@Pi.instSub.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instSub))
      (SingularityLab.Geometry.StrictC2.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
      (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
        (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
          (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@instSMulOfMul.{0} Real Real.instMul)))
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@OfNat.ofNat.{0} Real (nat_lit 4)
            (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
              (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
        (SingularityLab.Geometry.StrictC2.ev
          (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
            (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1))))))
```

