# SG30 类型附录（14 件之一）

阶段：**SG30_N（`sg30_run1` PASS 后）**。下方为 `scripts/gen_types_appendix_sg30.py logs/sg30_run1/audit.log` 生成的 SG-30 完整类型附录（原样）。SG29R 阶段附录原样保存在 SG29R 原包（core 内本文件的 R_N 版本）。

# SG-30 完整类型附录（自动生成自 `logs/sg30_run1/audit.log`）

审计结论行：

- `SG-ELISIONS: 201 public constants with ⋯ in the default print: 194 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 309 SingularityLab modules in the import closure, 7718 constants checked (5814 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-30 modules 80 constants across 9 modules; 17 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 44, all on the reuse list; Lorentz/LeviCivita algebra constants: 73); 14 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (11 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 20 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 27 positive calls`
- `SG-REG-INPUT PASS: 5 general SG-30 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 84 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders`
- `SG-AUDIT-LOCAL PASS: 28 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-30 新增 9 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.SG30Spec`（10 项）

#### `SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate`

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

#### `SingularityLab.Geometry.SG30Spec.MainRoot30`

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

#### `SingularityLab.Geometry.SG30Spec.ConjugateScaleProps`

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

#### `SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate`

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

#### `SingularityLab.Geometry.SG30Spec.PW3Props`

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

#### `SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn`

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

#### `SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn`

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

#### `SingularityLab.Geometry.SG30Spec.FamilyStayIn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (X : Type u_2) → [TopologicalSpace X] → Prop
```

#### `SingularityLab.Geometry.SG30Spec.pw3`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {X : Type u_2} → (ℝ → X) → (ℝ → X) → (ℝ → X) → ℝ → ℝ → ℝ → X
```

#### `SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn`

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

### 模块 `SingularityLab.Geometry.SG30CtlSpec`（10 项）

#### `SingularityLab.Geometry.SG30Spec.PWLongerBlock`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → SingularityLab.Geometry.Minkowski.E4) → ℝ → Prop
```

#### `SingularityLab.Geometry.SG30Spec.Cpw`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Set SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.SG30Spec.ControlPWTimelike30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlPWNull30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG30Spec.gamT2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → SingularityLab.Geometry.Minkowski.E4
```

### 模块 `SingularityLab.Geometry.SG30PW`（4 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {σ : ℝ → X} {u v : ℝ}, u ≤ v → 0 ≤ S.properTimeC2 σ u v
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.pw3Props`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.PW3Props S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_pos_of_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {σ : ℝ → X} {u v : ℝ},
  u < v → S.IsFutureTimelikeC1On σ u v → 0 < S.properTimeC2 σ u v
```

#### `SingularityLab.Geometry.familyStayIn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X],
  SingularityLab.Geometry.SG30Spec.FamilyStayIn X
```

### 模块 `SingularityLab.Geometry.SG30Scale`（3 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.riem_smul_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) (x u v w : E) (l : ℝ),
  M.riem x u (l • v) (l • w) = (l * l) • M.riem x u v w
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.covDA_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (J : ℝ → E) (l s : ℝ),
  S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.conjugateScaleProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.ConjugateScaleProps S
```

### 模块 `SingularityLab.Geometry.SG30Roots`（5 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.unitTLConjugateLongerIn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.corrVar.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (V Z : ℝ → E) (s t : ℝ),
  S.corrVar γ V Z s t = S.radialVar γ (fun r => V r + (s / 2) • Z r) s t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.corr_stayIn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {C : Set X},
  IsOpen C →
    ∀ {γ : ℝ → X} {I : Set ℝ} {V Z : ℝ → E} {a b : ℝ},
      S.IsSpacetimeGeodesic γ I →
        a ≤ b →
          Set.Icc a b ⊆ I →
            SingularityLab.Geometry.C1Along γ V I →
              SingularityLab.Geometry.C1Along γ Z I →
                (∀ t ∈ Set.Icc a b, γ t ∈ C) →
                  ∃ δ, 0 < δ ∧ ∀ (s : ℝ), |s| < δ → ∀ t ∈ Set.Icc a b, S.corrVar γ V Z s t ∈ C
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateLongerIn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.corrVar_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (V : ℝ → E) (s t : ℝ),
  S.corrVar γ V (fun x => 0) s t = S.radialVar γ V s t
```

### 模块 `SingularityLab.Geometry.SG30Main`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (σ : ℝ → X) {μ : ℝ},
  0 < μ → ∀ (u v : ℝ), S.properTimeC2 (fun t => σ (μ * t)) (u / μ) (v / μ) = S.properTimeC2 σ u v
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maximalCausalNoInteriorConjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X),
  SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.spliceNoInteriorConjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.MainRoot30 S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.causalConjugateLongerIn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.pwTL_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {c : ℝ → X} {u v μ : ℝ},
  0 < μ → S.IsPWFutureTimelikeC2 c u v → S.IsPWFutureTimelikeC2 (fun t => c (μ * t)) (u / μ) (v / μ)
```

### 模块 `SingularityLab.Geometry.SG30CtlPW`（11 项）

#### `SingularityLab.Geometry.SG30Spec.controlPWEndpoint30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30
```

#### `SingularityLab.Geometry.SG30Spec.pwBlock_N`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a : ℝ}, -1 ≤ a → a ≤ 0 → SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamN a
```

#### `SingularityLab.Geometry.SG30Spec.controlPWNull30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlPWNull30
```

#### `SingularityLab.Geometry.SG30Spec.gamT_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.PlaneWave.gamT t 0 = t
```

#### `SingularityLab.Geometry.SG30Spec.controlPWTimelike30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlPWTimelike30
```

#### `SingularityLab.Geometry.SG30Spec.cpw_isOpen`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  IsOpen SingularityLab.Geometry.SG30Spec.Cpw
```

#### `SingularityLab.Geometry.SG30Spec.gamN_properTime`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a b : ℝ},
  a ≤ b →
    (∀ (t : ℝ),
        SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamN
            (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN)
            (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN) t =
          0) →
      SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamN a b = 0
```

#### `SingularityLab.Geometry.SG30Spec.pwBlock_T`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a : ℝ}, -1 ≤ a → a ≤ 0 → SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamT a
```

#### `SingularityLab.Geometry.SG30Spec.controlPWNonUnit30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30
```

#### `SingularityLab.Geometry.SG30Spec.mem_cpw_of`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {x : SingularityLab.Geometry.Minkowski.E4}, -1 ≤ x 0 → x 0 ≤ 2 * Real.pi → x ∈ SingularityLab.Geometry.SG30Spec.Cpw
```

#### `SingularityLab.Geometry.SG30Spec.gamN_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.PlaneWave.gamN t 0 = t
```

### 模块 `SingularityLab.Geometry.SG30CtlSH`（2 项）

#### `SingularityLab.Geometry.SG30Spec.controlSHTLNoConj30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30
```

#### `SingularityLab.Geometry.SG30Spec.controlSHNullNoConj30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30
```

### 模块 `SingularityLab.Geometry.SG30CtlTwo`（1 项）

#### `SingularityLab.Geometry.SG30Spec.controlTwoChartNoConj30`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30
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

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-30 名称不含撇号的全部 51 个声明的 `#print axioms`（名称含撇号的 0 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-30 的纯构造与透明具名块（`pw3`、`PW3Props`、`FamilyStayIn`、`ConjugateScaleProps`、三个建设/排除根、`SpliceNoInteriorConjugate`、`MainRoot30` 与七个控制目标；下列沿用文字中的 SG-29 名称为历史模板：`LengthMaxIn`、`threeSplice`、`CornerSurgeryProps`、`MaxForcesProportionalProps`、`geodesicShift`、`geodesicTheta`、`GeodesicSpliceRigidityProps`、`MainRoot`，控制输入 `tlA`/`tlB`/`tlChain`/`nlA`/`nlB`/`nlChain`/`nlParam`/`npt`/`tcA`/`tcB`/`tcChain` 与五个控制目标、P0 两条）的深层 `#print`；§4 角点手术、§5 正比例、§6 仿射拼接刚性、重参工具，以及 §7.1/§7.2/§7.3 控制与关键控制引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.SG30PW declares 4 constants
[dep-mod] SingularityLab.Geometry.SG30Scale declares 10 constants
[dep-mod] SingularityLab.Geometry.SG30Roots declares 5 constants
[dep-mod] SingularityLab.Geometry.SG30Main declares 13 constants
[dep-mod] SingularityLab.Geometry.SG30CtlPW declares 11 constants
[dep-mod] SingularityLab.Geometry.SG30CtlSH declares 2 constants
[dep-mod] SingularityLab.Geometry.SG30CtlTwo declares 1 constants
[dep-mod] SingularityLab.Geometry.SG30Spec declares 10 constants
[dep-mod] SingularityLab.Geometry.SG30CtlSpec declares 24 constants
[dep-reuse] frozen metric-independent tools reached by the core: [SingularityLab.Geometry.trD,
 SingularityLab.Geometry.curveDiffAt_of_chart,
 SingularityLab.Geometry.rep_eventuallyEq,
 SingularityLab.Geometry.differentiableAt_chart,
 SingularityLab.Geometry.CurveDiffAt,
 SingularityLab.Geometry.mem_transition_source._simp_1_1,
 SingularityLab.Geometry.trD_injective,
 SingularityLab.Geometry.transition_contDiffAt,
 SingularityLab.Geometry.transition_apply_chart,
 SingularityLab.Geometry.pref_rep,
 SingularityLab.Geometry.vel_congr,
 SingularityLab.Geometry.rep,
 SingularityLab.Geometry.rep_add,
 SingularityLab.Geometry.subset_of_open_closed.match_1_1,
 SingularityLab.Geometry.mem_transition_source,
 SingularityLab.Geometry.transition,
 SingularityLab.Geometry.linear_eventuallyEq,
 SingularityLab.Geometry.subset_of_open_closed,
 SingularityLab.Geometry.glue_exists,
 SingularityLab.Geometry.eventually_mem_source,
 SingularityLab.Geometry.chart_curve_eventuallyEq,
 SingularityLab.Geometry.deriv_chart,
 SingularityLab.Geometry.rep_chartAt,
 SingularityLab.Geometry.transition.eq_1,
 SingularityLab.Geometry.rep_congr,
 SingularityLab.Geometry.vel,
 SingularityLab.Geometry.transition_comp_eventuallyEq,
 SingularityLab.Geometry.rep_pref,
 SingularityLab.Geometry.rep_smul,
 SingularityLab.Geometry.transition_isInvertible,
 SingularityLab.Analysis.lt_of_deriv2_pos,
 SingularityLab.Geometry.transition_comp_eventuallyEq._simp_1_1,
 SingularityLab.Geometry.trD_comp,
 SingularityLab.Geometry.trD_inv,
 SingularityLab.Geometry.hasDerivAt_chart,
 SingularityLab.Geometry.trD_self,
 SingularityLab.Geometry.isPreconnected_inter_real,
 SingularityLab.Geometry.differentiableAt_rep,
 SingularityLab.Geometry.glue_exists.match_1_1,
 SingularityLab.Geometry.pref,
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
 SingularityLab.Geometry.IsLorentzian.nonneg_of_perp_null,
 SingularityLab.Geometry.hasFDerivAt_apply₂,
 SingularityLab.Geometry.IsSymmForm._proof_2,
 SingularityLab.Geometry.rot3L._proof_26,
 SingularityLab.Geometry.IsSymmForm._proof_1,
 SingularityLab.Geometry.rot3L._proof_39,
 SingularityLab.Geometry.rot3L._proof_8,
 SingularityLab.Geometry.rot3L._proof_36,
 SingularityLab.Geometry.koszulL._proof_8,
 SingularityLab.Geometry.koszulL._proof_13,
 SingularityLab.Geometry.IsLorentzian.pos_of_perp_null_not_mem,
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
SG-DEP PASS: SG-30 modules 80 constants across 9 modules; 17 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 44, all on the reuse list; Lorentz/LeviCivita algebra constants: 73); 14 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (11 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 20 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 27 positive calls
[reg-input] target SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn (closed by SingularityLab.Geometry.LorentzSpacetimeC2.unitTLConjugateLongerIn)
  (C : Set X)  [data]
  (a✝⁸ : IsOpen C)  [data]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (a✝⁷ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁶ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁵ : a ≤ t₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁴ : t₁ < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝³ : S.IsConjugateAlong γ I t₀ t₁)  [C² point-point conjugacy (pure geometric input definition)]
  (a✝² : ∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1)  [data]
  (a✝¹ : ∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t))  [data]
  (a✝ : ∀ t ∈ Set.Icc a b, γ t ∈ C)  [data]
[reg-input] target SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn (closed by SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateLongerIn)
  (C : Set X)  [data]
  (a✝⁹ : IsOpen C)  [data]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (a✝⁸ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁷ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁶ : a ≤ t₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁵ : t₁ < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁴ : S.IsConjugateAlong γ I t₀ t₁)  [C² point-point conjugacy (pure geometric input definition)]
  (a✝³ : SingularityLab.Geometry.vel γ t₀ ≠ 0)  [nontriviality D_tJ(t₀) ≠ 0 / non-zero velocity]
  (a✝² : S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝¹ : ∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t))  [data]
  (a✝ : ∀ t ∈ Set.Icc a b, γ t ∈ C)  [data]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] target SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn (closed by SingularityLab.Geometry.LorentzSpacetimeC2.causalConjugateLongerIn)
  (C : Set X)  [data]
  (a✝⁷ : IsOpen C)  [data]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (a✝⁶ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁵ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁴ : S.CCPiece γ a b)  [data]
  (a✝³ : a ≤ t₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝² : t₁ < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝¹ : S.IsConjugateAlong γ I t₀ t₁)  [C² point-point conjugacy (pure geometric input definition)]
  (a✝ : ∀ t ∈ Set.Icc a b, γ t ∈ C)  [data]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate: a✝³ : SingularityLab.Geometry.SG29Spec.LengthMaxIn
[reg-input] target SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate (closed by SingularityLab.Geometry.LorentzSpacetimeC2.maximalCausalNoInteriorConjugate)
  (C : Set X)  [data]
  (a✝⁷ : IsOpen C)  [data]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁶ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁵ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁴ : S.CCPiece γ a b)  [data]
  (a✝³ : SingularityLab.Geometry.SG29Spec.LengthMaxIn S C γ a b)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (a✝² : a ≤ t₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝¹ : t₀ < t₁)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝ : t₁ < b)  [order of the endpoints / negative actual total index (§4 input)]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate: a✝⁵ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate: a✝ : SingularityLab.Geometry.SG29Spec.LengthMaxIn
[reg-input] target SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate (closed by SingularityLab.Geometry.LorentzSpacetimeC2.spliceNoInteriorConjugate)
  (C : Set X)  [data]
  (a✝¹² : IsOpen C)  [data]
  (γ₀ : ℝ → X)  [data]
  (I₀ : Set ℝ)  [data]
  (γ₁ : ℝ → X)  [data]
  (I₁ : Set ℝ)  [data]
  (a✝¹¹ : S.IsSpacetimeGeodesic γ₀ I₀)  [given space-time geodesic (data, not existence)]
  (a✝¹⁰ : S.IsSpacetimeGeodesic γ₁ I₁)  [given space-time geodesic (data, not existence)]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁹ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁸ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁷ : Set.Icc a m ⊆ I₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁶ : Set.Icc m b ⊆ I₁)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁵ : S.CCPiece γ₀ a m)  [data]
  (a✝⁴ : S.CCPiece γ₁ m b)  [data]
  (a✝³ : γ₀ m = γ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝² : ∀ t ∈ Set.Icc a m, γ₀ t ∈ C)  [data]
  (a✝¹ : ∀ t ∈ Set.Icc m b, γ₁ t ∈ C)  [data]
  (a✝ : SingularityLab.Geometry.SG29Spec.LengthMaxIn S C (SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m) a b)  [data]
[reg-input] C1Along := fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X] γ V
    I =>
  ∀ t ∈ I, ContDiffAt ℝ 1 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t
[reg-input] control SingularityLab.Geometry.SG30Spec.controlPWTimelike30 :
  SingularityLab.Geometry.SG30Spec.ControlPWTimelike30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlPWNull30 :
  SingularityLab.Geometry.SG30Spec.ControlPWNull30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlPWNonUnit30 :
  SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlPWEndpoint30 :
  SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlSHTLNoConj30 :
  SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlSHNullNoConj30 :
  SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30
[reg-input] control SingularityLab.Geometry.SG30Spec.controlTwoChartNoConj30 :
  SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30
SG-REG-INPUT PASS: 5 general SG-30 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 84 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_pos_of_timelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.pw3Props' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.familyStayIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.covDA_comp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.riem_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.conjugateScaleProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.corr_stayIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.corrVar_zero_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.unitTLConjugateLongerIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateLongerIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.pwTL_comp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.causalConjugateLongerIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maximalCausalNoInteriorConjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.spliceNoInteriorConjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.cpw_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.gamT_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.gamN_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.mem_cpw_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.gamN_properTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.pwBlock_T' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.pwBlock_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlPWTimelike30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlPWNull30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlPWNonUnit30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlPWEndpoint30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlSHTLNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlSHNullNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.controlTwoChartNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.pw3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.PW3Props' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.FamilyStayIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ConjugateScaleProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.MainRoot30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.Cpw' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.gamT2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.PWLongerBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlPWTimelike30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlPWNull30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.SG30Spec.pw3.{u_2} : {X : Type u_2} → (ℝ → X) → (ℝ → X) → (ℝ → X) → ℝ → ℝ → ℝ → X :=
fun {X} σ₀ σ₁ σ₂ t₀ t₁ t => if t ≤ t₀ then σ₀ t else if t ≤ t₁ then σ₁ t else σ₂ t
def SingularityLab.Geometry.SG30Spec.PW3Props.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (σ₀ σ₁ σ₂ : ℝ → X) (a t₀ t₁ b : ℝ),
    a ≤ t₀ →
      t₀ < t₁ →
        t₁ < b →
          S.IsFutureTimelikeC1On σ₀ a t₀ →
            S.IsFutureTimelikeC1On σ₁ t₀ t₁ →
              S.IsFutureTimelikeC1On σ₂ t₁ b →
                σ₀ t₀ = σ₁ t₀ →
                  σ₁ t₁ = σ₂ t₁ →
                    S.IsPWFutureTimelikeC2 (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
                      S.IsPWFutureCausalC2 (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) a b ∧
                        SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁ a = σ₀ a ∧
                          SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁ b = σ₂ b ∧
                            Set.EqOn (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₀ (Set.Icc a t₀) ∧
                              Set.EqOn (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₁ (Set.Icc t₀ t₁) ∧
                                Set.EqOn (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) σ₂ (Set.Icc t₁ b) ∧
                                  S.properTimeC2 (SingularityLab.Geometry.SG30Spec.pw3 σ₀ σ₁ σ₂ t₀ t₁) a b =
                                      S.properTimeC2 σ₀ a t₀ + S.properTimeC2 σ₁ t₀ t₁ + S.properTimeC2 σ₂ t₁ b ∧
                                    0 < S.properTimeC2 σ₁ t₀ t₁ ∧
                                      0 ≤ S.properTimeC2 σ₀ a t₀ ∧ 0 ≤ S.properTimeC2 σ₂ t₁ b
def SingularityLab.Geometry.SG30Spec.FamilyStayIn.{u_2} : (X : Type u_2) → [TopologicalSpace X] → Prop :=
fun X [TopologicalSpace X] =>
  ∀ (C : Set X) (F : ℝ → ℝ → X) (η L R a b : ℝ),
    IsOpen C →
      0 < η →
        L < a →
          a ≤ b →
            b < R →
              ContinuousOn (fun p => F p.1 p.2) (Set.Ioo (-η) η ×ˢ Set.Ioo L R) →
                (∀ t ∈ Set.Icc a b, F 0 t ∈ C) → ∃ δ, 0 < δ ∧ δ ≤ η ∧ ∀ (s : ℝ), |s| < δ → ∀ t ∈ Set.Icc a b, F s t ∈ C
def SingularityLab.Geometry.SG30Spec.ConjugateScaleProps.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ),
    0 < l →
      S.IsSpacetimeGeodesic γ I →
        S.IsSpacetimeGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) ∧
          (∀ (J : ℝ → E) (s : ℝ), S.covDA (fun r => γ (l * r)) (fun r => J (l * r)) s = l • S.covDA γ J (l * s)) ∧
            (∀ (J : ℝ → E),
                S.IsJacobiAlong γ J I →
                  S.IsJacobiAlong (fun r => γ (l * r)) (fun r => J (l * r)) ((fun s => l * s) ⁻¹' I)) ∧
              ∀ (a b : ℝ),
                S.IsConjugateAlong γ I a b →
                  S.IsConjugateAlong (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) (a / l) (b / l)
def SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (C : Set X),
    IsOpen C →
      ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
        S.IsSpacetimeGeodesic γ I →
          Set.Icc a b ⊆ I →
            a ≤ t₀ →
              t₁ < b →
                S.IsConjugateAlong γ I t₀ t₁ →
                  (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                    (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                      (∀ t ∈ Set.Icc a b, γ t ∈ C) →
                        ∃ d,
                          S.IsPWFutureTimelikeC2 d a b ∧
                            S.IsPWFutureCausalC2 d a b ∧
                              d a = γ a ∧
                                d b = γ b ∧
                                  (∀ t ∈ Set.Icc a b, d t ∈ C) ∧
                                    S.properTimeC2 γ a b = b - a ∧ S.properTimeC2 γ a b < S.properTimeC2 d a b
def SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (C : Set X),
    IsOpen C →
      ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
        S.IsSpacetimeGeodesic γ I →
          Set.Icc a b ⊆ I →
            a ≤ t₀ →
              t₁ < b →
                S.IsConjugateAlong γ I t₀ t₁ →
                  SingularityLab.Geometry.vel γ t₀ ≠ 0 →
                    S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0 →
                      (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                        (∀ t ∈ Set.Icc a b, γ t ∈ C) →
                          ∃ d,
                            S.IsPWFutureTimelikeC2 d a b ∧
                              S.IsPWFutureCausalC2 d a b ∧
                                d a = γ a ∧
                                  d b = γ b ∧
                                    (∀ t ∈ Set.Icc a b, d t ∈ C) ∧ S.properTimeC2 γ a b = 0 ∧ 0 < S.properTimeC2 d a b
def SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (C : Set X),
    IsOpen C →
      ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
        S.IsSpacetimeGeodesic γ I →
          Set.Icc a b ⊆ I →
            S.CCPiece γ a b →
              a ≤ t₀ →
                t₁ < b →
                  S.IsConjugateAlong γ I t₀ t₁ →
                    (∀ t ∈ Set.Icc a b, γ t ∈ C) →
                      ∃ d,
                        S.IsPWFutureTimelikeC2 d a b ∧
                          S.IsPWFutureCausalC2 d a b ∧
                            d a = γ a ∧
                              d b = γ b ∧ (∀ t ∈ Set.Icc a b, d t ∈ C) ∧ S.properTimeC2 γ a b < S.properTimeC2 d a b
def SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (C : Set X),
    IsOpen C →
      ∀ (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
        S.IsSpacetimeGeodesic γ I →
          Set.Icc a b ⊆ I →
            S.CCPiece γ a b →
              SingularityLab.Geometry.SG29Spec.LengthMaxIn S C γ a b →
                ∀ (t₀ t₁ : ℝ), a ≤ t₀ → t₀ < t₁ → t₁ < b → ¬S.IsConjugateAlong γ I t₀ t₁
def SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (C : Set X),
    IsOpen C →
      ∀ (γ₀ : ℝ → X) (I₀ : Set ℝ) (γ₁ : ℝ → X) (I₁ : Set ℝ),
        S.IsSpacetimeGeodesic γ₀ I₀ →
          S.IsSpacetimeGeodesic γ₁ I₁ →
            ∀ (a m b : ℝ),
              a < m →
                m < b →
                  Set.Icc a m ⊆ I₀ →
                    Set.Icc m b ⊆ I₁ →
                      S.CCPiece γ₀ a m →
                        S.CCPiece γ₁ m b →
                          γ₀ m = γ₁ m →
                            (∀ t ∈ Set.Icc a m, γ₀ t ∈ C) →
                              (∀ t ∈ Set.Icc m b, γ₁ t ∈ C) →
                                SingularityLab.Geometry.SG29Spec.LengthMaxIn S C
                                    (SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m) a b →
                                  ∃ k Γ J,
                                    0 < k ∧
                                      S.IsMaximalSpacetimeGeodesic Γ J ∧
                                        Γ m = γ₀ m ∧
                                          SingularityLab.Geometry.vel γ₁ m = k • SingularityLab.Geometry.vel γ₀ m ∧
                                            Set.Icc a (m + k * (b - m)) ⊆ J ∧
                                              Γ a = γ₀ a ∧
                                                Γ (m + k * (b - m)) = γ₁ b ∧
                                                  S.CCPiece Γ a (m + k * (b - m)) ∧
                                                    SingularityLab.Geometry.SG29Spec.LengthMaxIn S C Γ a
                                                        (m + k * (b - m)) ∧
                                                      S.properTimeC2 Γ a (m + k * (b - m)) =
                                                          S.properTimeC2
                                                            (SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m) a b ∧
                                                        (∀ t ∈ Set.Icc a b,
                                                            SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m t =
                                                              Γ
                                                                (SingularityLab.Geometry.SG29Spec.geodesicTheta m k
                                                                  t)) ∧
                                                          ∀ (r s : ℝ),
                                                            a ≤ r →
                                                              r < s → s < m + k * (b - m) → ¬S.IsConjugateAlong Γ J r s
def SingularityLab.Geometry.SG30Spec.MainRoot30.{u_1, u_2} : {E : Type u_1} →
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
  SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn S ∧
    SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate S ∧
      SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate S
def SingularityLab.Geometry.SG30Spec.Cpw : Set SingularityLab.Geometry.Minkowski.E4 :=
{x | -2 < x 0 ∧ x 0 < 2 * Real.pi + 1}
def SingularityLab.Geometry.SG30Spec.gamT2 : ℝ → SingularityLab.Geometry.Minkowski.E4 :=
fun t => SingularityLab.Geometry.PlaneWave.gamT (2 * t)
def SingularityLab.Geometry.SG30Spec.PWLongerBlock : (ℝ → SingularityLab.Geometry.Minkowski.E4) → ℝ → Prop :=
fun γ a =>
  (∀ t ∈ Set.Icc a (2 * Real.pi), γ t ∈ SingularityLab.Geometry.SG30Spec.Cpw) ∧
    (∃ d,
        SingularityLab.Geometry.SG23Spec.Spw.IsPWFutureTimelikeC2 d a (2 * Real.pi) ∧
          d a = γ a ∧
            d (2 * Real.pi) = γ (2 * Real.pi) ∧
              (∀ t ∈ Set.Icc a (2 * Real.pi), d t ∈ SingularityLab.Geometry.SG30Spec.Cpw) ∧
                SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 γ a (2 * Real.pi) <
                  SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 d a (2 * Real.pi)) ∧
      ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.SG23Spec.Spw
          SingularityLab.Geometry.SG30Spec.Cpw γ a (2 * Real.pi)
def SingularityLab.Geometry.SG30Spec.ControlPWTimelike30 : Prop :=
IsOpen SingularityLab.Geometry.SG30Spec.Cpw ∧
  SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamT Set.univ 0 Real.pi ∧
    SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamT 0 (2 * Real.pi) =
        2 * Real.pi ∧
      SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamT (-1) (2 * Real.pi) =
          2 * Real.pi + 1 ∧
        SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamT 0 ∧
          SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamT (-1)
def SingularityLab.Geometry.SG30Spec.ControlPWNull30 : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamN Set.univ 0 Real.pi ∧
  SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamN 0 (2 * Real.pi) = 0 ∧
    SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamN (-1) (2 * Real.pi) = 0 ∧
      SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamN 0 ∧
        SingularityLab.Geometry.SG30Spec.PWLongerBlock SingularityLab.Geometry.PlaneWave.gamN (-1)
def SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30 : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.SG30Spec.gamT2 Set.univ 0 (Real.pi / 2) ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.SG30Spec.gamT2
          (SingularityLab.Geometry.vel SingularityLab.Geometry.SG30Spec.gamT2)
          (SingularityLab.Geometry.vel SingularityLab.Geometry.SG30Spec.gamT2) t =
        -4) ∧
    SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.SG30Spec.gamT2 0 Real.pi = 2 * Real.pi ∧
      (∀ t ∈ Set.Icc 0 Real.pi, SingularityLab.Geometry.SG30Spec.gamT2 t ∈ SingularityLab.Geometry.SG30Spec.Cpw) ∧
        (∃ d,
            SingularityLab.Geometry.SG23Spec.Spw.IsPWFutureTimelikeC2 d 0 Real.pi ∧
              d 0 = SingularityLab.Geometry.SG30Spec.gamT2 0 ∧
                d Real.pi = SingularityLab.Geometry.SG30Spec.gamT2 Real.pi ∧
                  (∀ t ∈ Set.Icc 0 Real.pi, d t ∈ SingularityLab.Geometry.SG30Spec.Cpw) ∧
                    2 * Real.pi < SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 d 0 Real.pi) ∧
          ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.SG23Spec.Spw
              SingularityLab.Geometry.SG30Spec.Cpw SingularityLab.Geometry.SG30Spec.gamT2 0 Real.pi
def SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30 : Prop :=
SingularityLab.Geometry.SG24Spec.NegativeEndConjugate ∧
  SingularityLab.Geometry.SG23Spec.Spw.properTimeC2 SingularityLab.Geometry.PlaneWave.gamT 0 Real.pi = Real.pi
def SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30 : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              have R :=
                SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                  (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ro;
              SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                  (SingularityLab.Geometry.SG29Spec.tlChain lam) 0 2 ∧
                ∃ k Γ J,
                  k = 2 ∧
                    SingularityLab.Geometry.HalfSpace.SH.IsMaximalSpacetimeGeodesic Γ J ∧
                      Set.Icc 0 3 ⊆ J ∧
                        SingularityLab.Geometry.HalfSpace.SH.CCPiece Γ 0 3 ∧
                          SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R Γ 0 3 ∧
                            SingularityLab.Geometry.HalfSpace.SH.properTimeC2 Γ 0 3 = 3 * lam ∧
                              ∀ (r s : ℝ),
                                0 ≤ r → r < s → s < 3 → ¬SingularityLab.Geometry.HalfSpace.SH.IsConjugateAlong Γ J r s
def SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30 : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              have R :=
                SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                  (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ro;
              SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                  (SingularityLab.Geometry.SG29Spec.nlChain Φ lam) 0 2 ∧
                SingularityLab.Geometry.HalfSpace.SH.properTimeC2 (SingularityLab.Geometry.SG29Spec.nlChain Φ lam) 0 2 =
                    0 ∧
                  ∃ k Γ J,
                    k = 2 ∧
                      SingularityLab.Geometry.HalfSpace.SH.IsMaximalSpacetimeGeodesic Γ J ∧
                        Set.Icc 0 3 ⊆ J ∧
                          SingularityLab.Geometry.HalfSpace.SH.CCPiece Γ 0 3 ∧
                            SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R Γ 0 3 ∧
                              SingularityLab.Geometry.HalfSpace.SH.properTimeC2 Γ 0 3 = 0 ∧
                                SingularityLab.Geometry.HalfSpace.SH.gA Γ (SingularityLab.Geometry.vel Γ)
                                      (SingularityLab.Geometry.vel Γ) 1 =
                                    0 ∧
                                  ¬SingularityLab.Geometry.HalfSpace.SH.TLPiece Γ 0 3 ∧
                                    ∀ (r s : ℝ),
                                      0 ≤ r →
                                        r < s → s < 3 → ¬SingularityLab.Geometry.HalfSpace.SH.IsConjugateAlong Γ J r s
def SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30 : Prop :=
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
                have Rm :=
                  SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.eMinus
                    (↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.TwoChart.H.symm 0)) rom;
                have Rp :=
                  SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.TwoChart.ePlus
                    (↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.TwoChart.H.symm 0)) rop;
                SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.TwoChart.S Rm
                    (SingularityLab.Geometry.SG29Spec.tcChain lam) 0 2 ∧
                  SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.TwoChart.S Rp
                      (SingularityLab.Geometry.SG29Spec.tcChain lam) 0 2 ∧
                    (∃ k Γ J,
                        k = 2 ∧
                          SingularityLab.Geometry.TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧
                            Set.Icc 0 3 ⊆ J ∧
                              SingularityLab.Geometry.TwoChart.S.CCPiece Γ 0 3 ∧
                                SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.TwoChart.S Rm Γ 0
                                    3 ∧
                                  SingularityLab.Geometry.TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam ∧
                                    ∀ (r s : ℝ),
                                      0 ≤ r →
                                        r < s → s < 3 → ¬SingularityLab.Geometry.TwoChart.S.IsConjugateAlong Γ J r s) ∧
                      ∃ k Γ J,
                        k = 2 ∧
                          SingularityLab.Geometry.TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧
                            Set.Icc 0 3 ⊆ J ∧
                              SingularityLab.Geometry.TwoChart.S.CCPiece Γ 0 3 ∧
                                SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.TwoChart.S Rp Γ 0
                                    3 ∧
                                  SingularityLab.Geometry.TwoChart.S.properTimeC2 Γ 0 3 = 3 * lam ∧
                                    ∀ (r s : ℝ),
                                      0 ≤ r →
                                        r < s → s < 3 → ¬SingularityLab.Geometry.TwoChart.S.IsConjugateAlong Γ J r s
@SingularityLab.Geometry.LorentzSpacetimeC2.pw3Props.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.PW3Props.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.conjugateScaleProps.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.ConjugateScaleProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.unitTLConjugateLongerIn.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.UnitTLConjugateLongerIn.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.nullConjugateLongerIn.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.NullConjugateLongerIn.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.causalConjugateLongerIn.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.CausalConjugateLongerIn.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.maximalCausalNoInteriorConjugate.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.MaximalCausalNoInteriorConjugate.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.spliceNoInteriorConjugate.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.SpliceNoInteriorConjugate.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot30.{u_1,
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
  @SingularityLab.Geometry.SG30Spec.MainRoot30.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
@SingularityLab.Geometry.familyStayIn.{u_1} : ∀ {X : Type u_1} [inst : TopologicalSpace.{u_1} X] [@T2Space.{u_1} X inst]
  [@SecondCountableTopology.{u_1} X inst], @SingularityLab.Geometry.SG30Spec.FamilyStayIn.{u_1} X inst
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_pos_of_timelike.{u_1,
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
  {σ : Real → X} {u v : Real} (huv : @LT.lt.{0} Real Real.instLT u v)
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S σ u v),
  @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ u v)
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_nonneg.{u_1,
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
  {σ : Real → X} {u v : Real} (huv : @LE.le.{0} Real Real.instLE u v),
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ u v)
@SingularityLab.Geometry.LorentzSpacetimeC2.covDA_comp_mul.{u_1,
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
  (S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7)
  (γ : Real → X) (J : Real → E) (l s : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S (fun (r : Real) => γ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l r))
      (fun (r : Real) => J (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l r)) s)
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
      l
      (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
        inst_7 S γ J (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s)))
@SingularityLab.Geometry.LorentzSpacetimeC2.riem_smul_smul.{u_1} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  (M : @SingularityLab.Geometry.LorentzMetricC2.{u_1} E inst inst_1) (x u v w : E) (l : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzMetricC2.riem.{u_1} E inst inst_1 M x u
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
        l v)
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
        l w))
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
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l l)
      (@SingularityLab.Geometry.LorentzMetricC2.riem.{u_1} E inst inst_1 M x u v w))
@SingularityLab.Geometry.LorentzSpacetimeC2.corr_stayIn.{u_1,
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
  (S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7)
  {C : Set.{u_2} X} (hC : @IsOpen.{u_2} X inst_3 C) {γ : Real → X} {I : Set.{0} Real} {V Z : Real → E} {a b : Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (hab : @LE.le.{0} Real Real.instLE a b)
  (hI : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b) I)
  (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I)
  (hZ : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ Z I)
  (hCγ :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X) C (γ t)),
  @Exists.{1} Real fun (δ : Real) =>
    And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
      (∀ (s : Real),
        @LT.lt.{0} Real Real.instLT (@abs.{0} Real Real.lattice Real.instAddGroup s) δ →
          ∀ (t : Real),
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@Set.Icc.{0} Real Real.instPreorder a b) t →
              @Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X) C
                (@SingularityLab.Geometry.LorentzSpacetimeC2.corrVar.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                  inst_5 inst_6 inst_7 S γ V Z s t))
@SingularityLab.Geometry.LorentzSpacetimeC2.corrVar_zero_field.{u_1,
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
  (S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7)
  (γ : Real → X) (V : Real → E) (s t : Real),
  @Eq.{u_2 + 1} X
    (@SingularityLab.Geometry.LorentzSpacetimeC2.corrVar.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ V
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      s t)
    (@SingularityLab.Geometry.LorentzSpacetimeC2.radialVar.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ V s t)
@SingularityLab.Geometry.LorentzSpacetimeC2.pwTL_comp_mul.{u_1,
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
  {c : Real → X} {u v μ : Real}
  (hμ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) μ)
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S c u v),
  @SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 S
    (fun (t : Real) => c (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) μ t))
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) u μ)
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) v μ)
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_mul.{u_1,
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
  (S : @SingularityLab.Geometry.LorentzSpacetimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7)
  (σ : Real → X) {μ : Real}
  (hμ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) μ)
  (u v : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S (fun (t : Real) => σ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) μ t))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) u
        μ)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) v
        μ))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ u v)
SingularityLab.Geometry.SG30Spec.controlPWTimelike30 : SingularityLab.Geometry.SG30Spec.ControlPWTimelike30
SingularityLab.Geometry.SG30Spec.controlPWNull30 : SingularityLab.Geometry.SG30Spec.ControlPWNull30
SingularityLab.Geometry.SG30Spec.controlPWNonUnit30 : SingularityLab.Geometry.SG30Spec.ControlPWNonUnit30
SingularityLab.Geometry.SG30Spec.controlPWEndpoint30 : SingularityLab.Geometry.SG30Spec.ControlPWEndpoint30
SingularityLab.Geometry.SG30Spec.controlSHTLNoConj30 : SingularityLab.Geometry.SG30Spec.ControlSHTLNoConj30
SingularityLab.Geometry.SG30Spec.controlSHNullNoConj30 : SingularityLab.Geometry.SG30Spec.ControlSHNullNoConj30
SingularityLab.Geometry.SG30Spec.controlTwoChartNoConj30 : SingularityLab.Geometry.SG30Spec.ControlTwoChartNoConj30
```


（封存后补记：本附录与 SG30 core 内 SG30_N 版本相同的生成内容；本行为 D 后追加说明。）
