# SG-24 完整类型附录（自动生成自 `logs/sg24_run2/audit.log`）

审计结论行：

- `SG-ELISIONS: 188 public constants with ⋯ in the default print: 181 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 239 SingularityLab modules in the import closure, 6843 constants checked (5147 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-24 modules 117 constants across 11 modules; 44 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: 44, all on the reuse list; Lorentz/LeviCivita algebra constants: 70); 26 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls (23 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-23 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 1 bridge constants reach no old smooth variation / non-maximality / focal / index-form / flow / exp / causal / HP module; 6 constructions and 17 C1 targets/blocks/inputs store no SG-24 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 45 positive calls`
- `SG-REG-INPUT PASS: 7 general SG-24 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 94 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23 or SG-24 property-block / LocRep / famC / radial-family / energy / proper-time / index / corrector premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is 3 C1Along binders (single-piece and splice targets); the conjugacy input is the pure C² predicate or the actual Jacobi witness`
- `SG-AUDIT-LOCAL PASS: 28 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-24 新增 11 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.C2ConjDefs`（5 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → Set ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.conjBump`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.conjEps`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.conjCorrector`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → (ℝ → E) → ℝ → ℝ → ℝ → ℝ → E
```

### 模块 `SingularityLab.Geometry.SG24Spec`（11 项）

#### `SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.JacobiTangentAffine`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.ConjugateLonger`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.SpliceProps`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG24Spec.ConjugateBridge`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [Fact (Module.finrank ℝ E = 4)] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.JacobiParallelC1`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.TimelikeSplice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop
```

#### `SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → ℝ → ℝ → ℝ → Prop
```

### 模块 `SingularityLab.Geometry.SG24CtlSpec`（6 项）

#### `SingularityLab.Geometry.SG24Spec.jPW`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.SG24Spec.NegativeEndConjugate`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG24Spec.famPW`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.SG24Spec.ControlPWConjugate`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

### 模块 `SingularityLab.Geometry.C2ConjAlong`（10 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∃ c d,
          ∀ t ∈ I,
            S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t = c ∧
              S.gA γ (SingularityLab.Geometry.vel γ) J t = c * t + d
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t : ℝ},
      t ∈ I → ∃ ρ > 0, Set.Ioo (t - ρ) (t + ρ) ⊆ I ∧ ∀ s ∈ Set.Ioo (t - ρ) (t + ρ), γ s ∈ (chartAt E (γ t)).source
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {f f' : ℝ → E}
  {K : Set ℝ}, IsOpen K → ∀ {t : ℝ}, t ∈ K → (∀ s ∈ K, HasDerivAt f (f' s) s) → ContinuousOn f' K → ContDiffAt ℝ 1 f t
```

#### `SingularityLab.Geometry.jacobiTangentAffine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.JacobiTangentAffine
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ t₁ : ℝ},
      t₀ ∈ I →
        t₁ ∈ I →
          t₀ < t₁ →
            ∀ {J : ℝ → E},
              S.IsJacobiAlong γ J I →
                J t₀ = 0 →
                  S.covDA γ J t₀ ≠ 0 →
                    J t₁ = 0 →
                      (∀ t ∈ I,
                          S.gA γ (SingularityLab.Geometry.vel γ) J t = 0 ∧
                            S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t = 0) ∧
                        S.covDA γ J t₁ ≠ 0 ∧
                          (S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₁ < 0 →
                            0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
```

#### `SingularityLab.Geometry.conjugateOrthogonal`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {P : ℝ → E}, S.IsParallelAlong γ P I → SingularityLab.Geometry.C1Along γ P I
```

#### `SingularityLab.Geometry.jacobiParallelC1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.JacobiParallelC1
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {J : ℝ → E}, S.IsJacobiAlong γ J I → SingularityLab.Geometry.C1Along γ J I
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → S.IsJacobiAlong γ (fun x => 0) I ∧ ∀ t ∈ I, S.covDA γ (fun x => 0) t = 0
```

### 模块 `SingularityLab.Geometry.C2ConjIndex`（20 项）

#### `SingularityLab.Geometry.rep_fsmul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (e : OpenPartialHomeomorph X E) (γ : ℝ → X)
  (f : ℝ → ℝ) (V : ℝ → E),
  (SingularityLab.Geometry.rep e γ fun t => f t • V t) = fun t => f t • SingularityLab.Geometry.rep e γ V t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (ε : ℝ),
  S.riemA γ (fun r => V r + ε • W r) (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t =
    S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t +
      ε • S.riemA γ W (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t
```

#### `SingularityLab.Geometry.contDiff_conjBump`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ t₁ b : ℝ), ContDiff ℝ 1 (SingularityLab.Geometry.conjBump t₀ t₁ b)
```

#### `SingularityLab.Geometry.rep_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (e : OpenPartialHomeomorph X E) (γ : ℝ → X)
  (V W : ℝ → E) (ε : ℝ),
  (SingularityLab.Geometry.rep e γ fun t => V t + ε • W t) = fun t =>
    SingularityLab.Geometry.rep e γ V t + ε • SingularityLab.Geometry.rep e γ W t
```

#### `SingularityLab.Geometry.c1Along_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {I : Set ℝ} {W : ℝ → E},
  SingularityLab.Geometry.C1Along γ W I → ∀ (ε : ℝ), SingularityLab.Geometry.C1Along γ (fun t => ε • W t) I
```

#### `SingularityLab.Geometry.brokenJacobiIndex`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {f : ℝ → ℝ} {V : ℝ → E} {t : ℝ},
  DifferentiableAt ℝ f t →
    SingularityLab.Geometry.AlongDiffAt γ V t → S.covDA γ (fun r => f r • V r) t = deriv f t • V t + f t • S.covDA γ V t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V W : ℝ → E},
      SingularityLab.Geometry.C1Along γ V I →
        SingularityLab.Geometry.C1Along γ W I →
          ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ I → IntervalIntegrable (S.bilinDensity γ V W) MeasureTheory.volume a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {W : ℝ → E} {t : ℝ} (ε : ℝ),
  S.riemA γ (fun r => ε • W r) (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t =
    ε • S.riemA γ W (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E},
      SingularityLab.Geometry.C1Along γ V I →
        ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ I → IntervalIntegrable (S.indexDensity γ V) MeasureTheory.volume a b
```

#### `SingularityLab.Geometry.conjCorrector.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (P : ℝ → E) (t₀ t₁ b t : ℝ),
  SingularityLab.Geometry.conjCorrector P t₀ t₁ b t = SingularityLab.Geometry.conjBump t₀ t₁ b t • P t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J W : ℝ → E} {t : ℝ},
      t ∈ I →
        S.JacobiAt γ J t →
          SingularityLab.Geometry.AlongDiffAt γ W t → HasDerivAt (S.gA γ (S.covDA γ J) W) (S.bilinDensity γ J W t) t
```

#### `SingularityLab.Geometry.c1Along_fsmul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {I : Set ℝ} {f : ℝ → ℝ} {V : ℝ → E},
  ContDiff ℝ 1 f → SingularityLab.Geometry.C1Along γ V I → SingularityLab.Geometry.C1Along γ (fun t => f t • V t) I
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {W : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.AlongDiffAt γ W t →
    ∀ (ε : ℝ), S.indexDensity γ (fun r => ε • W r) t = ε ^ 2 * S.indexDensity γ W t
```

#### `SingularityLab.Geometry.conjBump.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ t₁ b t : ℝ), SingularityLab.Geometry.conjBump t₀ t₁ b t = (t - t₀) * (b - t) / ((t₁ - t₀) * (b - t₁))
```

#### `SingularityLab.Geometry.c1Along_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E},
  SingularityLab.Geometry.C1Along γ V I →
    SingularityLab.Geometry.C1Along γ W I → ∀ (ε : ℝ), SingularityLab.Geometry.C1Along γ (fun t => V t + ε • W t) I
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.AlongDiffAt γ V t →
    SingularityLab.Geometry.AlongDiffAt γ W t →
      ∀ (ε : ℝ),
        S.indexDensity γ (fun r => V r + ε • W r) t =
          S.indexDensity γ V t + 2 * ε * S.bilinDensity γ V W t + ε ^ 2 * S.indexDensity γ W t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ),
  S.bilinDensity γ V W t =
    S.gA γ (S.covDA γ V) (S.covDA γ W) t -
      S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) W t
```

#### `SingularityLab.Geometry.C1Along.alongDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E},
  SingularityLab.Geometry.C1Along γ V I → ∀ {t : ℝ}, t ∈ I → SingularityLab.Geometry.AlongDiffAt γ V t
```

### 模块 `SingularityLab.Geometry.C2ConjFree`（3 项）

#### `SingularityLab.Geometry.timelikeSplice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.TimelikeSplice
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ},
  S.IsSpacetimeGeodesic γ I →
    SingularityLab.Geometry.C1Along γ V I →
      0 < η →
        Set.Icc L R ⊆ I →
          S.RadialBox γ V η L R →
            ∀ {a b : ℝ},
              L < a →
                b < R →
                  a < b →
                    (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                      (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                        (∀ t ∈ Set.Icc a b, S.gA γ V (SingularityLab.Geometry.vel γ) t = 0) →
                          SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps S γ V a b η
```

#### `SingularityLab.Geometry.timelikeFreeVariation`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation
```

### 模块 `SingularityLab.Geometry.C2ConjMain`（9 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} (a b : ℝ), S.indexForm γ (fun x => 0) a b = 0
```

#### `SingularityLab.Geometry.rep_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (e : OpenPartialHomeomorph X E) (γ : ℝ → X),
  (SingularityLab.Geometry.rep e γ fun x => 0) = fun x => 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      Set.Icc a b ⊆ I →
        (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
          (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) → S.IsFutureTimelikeC1On γ a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {a b : ℝ},
  a ≤ b →
    (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
      S.properTimeC2 γ a b = b - a
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {t : ℝ}, S.indexDensity γ (fun x => 0) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} (s : ℝ), S.radialSlice γ (fun x => 0) s = γ
```

#### `SingularityLab.Geometry.c1Along_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {I : Set ℝ},
  SingularityLab.Geometry.C1Along γ (fun x => 0) I
```

#### `SingularityLab.Geometry.conjugateLonger`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))],
  SingularityLab.Geometry.SG24Spec.ConjugateLonger
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {t : ℝ}, S.covDA γ (fun x => 0) t = 0
```

### 模块 `SingularityLab.Geometry.C2ConjCtlPW`（25 项）

#### `SingularityLab.Geometry.PlaneWave.radialSlice_jPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.radialSlice SingularityLab.Geometry.PlaneWave.gamT
      SingularityLab.Geometry.SG24Spec.jPW s =
    SingularityLab.Geometry.SG24Spec.famPW s
```

#### `SingularityLab.Geometry.PlaneWave.future_famPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.IsFutureVecC2 (SingularityLab.Geometry.SG24Spec.famPW s t)
    (SingularityLab.Geometry.PlaneWave.vT + (s * Real.cos t) • SingularityLab.Geometry.Minkowski.ev 2)
```

#### `SingularityLab.Geometry.controlPWConjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.ControlPWConjugate
```

#### `SingularityLab.Geometry.PlaneWave.jPW_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.jPW 0 = 0
```

#### `SingularityLab.Geometry.PlaneWave.pw_unit`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamT
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT) t =
    -1
```

#### `SingularityLab.Geometry.PlaneWave.energy_jPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.energyDensity SingularityLab.Geometry.PlaneWave.gamT
      SingularityLab.Geometry.SG24Spec.jPW s t =
    -1 + s ^ 2 * Real.cos (2 * t)
```

#### `SingularityLab.Geometry.PlaneWave.covDA_jPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.covDA SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW
      t =
    Real.cos t • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {f : ℝ → ℝ} {t : ℝ},
  DifferentiableAt ℝ f t →
    SingularityLab.Geometry.AlongDiffAt SingularityLab.Geometry.PlaneWave.gamT
      (fun r => f r • SingularityLab.Geometry.Minkowski.ev 2) t
```

#### `SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x v : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.SG23Spec.Spw.IsFutureVecC2 x v ↔
    ((SingularityLab.Geometry.PlaneWave.g (fun x => 2) x) (SingularityLab.Geometry.PlaneWave.tau (fun x => 2) x)) v < 0
```

#### `SingularityLab.Geometry.PlaneWave.jPW_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG23Spec.Spw.IsJacobiAlong SingularityLab.Geometry.PlaneWave.gamT
  SingularityLab.Geometry.SG24Spec.jPW Set.univ
```

#### `SingularityLab.Geometry.SG24Spec.jPW.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.SG24Spec.jPW t = Real.sin t • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.PlaneWave.famPW_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  SingularityLab.Geometry.SG24Spec.famPW s t =
    SingularityLab.Geometry.PlaneWave.gamT t + s • SingularityLab.Geometry.SG24Spec.jPW t
```

#### `SingularityLab.Geometry.PlaneWave.vel_famPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  SingularityLab.Geometry.vel (SingularityLab.Geometry.SG24Spec.famPW s) t =
    SingularityLab.Geometry.PlaneWave.vT + (s * Real.cos t) • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.PlaneWave.ev_two_ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.ev 2 ≠ 0
```

#### `SingularityLab.Geometry.PlaneWave.pw_conj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamT Set.univ 0 Real.pi
```

#### `SingularityLab.Geometry.PlaneWave.pw_fut`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.IsFutureVecC2 (SingularityLab.Geometry.PlaneWave.gamT t)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT t)
```

#### `SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  HasDerivAt (SingularityLab.Geometry.SG24Spec.famPW s)
    (SingularityLab.Geometry.PlaneWave.vT + (s * Real.cos t) • SingularityLab.Geometry.Minkowski.ev 2) t
```

#### `SingularityLab.Geometry.SG24Spec.famPW.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  SingularityLab.Geometry.SG24Spec.famPW s t =
    SingularityLab.Geometry.PlaneWave.gamT t + (s * Real.sin t) • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.negativeEndConjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.NegativeEndConjugate
```

#### `SingularityLab.Geometry.PlaneWave.riemA_jPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.riemA SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT) t =
    SingularityLab.Geometry.SG24Spec.jPW t
```

#### `SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {p V : SingularityLab.Geometry.Minkowski.E4},
  V 0 = 0 → (SingularityLab.Geometry.PlaneWave.metric (fun x => 2) ⋯).IsGeodesic (fun s => p + s • V) Set.univ
```

#### `SingularityLab.Geometry.PlaneWave.riemA_pw_e2`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (c : ℝ → ℝ) (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.riemA SingularityLab.Geometry.PlaneWave.gamT
      (fun r => c r • SingularityLab.Geometry.Minkowski.ev 2)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT) t =
    c t • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.PlaneWave.covDA_pw_e2`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {f : ℝ → ℝ} {f' t : ℝ},
  HasDerivAt f f' t →
    SingularityLab.Geometry.SG23Spec.Spw.covDA SingularityLab.Geometry.PlaneWave.gamT
        (fun r => f r • SingularityLab.Geometry.Minkowski.ev 2) t =
      f' • SingularityLab.Geometry.Minkowski.ev 2
```

#### `SingularityLab.Geometry.PlaneWave.radialVar_jPW`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s t : ℝ),
  s ∈
      SingularityLab.Geometry.SG23Spec.Spw.radialDom SingularityLab.Geometry.PlaneWave.gamT
        SingularityLab.Geometry.SG24Spec.jPW t ∧
    SingularityLab.Geometry.SG23Spec.Spw.radialVar SingularityLab.Geometry.PlaneWave.gamT
        SingularityLab.Geometry.SG24Spec.jPW s t =
      SingularityLab.Geometry.SG24Spec.famPW s t
```

#### `SingularityLab.Geometry.PlaneWave.jPW_pi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.jPW Real.pi = 0
```

### 模块 `SingularityLab.Geometry.C2ConjCtlTwo`（1 项）

#### `SingularityLab.Geometry.controlTwoChartSplice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice
```

### 模块 `SingularityLab.Geometry.C2ConjCtlHalf`（3 项）

#### `SingularityLab.Geometry.negativeFlatNoConjugate.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀
  (motive :
    SingularityLab.Geometry.HalfSpace.SH.IsConjugateAlong SingularityLab.Geometry.HalfSpace.gammaH Set.univ 0 1 → Prop)
  (x : SingularityLab.Geometry.HalfSpace.SH.IsConjugateAlong SingularityLab.Geometry.HalfSpace.gammaH Set.univ 0 1),
  (∀ (left : SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic SingularityLab.Geometry.HalfSpace.gammaH Set.univ)
      (left_1 : 0 ∈ Set.univ) (left_2 : 1 ∈ Set.univ) (left_3 : 0 < 1) (w : ℝ → SingularityLab.Geometry.HalfSpace.E4)
      (hJ : SingularityLab.Geometry.HalfSpace.SH.IsJacobiAlong SingularityLab.Geometry.HalfSpace.gammaH w Set.univ)
      (h0 : w 0 = 0) (hP : SingularityLab.Geometry.HalfSpace.SH.covDA SingularityLab.Geometry.HalfSpace.gammaH w 0 ≠ 0)
      (h1 : w 1 = 0), motive ⋯) →
    motive x
```

#### `SingularityLab.Geometry.negativeFlatNoConjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate
```

#### `SingularityLab.Geometry.flat_jacobi_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {J : ℝ → SingularityLab.Geometry.HalfSpace.E4},
  SingularityLab.Geometry.HalfSpace.SH.IsJacobiAlong SingularityLab.Geometry.HalfSpace.gammaH J Set.univ →
    J 0 = 0 →
      J 1 = 0 →
        (∀ (t : ℝ), J t = 0) ∧
          SingularityLab.Geometry.HalfSpace.SH.covDA SingularityLab.Geometry.HalfSpace.gammaH J 0 = 0
```

### 模块 `SingularityLab.Geometry.C2ConjBridge`（3 项）

#### `SingularityLab.Geometry.conjugateBridge`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)], SingularityLab.Geometry.SG24Spec.ConjugateBridge
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
  S.IsConjugateAlong γ I a b =
    (S.IsSpacetimeGeodesic γ I ∧
      a ∈ I ∧ b ∈ I ∧ a < b ∧ ∃ J, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
  S.IsConjugateAlong γ I a b =
    (S.IsSpacetimeGeodesic γ I ∧
      a ∈ I ∧ b ∈ I ∧ a < b ∧ ∃ J, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0)
```

## 2. 全库默认打印中的 `⋯` 逐项分类（188 个公开常量）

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

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-24 名称不含撇号的全部 88 个声明的 `#print axioms`（名称含撇号的 0 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-24 输入构造（`conjBump`、`conjCorrector`、`conjEps`、C² `IsConjugateAlong`、`indexBilin`、内部 `bilinDensity`）与 C1 目标/性质块/控制输入（`ConjugateBridge`、`JacobiParallelC1`、`JacobiTangentAffine`、`ConjugateOrthogonal`、`BrokenJacobiIndex`、`ProperTimeFreeProps`、`TimelikeFreeVariation`、`SpliceProps`、`TimelikeSplice`、`PiecewiseLongerProps`、`ConjugateLonger`、`jPW`、`famPW`、`ControlPWConjugate`、`NegativeEndConjugate`、`ControlTwoChartSplice`、`NegativeFlatNoConjugate`）的完整 `#print`；一般共轭主根、broken-Jacobi 指数、不固定端点单片长度与拼接、正交/仿射/C¹ 各关键引理、平面波/双图/平直控制与关键控制引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.C2ConjDefs declares 5 constants
[dep-mod] SingularityLab.Geometry.C2ConjAlong declares 10 constants
[dep-mod] SingularityLab.Geometry.C2ConjIndex declares 21 constants
[dep-mod] SingularityLab.Geometry.C2ConjFree declares 3 constants
[dep-mod] SingularityLab.Geometry.C2ConjMain declares 9 constants
[dep-mod] SingularityLab.Geometry.C2ConjCtlPW declares 25 constants
[dep-mod] SingularityLab.Geometry.C2ConjCtlTwo declares 1 constants
[dep-mod] SingularityLab.Geometry.C2ConjCtlHalf declares 3 constants
[dep-mod] SingularityLab.Geometry.C2ConjBridge declares 5 constants
[dep-mod] SingularityLab.Geometry.SG24Spec declares 13 constants
[dep-mod] SingularityLab.Geometry.SG24CtlSpec declares 22 constants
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
SG-DEP PASS: SG-24 modules 117 constants across 11 modules; 44 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth second/length variation / non-maximality / conjugate / exp / control / bridge / HP constant (frozen metric-independent tools reached: 44, all on the reuse list; Lorentz/LeviCivita algebra constants: 70); 26 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave controls (23 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-23 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 1 bridge constants reach no old smooth variation / non-maximality / focal / index-form / flow / exp / causal / HP module; 6 constructions and 17 C1 targets/blocks/inputs store no SG-24 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 45 positive calls
[reg-input] target SingularityLab.Geometry.SG24Spec.ConjugateLonger (closed by SingularityLab.Geometry.conjugateLonger)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (a✝⁶ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁵ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁴ : a ≤ t₀)  [order of the parameters (degenerate first piece allowed)]
  (a✝³ : t₁ < b)  [order of the endpoints]
  (a✝² : S.IsConjugateAlong γ I t₀ t₁)  [C² point-point conjugacy (pure geometric input definition)]
  (a✝¹ : ∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1)  [data]
  (a✝ : ∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t))  [data]
[reg-input] target SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex (closed by SingularityLab.Geometry.brokenJacobiIndex)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (b : ℝ)  [data]
  (J : ℝ → E)  [data]
  (P : ℝ → E)  [data]
  (a✝¹¹ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝¹⁰ : t₀ ∈ I)  [membership]
  (a✝⁹ : b ∈ I)  [membership]
  (a✝⁸ : t₀ < t₁)  [order of the endpoints]
  (a✝⁷ : t₁ < b)  [order of the endpoints]
  (a✝⁶ : S.IsJacobiAlong γ J I)  [actual C² Jacobi field (conjugate witness data)]
  (a✝⁵ : J t₀ = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝⁴ : S.covDA γ J t₀ ≠ 0)  [nontriviality D_tJ(t₀) ≠ 0]
  (a✝³ : J t₁ = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝² : S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₁ < 0)  [order of the endpoints]
  (a✝¹ : S.IsParallelAlong γ P I)  [actual parallel field (construction data)]
  (a✝ : P t₁ = -S.covDA γ J t₁)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
[reg-input] target SingularityLab.Geometry.SG24Spec.TimelikeSplice (closed by SingularityLab.Geometry.timelikeSplice)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (V₁ : ℝ → E)  [data]
  (V₂ : ℝ → E)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝¹² : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝¹¹ : a < m)  [order of the endpoints]
  (a✝¹⁰ : m < b)  [order of the endpoints]
  (a✝⁹ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝⁸ : SingularityLab.Geometry.C1Along γ V₁ I)  [C1Along: fixed preferred-chart representative C¹ (the only field regularity)]
  (a✝⁷ : SingularityLab.Geometry.C1Along γ V₂ I)  [C1Along: fixed preferred-chart representative C¹ (the only field regularity)]
  (a✝⁶ : ∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1)  [data]
  (a✝⁵ : ∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t))  [data]
  (a✝⁴ : ∀ t ∈ Set.Icc a m, S.gA γ V₁ (SingularityLab.Geometry.vel γ) t = 0)  [data]
  (a✝³ : ∀ t ∈ Set.Icc m b, S.gA γ V₂ (SingularityLab.Geometry.vel γ) t = 0)  [data]
  (a✝² : V₁ a = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝¹ : V₁ m = V₂ m)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝ : V₂ b = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
[reg-input] target SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation (closed by SingularityLab.Geometry.timelikeFreeVariation)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (V : ℝ → E)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁶ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁵ : a < b)  [order of the endpoints]
  (a✝⁴ : Set.Icc a b ⊆ I)  [order of the parameters (degenerate first piece allowed)]
  (a✝³ : SingularityLab.Geometry.C1Along γ V I)  [C1Along: fixed preferred-chart representative C¹ (the only field regularity)]
  (a✝² : ∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1)  [data]
  (a✝¹ : ∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t))  [data]
  (a✝ : ∀ t ∈ Set.Icc a b, S.gA γ V (SingularityLab.Geometry.vel γ) t = 0)  [data]
[reg-input] target SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal (closed by SingularityLab.Geometry.conjugateOrthogonal)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (J : ℝ → E)  [data]
  (a✝⁷ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁶ : t₀ ∈ I)  [membership]
  (a✝⁵ : t₁ ∈ I)  [membership]
  (a✝⁴ : t₀ < t₁)  [order of the endpoints]
  (a✝³ : S.IsJacobiAlong γ J I)  [actual C² Jacobi field (conjugate witness data)]
  (a✝² : J t₀ = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝¹ : S.covDA γ J t₀ ≠ 0)  [nontriviality D_tJ(t₀) ≠ 0]
  (a✝ : J t₁ = 0)  [equality of data (unit speed / zero values / junction match / P(t₁) = −D_tJ(t₁))]
[reg-input] target SingularityLab.Geometry.SG24Spec.JacobiParallelC1 (closed by SingularityLab.Geometry.jacobiParallelC1)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (J : ℝ → E)  [data]
  (P : ℝ → E)  [data]
  (a✝ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
[reg-input] target SingularityLab.Geometry.SG24Spec.JacobiTangentAffine (closed by SingularityLab.Geometry.jacobiTangentAffine)
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (J : ℝ → E)  [data]
  (a✝¹ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝ : S.IsJacobiAlong γ J I)  [actual C² Jacobi field (conjugate witness data)]
[reg-input] C1Along := fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X] γ V
    I =>
  ∀ t ∈ I, ContDiffAt ℝ 1 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t
[reg-input] control SingularityLab.Geometry.controlPWConjugate :
  SingularityLab.Geometry.SG24Spec.ControlPWConjugate
[reg-input] control SingularityLab.Geometry.negativeEndConjugate :
  SingularityLab.Geometry.SG24Spec.NegativeEndConjugate
[reg-input] control SingularityLab.Geometry.controlTwoChartSplice :
  SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice
[reg-input] control SingularityLab.Geometry.negativeFlatNoConjugate :
  SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate
SG-REG-INPUT PASS: 7 general SG-24 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 94 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22, SG-23 or SG-24 property-block / LocRep / famC / radial-family / energy / proper-time / index / corrector premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only field regularity is 3 C1Along binders (single-piece and splice targets); the conjugacy input is the pure C² predicate or the actual Jacobi witness
'SingularityLab.Geometry.conjBump' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.conjCorrector' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.conjEps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.jacobiParallelC1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.jacobiTangentAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.conjugateOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.rep_fsmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.rep_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.c1Along_fsmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.c1Along_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.c1Along_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.C1Along.alongDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.contDiff_conjBump' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.brokenJacobiIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.timelikeFreeVariation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.timelikeSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.rep_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.c1Along_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.conjugateLonger' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.covDA_pw_e2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.riemA_pw_e2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.alongDiffAt_pw_e2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.covDA_jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.riemA_jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.jPW_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.ev_two_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.jPW_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.jPW_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_fut' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.isFutureVecC2_pw' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.famPW_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.radialVar_jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.radialSlice_jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.hasDerivAt_famPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.vel_famPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.energy_jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.future_famPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.controlPWConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.negativeEndConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.controlTwoChartSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.flat_jacobi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.negativeFlatNoConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.conjugateBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ConjugateBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.JacobiParallelC1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.JacobiTangentAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.SpliceProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.TimelikeSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ConjugateLonger' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.jPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.famPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ControlPWConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.NegativeEndConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.conjBump : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun t₀ t₁ b t => (t - t₀) * (b - t) / ((t₁ - t₀) * (b - t₁))
def SingularityLab.Geometry.conjCorrector.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → (ℝ → E) → ℝ → ℝ → ℝ → ℝ → E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] P t₀ t₁ b t => SingularityLab.Geometry.conjBump t₀ t₁ b t • P t
def SingularityLab.Geometry.conjEps : ℝ → ℝ → ℝ :=
fun α β => α / (|β| + 1)
def SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → Set ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ I a b =>
  S.IsSpacetimeGeodesic γ I ∧ a ∈ I ∧ b ∈ I ∧ a < b ∧ ∃ J, S.IsJacobiAlong γ J I ∧ J a = 0 ∧ S.covDA γ J a ≠ 0 ∧ J b = 0
def SingularityLab.Geometry.LorentzSpacetimeC2.indexBilin.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ V W a b =>
  ∫ (t : ℝ) in a..b,
    S.gA γ (S.covDA γ V) (S.covDA γ W) t -
      S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) W t
def SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ V W t =>
  S.gA γ (S.covDA γ V) (S.covDA γ W) t -
    S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) W t
def SingularityLab.Geometry.SG24Spec.ConjugateBridge.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [Fact (Module.finrank ℝ E = 4)] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    [Fact (Module.finrank ℝ E = 4)] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (I : Set ℝ) (a b : ℝ),
    S.IsConjugateAlong γ I a b ↔ S.toC2.IsConjugateAlong γ I a b
def SingularityLab.Geometry.SG24Spec.JacobiParallelC1.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I →
      (S.IsJacobiAlong γ J I → SingularityLab.Geometry.C1Along γ J I) ∧
        (S.IsParallelAlong γ P I → SingularityLab.Geometry.C1Along γ P I)
def SingularityLab.Geometry.SG24Spec.JacobiTangentAffine.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (J : ℝ → E),
    S.IsSpacetimeGeodesic γ I →
      S.IsJacobiAlong γ J I →
        ∃ c d,
          ∀ t ∈ I,
            S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t = c ∧
              S.gA γ (SingularityLab.Geometry.vel γ) J t = c * t + d
def SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ : ℝ) (J : ℝ → E),
    S.IsSpacetimeGeodesic γ I →
      t₀ ∈ I →
        t₁ ∈ I →
          t₀ < t₁ →
            S.IsJacobiAlong γ J I →
              J t₀ = 0 →
                S.covDA γ J t₀ ≠ 0 →
                  J t₁ = 0 →
                    (∀ t ∈ I,
                        S.gA γ (SingularityLab.Geometry.vel γ) J t = 0 ∧
                          S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t = 0) ∧
                      S.covDA γ J t₁ ≠ 0 ∧
                        (S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₁ < 0 →
                          0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
def SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (t₀ t₁ b : ℝ) (J P : ℝ → E),
    S.IsSpacetimeGeodesic γ I →
      t₀ ∈ I →
        b ∈ I →
          t₀ < t₁ →
            t₁ < b →
              S.IsJacobiAlong γ J I →
                J t₀ = 0 →
                  S.covDA γ J t₀ ≠ 0 →
                    J t₁ = 0 →
                      S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₁ < 0 →
                        S.IsParallelAlong γ P I →
                          P t₁ = -S.covDA γ J t₁ →
                            0 < S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
                              0 <
                                  SingularityLab.Geometry.conjEps (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
                                    (S.indexForm γ (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₀ t₁ +
                                      S.indexForm γ (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₁ b) ∧
                                SingularityLab.Geometry.C1Along γ J I ∧
                                  SingularityLab.Geometry.C1Along γ P I ∧
                                    SingularityLab.Geometry.C1Along γ (SingularityLab.Geometry.conjCorrector P t₀ t₁ b)
                                        I ∧
                                      (∀ t ∈ I,
                                          S.gA γ J (SingularityLab.Geometry.vel γ) t = 0 ∧
                                            S.gA γ (SingularityLab.Geometry.conjCorrector P t₀ t₁ b)
                                                (SingularityLab.Geometry.vel γ) t =
                                              0) ∧
                                        SingularityLab.Geometry.conjCorrector P t₀ t₁ b t₀ = 0 ∧
                                          SingularityLab.Geometry.conjCorrector P t₀ t₁ b b = 0 ∧
                                            SingularityLab.Geometry.conjCorrector P t₀ t₁ b t₁ = P t₁ ∧
                                              S.indexForm γ J t₀ t₁ = 0 ∧
                                                S.indexBilin γ J (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₀
                                                      t₁ =
                                                    -S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ ∧
                                                  ∀ (ε : ℝ),
                                                    S.indexForm γ
                                                            (fun t =>
                                                              J t +
                                                                ε • SingularityLab.Geometry.conjCorrector P t₀ t₁ b t)
                                                            t₀ t₁ +
                                                          S.indexForm γ
                                                            (fun t =>
                                                              ε • SingularityLab.Geometry.conjCorrector P t₀ t₁ b t)
                                                            t₁ b =
                                                        -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
                                                          ε ^ 2 *
                                                            (S.indexForm γ
                                                                (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₀
                                                                t₁ +
                                                              S.indexForm γ
                                                                (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₁
                                                                b) ∧
                                                      (ε =
                                                          SingularityLab.Geometry.conjEps
                                                            (S.gA γ (S.covDA γ J) (S.covDA γ J) t₁)
                                                            (S.indexForm γ
                                                                (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₀
                                                                t₁ +
                                                              S.indexForm γ
                                                                (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₁
                                                                b) →
                                                        -2 * ε * S.gA γ (S.covDA γ J) (S.covDA γ J) t₁ +
                                                            ε ^ 2 *
                                                              (S.indexForm γ
                                                                  (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₀
                                                                  t₁ +
                                                                S.indexForm γ
                                                                  (SingularityLab.Geometry.conjCorrector P t₀ t₁ b) t₁
                                                                  b) <
                                                          0)
def SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → (ℝ → E) → ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ V a b η =>
  ∃ δ,
    0 < δ ∧
      δ < η ∧
        (∀ s ∈ Set.Icc (-δ) δ, S.IsFutureTimelikeC1On (S.radialSlice γ V s) a b) ∧
          S.properTimeC2 (S.radialSlice γ V 0) a b = b - a ∧
            ∃ L₁,
              (∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt (fun σ => S.properTimeC2 (S.radialSlice γ V σ) a b) (L₁ s) s) ∧
                L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexForm γ V a b) 0
def SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V : ℝ → E) (a b : ℝ),
    S.IsSpacetimeGeodesic γ I →
      a < b →
        Set.Icc a b ⊆ I →
          SingularityLab.Geometry.C1Along γ V I →
            (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
              (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                (∀ t ∈ Set.Icc a b, S.gA γ V (SingularityLab.Geometry.vel γ) t = 0) →
                  ∃ η L R,
                    0 < η ∧
                      L < a ∧
                        b < R ∧
                          Set.Ioo L R ⊆ I ∧
                            SingularityLab.Geometry.SG23Spec.RadialFamilyProps S γ V η L R ∧
                              SingularityLab.Geometry.SG23Spec.RadialJacobiProps S γ V η L R ∧
                                SingularityLab.Geometry.SG23Spec.EnergyProps S γ V a b η L R ∧
                                  SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps S γ V a b η
def SingularityLab.Geometry.SG24Spec.SpliceProps.{u_1, u_2} : {E : Type u_1} →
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
                      (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ V₁ V₂ a m b δ =>
  0 < δ ∧
    (∀ s ∈ Set.Icc (-δ) δ,
        S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧ S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b) ∧
      S.properTimeC2 (S.radialSlice γ V₁ 0) a m + S.properTimeC2 (S.radialSlice γ V₂ 0) m b = b - a ∧
        ∃ Λ₁,
          (∀ s ∈ Set.Ioo (-δ) δ,
              HasDerivAt
                (fun σ => S.properTimeC2 (S.radialSlice γ V₁ σ) a m + S.properTimeC2 (S.radialSlice γ V₂ σ) m b) (Λ₁ s)
                s) ∧
            Λ₁ 0 = 0 ∧ HasDerivAt Λ₁ (-(S.indexForm γ V₁ a m + S.indexForm γ V₂ m b)) 0
def SingularityLab.Geometry.SG24Spec.TimelikeSplice.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (V₁ V₂ : ℝ → E) (a m b : ℝ),
    S.IsSpacetimeGeodesic γ I →
      a < m →
        m < b →
          Set.Icc a b ⊆ I →
            SingularityLab.Geometry.C1Along γ V₁ I →
              SingularityLab.Geometry.C1Along γ V₂ I →
                (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                  (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                    (∀ t ∈ Set.Icc a m, S.gA γ V₁ (SingularityLab.Geometry.vel γ) t = 0) →
                      (∀ t ∈ Set.Icc m b, S.gA γ V₂ (SingularityLab.Geometry.vel γ) t = 0) →
                        V₁ a = 0 →
                          V₁ m = V₂ m →
                            V₂ b = 0 →
                              (∀ (s : ℝ),
                                  S.radialVar γ V₁ s a = γ a ∧
                                    S.radialVar γ V₁ s m = S.radialVar γ V₂ s m ∧ S.radialVar γ V₂ s b = γ b) ∧
                                ∃ δ,
                                  SingularityLab.Geometry.SG24Spec.SpliceProps S γ V₁ V₂ a m b δ ∧
                                    (S.indexForm γ V₁ a m + S.indexForm γ V₂ m b < 0 →
                                      ∃ ε > 0,
                                        ∀ (s : ℝ),
                                          s ≠ 0 →
                                            |s| < ε →
                                              S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) a m ∧
                                                S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) m b ∧
                                                  b - a <
                                                    S.properTimeC2 (S.radialSlice γ V₁ s) a m +
                                                      S.properTimeC2 (S.radialSlice γ V₂ s) m b)
def SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ I a t₀ t₁ b =>
  ∃ V₀ V₁ V₂,
    SingularityLab.Geometry.C1Along γ V₀ I ∧
      SingularityLab.Geometry.C1Along γ V₁ I ∧
        SingularityLab.Geometry.C1Along γ V₂ I ∧
          (∀ t ∈ Set.Icc a t₀, S.gA γ V₀ (SingularityLab.Geometry.vel γ) t = 0) ∧
            (∀ t ∈ Set.Icc t₀ t₁, S.gA γ V₁ (SingularityLab.Geometry.vel γ) t = 0) ∧
              (∀ t ∈ Set.Icc t₁ b, S.gA γ V₂ (SingularityLab.Geometry.vel γ) t = 0) ∧
                V₀ a = 0 ∧
                  V₀ t₀ = V₁ t₀ ∧
                    V₁ t₁ = V₂ t₁ ∧
                      V₂ b = 0 ∧
                        S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b < 0 ∧
                          (∀ (s : ℝ),
                              S.radialVar γ V₀ s a = γ a ∧
                                S.radialVar γ V₀ s t₀ = S.radialVar γ V₁ s t₀ ∧
                                  S.radialVar γ V₁ s t₁ = S.radialVar γ V₂ s t₁ ∧ S.radialVar γ V₂ s b = γ b) ∧
                            (∃ δ > 0,
                                ∃ Λ₁,
                                  (∀ s ∈ Set.Ioo (-δ) δ,
                                      HasDerivAt
                                        (fun σ =>
                                          S.properTimeC2 (S.radialSlice γ V₀ σ) a t₀ +
                                              S.properTimeC2 (S.radialSlice γ V₁ σ) t₀ t₁ +
                                            S.properTimeC2 (S.radialSlice γ V₂ σ) t₁ b)
                                        (Λ₁ s) s) ∧
                                    S.properTimeC2 (S.radialSlice γ V₀ 0) a t₀ +
                                            S.properTimeC2 (S.radialSlice γ V₁ 0) t₀ t₁ +
                                          S.properTimeC2 (S.radialSlice γ V₂ 0) t₁ b =
                                        b - a ∧
                                      Λ₁ 0 = 0 ∧
                                        HasDerivAt Λ₁
                                          (-(S.indexForm γ V₀ a t₀ + S.indexForm γ V₁ t₀ t₁ + S.indexForm γ V₂ t₁ b))
                                          0) ∧
                              ∃ ε > 0,
                                ∀ (s : ℝ),
                                  s ≠ 0 →
                                    |s| < ε →
                                      S.IsFutureTimelikeC1On (S.radialSlice γ V₀ s) a t₀ ∧
                                        S.IsFutureTimelikeC1On (S.radialSlice γ V₁ s) t₀ t₁ ∧
                                          S.IsFutureTimelikeC1On (S.radialSlice γ V₂ s) t₁ b ∧
                                            b - a <
                                              S.properTimeC2 (S.radialSlice γ V₀ s) a t₀ +
                                                  S.properTimeC2 (S.radialSlice γ V₁ s) t₀ t₁ +
                                                S.properTimeC2 (S.radialSlice γ V₂ s) t₁ b
def SingularityLab.Geometry.SG24Spec.ConjugateLonger.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] =>
  ∀ (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (I : Set ℝ) (a b t₀ t₁ : ℝ),
    S.IsSpacetimeGeodesic γ I →
      Set.Icc a b ⊆ I →
        a ≤ t₀ →
          t₁ < b →
            S.IsConjugateAlong γ I t₀ t₁ →
              (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                (∀ t ∈ Set.Icc a b, S.IsFutureVecC2 (γ t) (SingularityLab.Geometry.vel γ t)) →
                  SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps S γ I a t₀ t₁ b
def SingularityLab.Geometry.SG24Spec.jPW : ℝ → SingularityLab.Geometry.Minkowski.E4 :=
fun t => Real.sin t • SingularityLab.Geometry.Minkowski.ev 2
def SingularityLab.Geometry.SG24Spec.famPW : ℝ → ℝ → SingularityLab.Geometry.Minkowski.E4 :=
fun s t => SingularityLab.Geometry.PlaneWave.gamT t + (s * Real.sin t) • SingularityLab.Geometry.Minkowski.ev 2
def SingularityLab.Geometry.SG24Spec.ControlPWConjugate : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsJacobiAlong SingularityLab.Geometry.PlaneWave.gamT
    SingularityLab.Geometry.SG24Spec.jPW Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.SG23Spec.Spw.covDA SingularityLab.Geometry.PlaneWave.gamT
          SingularityLab.Geometry.SG24Spec.jPW t =
        Real.cos t • SingularityLab.Geometry.Minkowski.ev 2) ∧
    SingularityLab.Geometry.SG24Spec.jPW 0 = 0 ∧
      SingularityLab.Geometry.SG24Spec.jPW Real.pi = 0 ∧
        SingularityLab.Geometry.SG23Spec.Spw.covDA SingularityLab.Geometry.PlaneWave.gamT
              SingularityLab.Geometry.SG24Spec.jPW 0 =
            SingularityLab.Geometry.Minkowski.ev 2 ∧
          SingularityLab.Geometry.Minkowski.ev 2 ≠ 0 ∧
            SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamT Set.univ 0
                Real.pi ∧
              (∀ (t : ℝ),
                  SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamT
                      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT)
                      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT) t =
                    -1) ∧
                (∀ (t : ℝ),
                    SingularityLab.Geometry.SG23Spec.Spw.IsFutureVecC2 (SingularityLab.Geometry.PlaneWave.gamT t)
                      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT t)) ∧
                  SingularityLab.Geometry.SG24Spec.PiecewiseLongerProps SingularityLab.Geometry.SG23Spec.Spw
                    SingularityLab.Geometry.PlaneWave.gamT Set.univ 0 0 Real.pi (2 * Real.pi)
def SingularityLab.Geometry.SG24Spec.NegativeEndConjugate : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamT Set.univ 0 Real.pi ∧
  SingularityLab.Geometry.SG24Spec.jPW 0 = 0 ∧
    SingularityLab.Geometry.SG24Spec.jPW Real.pi = 0 ∧
      SingularityLab.Geometry.SG23Spec.Spw.covDA SingularityLab.Geometry.PlaneWave.gamT
            SingularityLab.Geometry.SG24Spec.jPW 0 ≠
          0 ∧
        SingularityLab.Geometry.SG23Spec.Spw.indexForm SingularityLab.Geometry.PlaneWave.gamT
              SingularityLab.Geometry.SG24Spec.jPW 0 Real.pi =
            0 ∧
          (∀ (s t : ℝ),
              s ∈
                  SingularityLab.Geometry.SG23Spec.Spw.radialDom SingularityLab.Geometry.PlaneWave.gamT
                    SingularityLab.Geometry.SG24Spec.jPW t ∧
                SingularityLab.Geometry.SG23Spec.Spw.radialVar SingularityLab.Geometry.PlaneWave.gamT
                    SingularityLab.Geometry.SG24Spec.jPW s t =
                  SingularityLab.Geometry.SG24Spec.famPW s t) ∧
            (∀ (s t : ℝ),
                SingularityLab.Geometry.SG23Spec.Spw.energyDensity SingularityLab.Geometry.PlaneWave.gamT
                    SingularityLab.Geometry.SG24Spec.jPW s t =
                  -1 + s ^ 2 * Real.cos (2 * t)) ∧
              (∃ δ > 0,
                  ∃ L₁,
                    (∀ s ∈ Set.Ioo (-δ) δ,
                        HasDerivAt
                          (fun σ =>
                            SingularityLab.Geometry.SG23Spec.Spw.properTimeC2
                              (SingularityLab.Geometry.SG23Spec.Spw.radialSlice SingularityLab.Geometry.PlaneWave.gamT
                                SingularityLab.Geometry.SG24Spec.jPW σ)
                              0 Real.pi)
                          (L₁ s) s) ∧
                      L₁ 0 = 0 ∧ HasDerivAt L₁ 0 0) ∧
                ∀ (s : ℝ),
                  |s| < 1 →
                    SingularityLab.Geometry.SG23Spec.Spw.IsFutureTimelikeC1On
                        (SingularityLab.Geometry.SG23Spec.Spw.radialSlice SingularityLab.Geometry.PlaneWave.gamT
                          SingularityLab.Geometry.SG24Spec.jPW s)
                        0 Real.pi ∧
                      SingularityLab.Geometry.SG23Spec.Spw.radialVar SingularityLab.Geometry.PlaneWave.gamT
                            SingularityLab.Geometry.SG24Spec.jPW s 0 =
                          SingularityLab.Geometry.PlaneWave.gamT 0 ∧
                        SingularityLab.Geometry.SG23Spec.Spw.radialVar SingularityLab.Geometry.PlaneWave.gamT
                              SingularityLab.Geometry.SG24Spec.jPW s Real.pi =
                            SingularityLab.Geometry.PlaneWave.gamT Real.pi ∧
                          SingularityLab.Geometry.SG23Spec.Spw.properTimeC2
                              (SingularityLab.Geometry.SG23Spec.Spw.radialSlice SingularityLab.Geometry.PlaneWave.gamT
                                SingularityLab.Geometry.SG24Spec.jPW s)
                              0 Real.pi ≤
                            Real.pi
def SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice : Prop :=
¬ContDiffAt ℝ 3
      (SingularityLab.Geometry.TwoChart.S.metric SingularityLab.Geometry.TwoChart.eMinus
          SingularityLab.Geometry.TwoChart.eMinus_mem).g
      0 ∧
  SingularityLab.Geometry.TwoChart.gamma 2 ∉ SingularityLab.Geometry.TwoChart.eMinus.source ∧
    SingularityLab.Geometry.TwoChart.gamma (-2) ∉ SingularityLab.Geometry.TwoChart.ePlus.source ∧
      SingularityLab.Geometry.SG23Spec.vTC 0 ≠ 0 ∧
        (∀ (s : ℝ),
            SingularityLab.Geometry.TwoChart.S.radialVar SingularityLab.Geometry.TwoChart.gamma
                  SingularityLab.Geometry.SG23Spec.vTC s (-2) =
                SingularityLab.Geometry.TwoChart.gamma (-2) ∧
              SingularityLab.Geometry.TwoChart.S.radialVar SingularityLab.Geometry.TwoChart.gamma
                  SingularityLab.Geometry.SG23Spec.vTC s 2 =
                SingularityLab.Geometry.TwoChart.gamma 2) ∧
          SingularityLab.Geometry.TwoChart.S.indexForm SingularityLab.Geometry.TwoChart.gamma
                  SingularityLab.Geometry.SG23Spec.vTC (-2) 0 +
                SingularityLab.Geometry.TwoChart.S.indexForm SingularityLab.Geometry.TwoChart.gamma
                  SingularityLab.Geometry.SG23Spec.vTC 0 2 =
              5824 / 9 ∧
            ∃ δ,
              SingularityLab.Geometry.SG24Spec.SpliceProps SingularityLab.Geometry.TwoChart.S
                  SingularityLab.Geometry.TwoChart.gamma SingularityLab.Geometry.SG23Spec.vTC
                  SingularityLab.Geometry.SG23Spec.vTC (-2) 0 2 δ ∧
                ∃ Λ₁,
                  (∀ s ∈ Set.Ioo (-δ) δ,
                      HasDerivAt
                        (fun σ =>
                          SingularityLab.Geometry.TwoChart.S.properTimeC2
                              (SingularityLab.Geometry.TwoChart.S.radialSlice SingularityLab.Geometry.TwoChart.gamma
                                SingularityLab.Geometry.SG23Spec.vTC σ)
                              (-2) 0 +
                            SingularityLab.Geometry.TwoChart.S.properTimeC2
                              (SingularityLab.Geometry.TwoChart.S.radialSlice SingularityLab.Geometry.TwoChart.gamma
                                SingularityLab.Geometry.SG23Spec.vTC σ)
                              0 2)
                        (Λ₁ s) s) ∧
                    Λ₁ 0 = 0 ∧ HasDerivAt Λ₁ (-(5824 / 9)) 0
def SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate : Prop :=
(∀ (J : ℝ → SingularityLab.Geometry.HalfSpace.E4),
    SingularityLab.Geometry.HalfSpace.SH.IsJacobiAlong SingularityLab.Geometry.HalfSpace.gammaH J Set.univ →
      J 0 = 0 →
        J 1 = 0 →
          (∀ (t : ℝ), J t = 0) ∧
            SingularityLab.Geometry.HalfSpace.SH.covDA SingularityLab.Geometry.HalfSpace.gammaH J 0 = 0) ∧
  ¬SingularityLab.Geometry.HalfSpace.SH.IsConjugateAlong SingularityLab.Geometry.HalfSpace.gammaH Set.univ 0 1
@SingularityLab.Geometry.conjugateLonger.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.ConjugateLonger.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
@SingularityLab.Geometry.brokenJacobiIndex.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.BrokenJacobiIndex.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7
@SingularityLab.Geometry.timelikeSplice.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.TimelikeSplice.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
@SingularityLab.Geometry.timelikeFreeVariation.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.TimelikeFreeVariation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7
@SingularityLab.Geometry.jacobiParallelC1.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.JacobiParallelC1.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7
@SingularityLab.Geometry.jacobiTangentAffine.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.JacobiTangentAffine.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7
@SingularityLab.Geometry.conjugateOrthogonal.{u_1,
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
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))],
  @SingularityLab.Geometry.SG24Spec.ConjugateOrthogonal.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7
@SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_orthogonal.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {t₀ t₁ : Real} (ht₀ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t₀)
  (ht₁ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t₁)
  (h01 : @LT.lt.{0} Real Real.instLT t₀ t₁) {J : Real → E}
  (hJ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
      inst_5 inst_7 S γ J I)
  (hJ0 :
    @Eq.{u_1 + 1} E (J t₀)
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
  (hP0 :
    @Ne.{u_1 + 1} E
      (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
        inst_7 S γ J t₀)
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
  (hJ1 :
    @Eq.{u_1 + 1} E (J t₁)
      (@OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))),
  And
    (∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t →
        And
          (@Eq.{1} Real
            (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) J t)
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
          (@Eq.{1} Real
            (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
              (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
                inst_5 inst_7 S γ J)
              t)
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
    (And
      (@Ne.{u_1 + 1} E
        (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
          inst_7 S γ J t₁)
        (@OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
      (@LT.lt.{0} Real Real.instLT
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
            (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t₁)
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ
            (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
              inst_5 inst_7 S γ J)
            (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
              inst_5 inst_7 S γ J)
            t₁)))
@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_add_smul.{u_1,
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
  {γ : Real → X} {V W : Real → E} {t : Real}
  (hV : @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V t)
  (hW : @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W t) (ε : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ
      (fun (r : Real) =>
        @HAdd.hAdd.{u_1, u_1, u_1} E E E
          (@instHAdd.{u_1} E
            (@AddCommMagma.toAdd.{u_1} E
              (@AddCommSemigroup.toAddCommMagma.{u_1} E
                (@AddCommMonoid.toAddCommSemigroup.{u_1} E
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
          (V r)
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
            ε (W r)))
      t)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S γ V t)
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@OfNat.ofNat.{0} Real (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
            ε)
          (@SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
            inst_5 inst_6 inst_7 S γ V W t)))
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ε
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S γ W t)))
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeFreeProps.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {V : Real → E} {η L R : Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I)
  (hη : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) η)
  (hLR : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder L R) I)
  (hbox :
    @SingularityLab.Geometry.LorentzSpacetimeC2.RadialBox.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ V η L R)
  {a b : Real} (hLa : @LT.lt.{0} Real Real.instLT L a) (hbR : @LT.lt.{0} Real Real.instLT b R)
  (hab : @LT.lt.{0} Real Real.instLT a b)
  (hunit :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Eq.{1} Real
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
            (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
          (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
  (hfut :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S (γ t) (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ t))
  (horth :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Eq.{1} Real
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ V (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @SingularityLab.Geometry.SG24Spec.ProperTimeFreeProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S γ V a b η
@SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_jacobi.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {J : Real → E}
  (hJ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
      inst_5 inst_7 S γ J I),
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ J I
@SingularityLab.Geometry.LorentzSpacetimeC2.c1Along_of_parallel.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {P : Real → E}
  (hP :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
      inst_5 inst_7 S γ P I),
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ P I
@SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_tangent_affine.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {J : Real → E}
  (hJ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
      inst_5 inst_7 S γ J I),
  @Exists.{1} Real fun (c : Real) =>
    @Exists.{1} Real fun (d : Real) =>
      ∀ (t : Real),
        @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t →
          And
            (@Eq.{1} Real
              (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
                (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                  inst_4 inst_5 inst_7 S γ J)
                t)
              c)
            (@Eq.{1} Real
              (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) J t)
              (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c t) d))
@SingularityLab.Geometry.LorentzSpacetimeC2.exists_chart_interval.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {t : Real} (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t),
  @Exists.{1} Real fun (ρ : Real) =>
    And (@GT.gt.{0} Real Real.instLT ρ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (And
        (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real)
          (@Set.Ioo.{0} Real Real.instPreorder
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t ρ)
            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t ρ))
          I)
        (∀ (s : Real),
          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
              (@Set.Ioo.{0} Real Real.instPreorder
                (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t ρ)
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t ρ))
              s →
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
                    (@chartAt.{u_1, u_2} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      X inst_3 inst_6 (γ t)))))
              (γ s)))
@SingularityLab.Geometry.LorentzSpacetimeC2.contDiffAt_of_hasDerivAt_on.{u_1} : ∀ {E : Type u_1}
  [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {f f' : Real → E} {K : Set.{0} Real}
  (hK :
    @IsOpen.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) K)
  {t : Real} (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K t)
  (hd :
    ∀ (s : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K s →
        @HasDerivAt.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@IsBoundedSMul.continuousSMul.{0, u_1} Real E Real.pseudoMetricSpace
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
            Real.instZero
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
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
                (@DistribMulAction.toDistribSMul.{0, u_1} Real E
                  (@Semiring.toMonoid.{0} Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                  (@SubNegMonoid.toAddMonoid.{u_1} E
                    (@AddGroup.toSubNegMonoid.{u_1} E
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                  (@Module.toDistribMulAction.{0, u_1} Real E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
            (@NormedSpace.toIsBoundedSMul.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
          f (f' s) s)
  (hc :
    @ContinuousOn.{0, u_1} Real E
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      f' K),
  @ContDiffAt.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
    Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    E inst inst_1
    (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
      (@One.toOfNat1.{0} (WithTop.{0} ENat)
        (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
    f t
@SingularityLab.Geometry.LorentzSpacetimeC2.jacobi_zero.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I),
  And
    (@SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
      inst_5 inst_7 S γ
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      I)
    (∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t →
        @Eq.{u_1 + 1} E
          (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
            inst_5 inst_7 S γ
            (fun (x : Real) =>
              @OfNat.ofNat.{u_1} E (nat_lit 0)
                (@Zero.toOfNat0.{u_1} E
                  (@NegZeroClass.toZero.{u_1} E
                    (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                      (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                        (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                          (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
            t)
          (@OfNat.ofNat.{u_1} E (nat_lit 0)
            (@Zero.toOfNat0.{u_1} E
              (@NegZeroClass.toZero.{u_1} E
                (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                  (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                    (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                      (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
@SingularityLab.Geometry.LorentzSpacetimeC2.covDA_fsmul.{u_1,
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
  {γ : Real → X} {f : Real → Real} {V : Real → E} {t : Real}
  (hf :
    @DifferentiableAt.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      Real Real.instAddCommGroup
      (@Semiring.toModule.{0} Real
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      Real Real.instAddCommGroup
      (@Semiring.toModule.{0} Real
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) f
      t)
  (hV : @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V t),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S γ
      (fun (r : Real) =>
        @HSMul.hSMul.{0, u_1, u_1} Real E E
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
          (f r) (V r))
      t)
    (@HAdd.hAdd.{u_1, u_1, u_1} E E E
      (@instHAdd.{u_1} E
        (@AddCommMagma.toAdd.{u_1} E
          (@AddCommSemigroup.toAddCommMagma.{u_1} E
            (@AddCommMonoid.toAddCommSemigroup.{u_1} E
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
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
        (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
          Real.instAddCommGroup
          (@Semiring.toModule.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          f t)
        (V t))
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
        (f t)
        (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
          inst_7 S γ V t)))
@SingularityLab.Geometry.LorentzSpacetimeC2.riemA_add_smul.{u_1,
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
  {γ : Real → X} {V W : Real → E} {t : Real} (ε : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S γ
      (fun (r : Real) =>
        @HAdd.hAdd.{u_1, u_1, u_1} E E E
          (@instHAdd.{u_1} E
            (@AddCommMagma.toAdd.{u_1} E
              (@AddCommSemigroup.toAddCommMagma.{u_1} E
                (@AddCommMonoid.toAddCommSemigroup.{u_1} E
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
          (V r)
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
            ε (W r)))
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
    (@HAdd.hAdd.{u_1, u_1, u_1} E E E
      (@instHAdd.{u_1} E
        (@AddCommMagma.toAdd.{u_1} E
          (@AddCommSemigroup.toAddCommMagma.{u_1} E
            (@AddCommMonoid.toAddCommSemigroup.{u_1} E
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
      (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
        inst_7 S γ V (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
        (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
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
        ε
        (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
          inst_7 S γ W (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
          (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)))
@SingularityLab.Geometry.LorentzSpacetimeC2.riemA_smul.{u_1,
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
  {γ : Real → X} {W : Real → E} {t : Real} (ε : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S γ
      (fun (r : Real) =>
        @HSMul.hSMul.{0, u_1, u_1} Real E E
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
          ε (W r))
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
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
      ε
      (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
        inst_7 S γ W (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
        (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t))
@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_smul.{u_1,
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
  {γ : Real → X} {W : Real → E} {t : Real}
  (hW : @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W t) (ε : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ
      (fun (r : Real) =>
        @HSMul.hSMul.{0, u_1, u_1} Real E E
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
          ε (W r))
      t)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
      (@HPow.hPow.{0, 0, 0} Real Nat Real
        (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ε
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 S γ W t))
@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_intervalIntegrable.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {V : Real → E} (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I) {a b : Real}
  (hab : @LT.lt.{0} Real Real.instLT a b)
  (habI : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b) I),
  @IntervalIntegrable.{0} Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@NormedAddGroup.toENormedAddMonoid.{0} Real
      (@NormedAddCommGroup.toNormedAddGroup.{0} Real Real.normedAddCommGroup))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ V)
    (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace) a b
@SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity_intervalIntegrable.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {V W : Real → E} (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I)
  (hW : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W I) {a b : Real}
  (hab : @LT.lt.{0} Real Real.instLT a b)
  (habI : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b) I),
  @IntervalIntegrable.{0} Real
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@NormedAddGroup.toENormedAddMonoid.{0} Real
      (@NormedAddCommGroup.toNormedAddGroup.{0} Real Real.normedAddCommGroup))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ V W)
    (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace) a b
@SingularityLab.Geometry.LorentzSpacetimeC2.hasDerivAt_gA_covDA_jacobi.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {J W : Real → E} {t : Real} (htI : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t)
  (hJ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S γ J t)
  (hW : @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W t),
  @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
    Real.instAddCommGroup
    (@Semiring.toModule.{0} Real
      (@DivisionSemiring.toSemiring.{0} Real
        (@Semifield.toDivisionSemiring.{0} Real
          (@Field.toSemifield.{0} Real
            (@NormedField.toField.{0} Real
              (@NontriviallyNormedField.toNormedField.{0} Real
                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@IsModuleTopology.toContinuousSMul.{0, 0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real
        (@PseudoMetricSpace.toUniformSpace.{0} Real
          (@SeminormedRing.toPseudoMetricSpace.{0} Real
            (@SeminormedCommRing.toSeminormedRing.{0} Real
              (@NormedCommRing.toSeminormedCommRing.{0} Real
                (@NormedField.toNormedCommRing.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
      Real Real.instAdd
      (@SMulZeroClass.toSMul.{0, 0} Real Real
        (@AddZero.toZero.{0} Real
          (@AddZeroClass.toAddZero.{0} Real
            (@AddMonoid.toAddZeroClass.{0} Real
              (@SubNegMonoid.toAddMonoid.{0} Real
                (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup))))))
        (@DistribSMul.toSMulZeroClass.{0, 0} Real Real
          (@AddMonoid.toAddZeroClass.{0} Real
            (@SubNegMonoid.toAddMonoid.{0} Real
              (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup))))
          (@DistribMulAction.toDistribSMul.{0, 0} Real Real
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@SubNegMonoid.toAddMonoid.{0} Real
              (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))
            (@Module.toDistribMulAction.{0, 0} Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{0} Real Real.instAddCommGroup)
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@IsTopologicalSemiring.toIsModuleTopology.{0} Real Real.semiring
        (@UniformSpace.toTopologicalSpace.{0} Real
          (@PseudoMetricSpace.toUniformSpace.{0} Real
            (@SeminormedRing.toPseudoMetricSpace.{0} Real
              (@SeminormedCommRing.toSeminormedRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real
                  (@NormedField.toNormedCommRing.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        (@IsTopologicalRing.toIsTopologicalSemiring.{0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real
              (@SeminormedRing.toPseudoMetricSpace.{0} Real
                (@SeminormedCommRing.toSeminormedRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real
                    (@NormedField.toNormedCommRing.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
            (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
              (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
          instIsTopologicalRingReal)))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S γ
      (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
        inst_7 S γ J)
      W)
    (@SingularityLab.Geometry.LorentzSpacetimeC2.bilinDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ J W t)
    t
@SingularityLab.Geometry.LorentzSpacetimeC2.covDA_zero_field.{u_1,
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
  {γ : Real → X} {t : Real},
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S γ
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      t)
    (@OfNat.ofNat.{u_1} E (nat_lit 0)
      (@Zero.toOfNat0.{u_1} E
        (@NegZeroClass.toZero.{u_1} E
          (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
            (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
              (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity_zero_field.{u_1,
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
  {γ : Real → X} {t : Real},
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.indexDensity.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      t)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
@SingularityLab.Geometry.LorentzSpacetimeC2.indexForm_zero_field.{u_1,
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
  {γ : Real → X} (a b : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.indexForm.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      a b)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
@SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice_zero_field.{u_1,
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
  {γ : Real → X} (s : Real),
  @Eq.{u_2 + 1} (Real → X)
    (@SingularityLab.Geometry.LorentzSpacetimeC2.radialSlice.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ
      (fun (x : Real) =>
        @OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
      s)
    γ
@SingularityLab.Geometry.LorentzSpacetimeC2.futureTimelike_geodesic.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {a b : Real} (habI : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b) I)
  (hunit :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Eq.{1} Real
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
            (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
          (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
  (hfut :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureVecC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S (γ t) (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ t)),
  @SingularityLab.Geometry.LorentzSpacetimeC2.IsFutureTimelikeC1On.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 S γ a b
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_geodesic.{u_1,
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
  {γ : Real → X} {a b : Real} (hab : @LE.le.{0} Real Real.instLE a b)
  (hunit :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Icc.{0} Real Real.instPreorder a b) t →
        @Eq.{1} Real
          (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 S γ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ)
            (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ) t)
          (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S γ a b)
    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) b a)
@SingularityLab.Geometry.rep_fsmul.{u_1,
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
  (e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
  (γ : Real → X) (f : Real → Real) (V : Real → E),
  @Eq.{u_1 + 1} ((t : Real) → E)
    (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ fun (t : Real) =>
      @HSMul.hSMul.{0, u_1, u_1} Real E E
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
        (f t) (V t))
    fun (t : Real) =>
    @HSMul.hSMul.{0, u_1, u_1} Real E E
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
      (f t) (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ V t)
@SingularityLab.Geometry.rep_add_smul.{u_1,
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
  (e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
  (γ : Real → X) (V W : Real → E) (ε : Real),
  @Eq.{u_1 + 1} ((t : Real) → E)
    (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ fun (t : Real) =>
      @HAdd.hAdd.{u_1, u_1, u_1} E E E
        (@instHAdd.{u_1} E
          (@AddCommMagma.toAdd.{u_1} E
            (@AddCommSemigroup.toAddCommMagma.{u_1} E
              (@AddCommMonoid.toAddCommSemigroup.{u_1} E
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
        (V t)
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
          ε (W t)))
    fun (t : Real) =>
    @HAdd.hAdd.{u_1, u_1, u_1} E E E
      (@instHAdd.{u_1} E
        (@AddCommMagma.toAdd.{u_1} E
          (@AddCommSemigroup.toAddCommMagma.{u_1} E
            (@AddCommMonoid.toAddCommSemigroup.{u_1} E
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
      (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ V t)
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
        ε (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ W t))
@SingularityLab.Geometry.c1Along_fsmul.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {f : Real → Real} {V : Real → E}
  (hf :
    @ContDiff.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      Real Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      f)
  (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I),
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ
    (fun (t : Real) =>
      @HSMul.hSMul.{0, u_1, u_1} Real E E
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
        (f t) (V t))
    I
@SingularityLab.Geometry.c1Along_add_smul.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {V W : Real → E}
  (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I)
  (hW : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W I) (ε : Real),
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ
    (fun (t : Real) =>
      @HAdd.hAdd.{u_1, u_1, u_1} E E E
        (@instHAdd.{u_1} E
          (@AddCommMagma.toAdd.{u_1} E
            (@AddCommSemigroup.toAddCommMagma.{u_1} E
              (@AddCommMonoid.toAddCommSemigroup.{u_1} E
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
        (V t)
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
          ε (W t)))
    I
@SingularityLab.Geometry.c1Along_smul.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {W : Real → E}
  (hW : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ W I) (ε : Real),
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ
    (fun (t : Real) =>
      @HSMul.hSMul.{0, u_1, u_1} Real E E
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
        ε (W t))
    I
@SingularityLab.Geometry.C1Along.alongDiffAt.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {V : Real → E}
  (hV : @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V I) {t : Real}
  (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t),
  @SingularityLab.Geometry.AlongDiffAt.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ V t
SingularityLab.Geometry.contDiff_conjBump : ∀ (t₀ t₁ b : Real),
  @ContDiff.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
    Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    Real Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
      (@One.toOfNat1.{0} (WithTop.{0} ENat)
        (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
    (SingularityLab.Geometry.conjBump t₀ t₁ b)
@SingularityLab.Geometry.rep_zero_field.{u_1,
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
  (e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
  (γ : Real → X),
  @Eq.{u_1 + 1} ((t : Real) → E)
    (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e γ fun (x : Real) =>
      @OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
    fun (x : Real) =>
    @OfNat.ofNat.{u_1} E (nat_lit 0)
      (@Zero.toOfNat0.{u_1} E
        (@NegZeroClass.toZero.{u_1} E
          (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
            (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
              (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))
@SingularityLab.Geometry.c1Along_zero_field.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real},
  @SingularityLab.Geometry.C1Along.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ
    (fun (x : Real) =>
      @OfNat.ofNat.{u_1} E (nat_lit 0)
        (@Zero.toOfNat0.{u_1} E
          (@NegZeroClass.toZero.{u_1} E
            (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
              (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                  (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))))
    I
SingularityLab.Geometry.controlPWConjugate : SingularityLab.Geometry.SG24Spec.ControlPWConjugate
SingularityLab.Geometry.negativeEndConjugate : SingularityLab.Geometry.SG24Spec.NegativeEndConjugate
SingularityLab.Geometry.controlTwoChartSplice : SingularityLab.Geometry.SG24Spec.ControlTwoChartSplice
SingularityLab.Geometry.negativeFlatNoConjugate : SingularityLab.Geometry.SG24Spec.NegativeFlatNoConjugate
@SingularityLab.Geometry.conjugateBridge.{u_1,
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
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))],
  @SingularityLab.Geometry.SG24Spec.ConjugateBridge.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
    inst_8
@SingularityLab.Geometry.PlaneWave.covDA_pw_e2 : ∀ {f : Real → Real} {f' t : Real}
  (hf :
    @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.instAddCommGroup
      (@Semiring.toModule.{0} Real
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@IsModuleTopology.toContinuousSMul.{0, 0} Real
        (@UniformSpace.toTopologicalSpace.{0} Real
          (@PseudoMetricSpace.toUniformSpace.{0} Real
            (@SeminormedRing.toPseudoMetricSpace.{0} Real
              (@SeminormedCommRing.toSeminormedRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real
                  (@NormedField.toNormedCommRing.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        Real Real.instAdd
        (@SMulZeroClass.toSMul.{0, 0} Real Real
          (@AddZero.toZero.{0} Real
            (@AddZeroClass.toAddZero.{0} Real
              (@AddMonoid.toAddZeroClass.{0} Real
                (@SubNegMonoid.toAddMonoid.{0} Real
                  (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup))))))
          (@DistribSMul.toSMulZeroClass.{0, 0} Real Real
            (@AddMonoid.toAddZeroClass.{0} Real
              (@SubNegMonoid.toAddMonoid.{0} Real
                (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup))))
            (@DistribMulAction.toDistribSMul.{0, 0} Real Real
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@SubNegMonoid.toAddMonoid.{0} Real
                (@AddGroup.toSubNegMonoid.{0} Real (@AddCommGroup.toAddGroup.{0} Real Real.instAddCommGroup)))
              (@Module.toDistribMulAction.{0, 0} Real Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@AddCommGroup.toAddCommMonoid.{0} Real Real.instAddCommGroup)
                (@Semiring.toModule.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))))
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@IsTopologicalSemiring.toIsModuleTopology.{0} Real Real.semiring
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real
              (@SeminormedRing.toPseudoMetricSpace.{0} Real
                (@SeminormedCommRing.toSeminormedRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real
                    (@NormedField.toNormedCommRing.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@IsTopologicalRing.toIsTopologicalSemiring.{0} Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real
                (@SeminormedRing.toPseudoMetricSpace.{0} Real
                  (@SeminormedCommRing.toSeminormedRing.{0} Real
                    (@NormedCommRing.toSeminormedCommRing.{0} Real
                      (@NormedField.toNormedCommRing.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
              (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
            instIsTopologicalRingReal)))
      f f' t),
  @Eq.{1} SingularityLab.Geometry.Minkowski.E4
    (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
      SingularityLab.Geometry.Minkowski.E4
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))))
      (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
      (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => instSecondCountableTopologyReal)
      (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@modelWithCornersSelf.{0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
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
              (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          SingularityLab.Geometry.Minkowski.E4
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
          (@modelWithCornersSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
          (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
          (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
            (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
              (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))))))
          (@instContMDiffAddSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
            (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
      SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT
      (fun (r : Real) =>
        @HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.Minkowski.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          (f r)
          (SingularityLab.Geometry.Minkowski.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))
      t)
    (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
      (@instHSMul.{0, 0} Real SingularityLab.Geometry.Minkowski.E4
        (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
          (@instSMulOfMul.{0} Real Real.instMul)))
      f'
      (SingularityLab.Geometry.Minkowski.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))
SingularityLab.Geometry.PlaneWave.riemA_pw_e2 : ∀ (c : Real → Real) (t : Real),
  @Eq.{1} SingularityLab.Geometry.Minkowski.E4
    (@SingularityLab.Geometry.LorentzSpacetimeC2.riemA.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
      SingularityLab.Geometry.Minkowski.E4
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))))
      (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
      (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => instSecondCountableTopologyReal)
      (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@modelWithCornersSelf.{0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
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
              (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          SingularityLab.Geometry.Minkowski.E4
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
          (@modelWithCornersSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
          (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
          (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
            (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
              (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))))))
          (@instContMDiffAddSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
            (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
      SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT
      (fun (r : Real) =>
        @HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.Minkowski.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          (c r)
          (SingularityLab.Geometry.Minkowski.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))
      (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        SingularityLab.Geometry.PlaneWave.gamT)
      (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        SingularityLab.Geometry.PlaneWave.gamT)
      t)
    (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
      (@instHSMul.{0, 0} Real SingularityLab.Geometry.Minkowski.E4
        (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
          (@instSMulOfMul.{0} Real Real.instMul)))
      (c t)
      (SingularityLab.Geometry.Minkowski.ev
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 2)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2)))))
SingularityLab.Geometry.PlaneWave.jPW_jacobi : @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{0, 0}
  SingularityLab.Geometry.Minkowski.E4
  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
  (@Pi.normedSpace.{0, 0, 0} Real Real.normedField (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
  SingularityLab.Geometry.Minkowski.E4
  (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
    @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
  (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
    (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
      (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              Real.normedAddCommGroup)))))
    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
    (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup))))))))
  (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
    @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
  (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => instSecondCountableTopologyReal)
  (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
    SingularityLab.Geometry.Minkowski.E4
    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
    (@Pi.normedSpace.{0, 0, 0} Real Real.normedField (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
    SingularityLab.Geometry.Minkowski.E4
    (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
      (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              Real.normedAddCommGroup)))))
    (@modelWithCornersSelf.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.Minkowski.E4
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
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
    (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
    (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup))))))))
    (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      SingularityLab.Geometry.Minkowski.E4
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
      (@modelWithCornersSelf.{0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
      (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
      (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
        (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
          (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup))))))
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))))
      (@instContMDiffAddSelf.{0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
  SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW
  (@Set.univ.{0} Real)
SingularityLab.Geometry.PlaneWave.pw_conj : @SingularityLab.Geometry.LorentzSpacetimeC2.IsConjugateAlong.{0, 0}
  SingularityLab.Geometry.Minkowski.E4
  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
  (@Pi.normedSpace.{0, 0, 0} Real Real.normedField (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
  SingularityLab.Geometry.Minkowski.E4
  (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
    @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
  (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
    @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
  (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
    (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => instSecondCountableTopologyReal)
  (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
    (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
      (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              Real.normedAddCommGroup)))))
    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
    (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup))))))))
  (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
    SingularityLab.Geometry.Minkowski.E4
    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
    (@Pi.normedSpace.{0, 0, 0} Real Real.normedField (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
    SingularityLab.Geometry.Minkowski.E4
    (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
      (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              Real.normedAddCommGroup)))))
    (@modelWithCornersSelf.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.Minkowski.E4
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
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
    (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
    (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
      @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup))))))))
    (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      SingularityLab.Geometry.Minkowski.E4
      (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
        (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))))
      SingularityLab.Geometry.Minkowski.E4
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
      (@modelWithCornersSelf.{0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
      (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
      (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
        (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
          (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
            (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup))))))
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))))
      (@instContMDiffAddSelf.{0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
  SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT (@Set.univ.{0} Real)
  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) Real.pi
@SingularityLab.Geometry.PlaneWave.isGeodesic_transverseLine : ∀ {p V : SingularityLab.Geometry.Minkowski.E4}
  (hV0 :
    @Eq.{1} Real
      (V
        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @SingularityLab.Geometry.LorentzMetric.IsGeodesic.{0} SingularityLab.Geometry.Minkowski.E4
    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
    (@Pi.normedSpace.{0, 0, 0} Real Real.normedField (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
    (SingularityLab.Geometry.PlaneWave.metric
      (fun (x : Real) =>
        @OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
      (@contDiff_const.{0, 0, 0} Real Real Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real.normedAddCommGroup
        (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        Real.normedAddCommGroup
        (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat))
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
    (fun (s : Real) =>
      @HAdd.hAdd.{0, 0, 0} SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
        SingularityLab.Geometry.Minkowski.E4
        (@instHAdd.{0} SingularityLab.Geometry.Minkowski.E4
          (@Pi.instAdd.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAdd))
        p
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.Minkowski.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          s V))
    (@Set.univ.{0} Real)
SingularityLab.Geometry.PlaneWave.radialVar_jPW : ∀ (s t : Real),
  And
    (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetimeC2.radialDom.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
        (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          instSecondCountableTopologyReal)
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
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
          SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@modelWithCornersSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
          (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))))))
          (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            SingularityLab.Geometry.Minkowski.E4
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
            (@modelWithCornersSelf.{0, 0} Real
              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              SingularityLab.Geometry.Minkowski.E4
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
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
            (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
            (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
              (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
                (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup)))))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
                (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                  (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup))))))))
            (@instContMDiffAddSelf.{0, 0} Real
              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              SingularityLab.Geometry.Minkowski.E4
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
              (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
        SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW
        t)
      s)
    (@Eq.{1} SingularityLab.Geometry.Minkowski.E4
      (@SingularityLab.Geometry.LorentzSpacetimeC2.radialVar.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
        (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          instSecondCountableTopologyReal)
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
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
          SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@modelWithCornersSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
          (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))))))
          (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            SingularityLab.Geometry.Minkowski.E4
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
            (@modelWithCornersSelf.{0, 0} Real
              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              SingularityLab.Geometry.Minkowski.E4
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
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
            (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
            (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
              (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
                (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup)))))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
                (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                  (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup))))))))
            (@instContMDiffAddSelf.{0, 0} Real
              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              SingularityLab.Geometry.Minkowski.E4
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
              (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
        SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW
        s t)
      (SingularityLab.Geometry.SG24Spec.famPW s t))
SingularityLab.Geometry.PlaneWave.energy_jPW : ∀ (s t : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.energyDensity.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
      SingularityLab.Geometry.Minkowski.E4
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@Pi.t2Space.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @TopologicalSpace.t2Space_of_metrizableSpace.{0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@EMetricSpace.metrizableSpace.{0} Real (@MetricSpace.toEMetricSpace.{0} Real Real.metricSpace)))
      (@TopologicalSpace.instSecondCountableTopologyForallOfCountable.{0, 0}
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        (@instCountableFin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => instSecondCountableTopologyReal)
      (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))))
      (@IsManifold.toHasGroupoid.{0, 0, 0, 0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.Minkowski.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@modelWithCornersSelf.{0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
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
              (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
        (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))))))))
        (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          SingularityLab.Geometry.Minkowski.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          SingularityLab.Geometry.Minkowski.E4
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
          (@modelWithCornersSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
          (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.Geometry.Minkowski.E4
          (@AddCommMagma.toAdd.{0} SingularityLab.Geometry.Minkowski.E4
            (@AddCommSemigroup.toAddCommMagma.{0} SingularityLab.Geometry.Minkowski.E4
              (@AddCommMonoid.toAddCommSemigroup.{0} SingularityLab.Geometry.Minkowski.E4
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@TopCat.of.chartedSpace.{0, 0} SingularityLab.Geometry.Minkowski.E4
              (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) → Real)
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartedSpaceSelf.{0} SingularityLab.Geometry.Minkowski.E4
                (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.Minkowski.E4
                  (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.Minkowski.E4
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.Minkowski.E4
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))))))
          (@instContMDiffAddSelf.{0, 0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            SingularityLab.Geometry.Minkowski.E4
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
            (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)))))
      SingularityLab.Geometry.SG23Spec.Spw SingularityLab.Geometry.PlaneWave.gamT SingularityLab.Geometry.SG24Spec.jPW s
      t)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
      (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) s
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Real.cos
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@OfNat.ofNat.{0} Real (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
            t))))
@SingularityLab.Geometry.flat_jacobi_zero : ∀ {J : Real → SingularityLab.Geometry.HalfSpace.E4}
  (hJ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.{0, 0} SingularityLab.Geometry.HalfSpace.E4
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
      SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX SingularityLab.Geometry.HalfSpace.instT2SpaceHX
      SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
      SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.gammaH J (@Set.univ.{0} Real))
  (h0 :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (J (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (@OfNat.ofNat.{0} SingularityLab.Geometry.HalfSpace.E4 (nat_lit 0)
        (@Zero.toOfNat0.{0} SingularityLab.Geometry.HalfSpace.E4
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero))))
  (h1 :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (J (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
      (@OfNat.ofNat.{0} SingularityLab.Geometry.HalfSpace.E4 (nat_lit 0)
        (@Zero.toOfNat0.{0} SingularityLab.Geometry.HalfSpace.E4
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero)))),
  And
    (∀ (t : Real),
      @Eq.{1} SingularityLab.Geometry.HalfSpace.E4 (J t)
        (@OfNat.ofNat.{0} SingularityLab.Geometry.HalfSpace.E4 (nat_lit 0)
          (@Zero.toOfNat0.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero))))
    (@Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{0, 0} SingularityLab.Geometry.HalfSpace.E4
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
        SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX SingularityLab.Geometry.HalfSpace.instT2SpaceHX
        SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
        SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
        SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.gammaH J
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (@OfNat.ofNat.{0} SingularityLab.Geometry.HalfSpace.E4 (nat_lit 0)
        (@Zero.toOfNat0.{0} SingularityLab.Geometry.HalfSpace.E4
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero))))
```

