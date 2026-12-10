# SG-31 完整类型附录（自动生成自 `logs/sg31_run3/audit.log`）

审计结论行：

- `SG-ELISIONS: 201 public constants with ⋯ in the default print: 194 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 320 SingularityLab modules in the import closure, 7862 constants checked (5929 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-31 modules 120 constants across 9 modules; the 57 core constants never reach the smooth LorentzMetric or LorentzSpacetime; 24 C1 constructions/targets store no SG-31 production theorem; LorentzSpacetimeC2 keeps exactly the seven SG-19 fields`
- `SG-REG-INPUT PASS: 13 general SG-31 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 179 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-27 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / uniqueness / EqOn / germ / Lipschitz premise or a field-regularity premise; the 10 per-target exemptions fixed by the SG-31 contract (HP genericity / non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer, the caller's continuous weight profile α) are each printed above`
- `SG-AUDIT-LOCAL PASS: 27 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-31 新增 11 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.SG31Spec`（20 项）

#### `SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing`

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

#### `SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike`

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

#### `SingularityLab.Geometry.SG31Spec.BudgetFocusingNull`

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

#### `SingularityLab.Geometry.SG31Spec.IsGenericAtC2`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → Prop
```

#### `SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax`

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

#### `SingularityLab.Geometry.SG31Spec.DetZeroConjNull`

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

#### `SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike`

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

#### `SingularityLab.Geometry.SG31Spec.SG31MainRoot`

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

#### `SingularityLab.Geometry.SG31Spec.genTensorC2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → E → E → E → E → ℝ
```

#### `SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing`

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

#### `SingularityLab.Geometry.SG31Spec.IsTLFocalForData`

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
                      {d : ℕ} → (ℝ → X) → Set ℝ → (Fin d → ℝ → E) → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG31Spec.IsGenericVecC2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → Prop
```

#### `SingularityLab.Geometry.SG31Spec.IsNullFocalForData`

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
                      {d : ℕ} → (ℝ → X) → Set ℝ → (Fin d → ℝ → E) → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike`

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

#### `SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj`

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

#### `SingularityLab.Geometry.SG31Spec.C2ReconvergingAt`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → ℕ → (ℝ → X) → Set ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull`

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

#### `SingularityLab.Geometry.SG31Spec.tidalFormC2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → E → E → ℝ
```

#### `SingularityLab.Geometry.SG31Spec.GenericTidalIff`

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

#### `SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer`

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

### 模块 `SingularityLab.Geometry.SG31CtlSpec`（4 项）

#### `SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG31Spec.CtlPWNull30PK`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG31Spec.CtlNonGenericK`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

### 模块 `SingularityLab.Geometry.SG31Generic`（31 项）

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b : E) (c : ℝ),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (c • a) b =
    c * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b
```

#### `SingularityLab.Geometry.LorentzMetricC2.ricci_smul_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) (x v : E) (k : ℝ), M.ricci x (k • v) (k • v) = k ^ 2 * M.ricci x v v
```

#### `SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E},
  x ∈ M.U →
    ∀ {T : E},
      T ≠ 0 →
        (SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x T ↔
          ∃ v w, ((M.g x) T) v = 0 ∧ ((M.g x) T) w = 0 ∧ SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T v w ≠ 0)
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a a' b : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (a + a') b =
    SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b + SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a' b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.GenericTidalIff S
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b b' : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a (b - b') =
    SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b - SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b'
```

#### `SingularityLab.Geometry.LorentzMetricC2.exists_g_eq_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E}, x ∈ M.U → ∀ {T : E}, T ≠ 0 → ∃ a, ((M.g x) T) a = 1
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {ι : Type u_3} (γ : ℝ → X) (W : ℝ → E) (s : Finset ι) (c : ι → ℝ)
  (V : ι → ℝ → E) (t : ℝ), S.gA γ W (fun τ => ∑ j ∈ s, c j • V j τ) t = ∑ j ∈ s, c j * S.gA γ W (V j) t
```

#### `SingularityLab.Geometry.SG31Spec.IsGenericVecC2.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) (x T : E),
  SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x T =
    ∃ a b c d, SingularityLab.Geometry.SG31Spec.genTensorC2 M x T a b c d ≠ 0
```

#### `SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} {d : ℕ},
  x ∈ M.U →
    ∀ {T : E} {e : Fin d → E},
      ((M.g x) T) T = -1 →
        (∀ (i : Fin d), ((M.g x) T) (e i) = 0) →
          (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
            Module.finrank ℝ E = d + 1 →
              (SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x T ↔
                ∃ i j, SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (e i) (e j) ≠ 0)
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a a' b : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (a - a') b =
    SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b - SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a' b
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_tangent`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b : E) (k : ℝ),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x (k • T) a b =
    k ^ 2 * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {x : X} {v : E} {k : ℝ},
  k ≠ 0 →
    (SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S x (k • v) ↔ SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S x v)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.ricA_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (c t : ℝ),
  S.ricA (fun s => γ (c * s)) t = c ^ 2 * S.ricA γ (c * t)
```

#### `SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} {d : ℕ},
  x ∈ M.U →
    ∀ {k l : E} {e : Fin d → E},
      ((M.g x) k) k = 0 →
        ((M.g x) l) l = 0 →
          ((M.g x) k) l = -1 →
            (∀ (i : Fin d), ((M.g x) k) (e i) = 0) →
              (∀ (i : Fin d), ((M.g x) l) (e i) = 0) →
                (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
                  Module.finrank ℝ E = d + 1 + 1 →
                    (SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x k ↔
                      ∃ i j, SingularityLab.Geometry.SG31Spec.tidalFormC2 M x k (e i) (e j) ≠ 0)
```

#### `SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x T : E} {k : ℝ},
  k ≠ 0 →
    (SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x (k • T) ↔
      SingularityLab.Geometry.SG31Spec.IsGenericVecC2 M x T)
```

#### `SingularityLab.Geometry.SG31Spec.IsGenericAtC2.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (x : X) (v : E),
  SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S x v =
    SingularityLab.Geometry.SG31Spec.IsGenericVecC2 (S.met x) (↑(chartAt E x) x) v
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E},
  x ∈ M.U →
    ∀ (T a b : E),
      SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b = SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T b a
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ {t : ℝ},
        t ∈ I →
          (SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t) ↔
            S.tidalA γ e t ≠ 0)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {ι : Type u_3} (γ : ℝ → X) (W : ℝ → E) (s : Finset ι) (c : ι → ℝ)
  (V : ι → ℝ → E) (t : ℝ), S.gA γ (fun τ => ∑ j ∈ s, c j • V j τ) W t = ∑ j ∈ s, c j * S.gA γ (V j) W t
```

#### `SingularityLab.Geometry.LorentzMetricC2.genTensorC2_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b c d : E) (k : ℝ),
  SingularityLab.Geometry.SG31Spec.genTensorC2 M x (k • T) a b c d =
    k ^ 4 * SingularityLab.Geometry.SG31Spec.genTensorC2 M x T a b c d
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} {ι : Type u_2} (s : Finset ι) (c : ι → ℝ) (v : ι → E)
  (T a : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a (∑ i ∈ s, c i • v i) =
    ∑ i ∈ s, c i * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a (v i)
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b : E) (c : ℝ),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a (c • b) =
    c * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T b : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T T b = 0
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_left`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} {ι : Type u_2} (s : Finset ι) (c : ι → ℝ) (v : ι → E)
  (T b : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (∑ i ∈ s, c i • v i) b =
    ∑ i ∈ s, c i * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T (v i) b
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E},
  x ∈ M.U → ∀ (T a : E), SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a T = 0
```

#### `SingularityLab.Geometry.SG31Spec.tidalFormC2.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) (x T a b : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b = ((M.g x) (M.riem x a T T)) b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_tidalFormC2`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} (t : ℝ) (i j : Fin d),
  S.tidalA γ e t i j =
    SingularityLab.Geometry.SG31Spec.tidalFormC2 (S.met (γ t)) (↑(chartAt E (γ t)) (γ t))
      (SingularityLab.Geometry.vel γ t) (e j t) (e i t)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      ∀ {t : ℝ},
        t ∈ I →
          (SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t) ↔
            S.tidalA γ e t ≠ 0)
```

#### `SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_right`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) {x : E} (T a b b' : E),
  SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a (b + b') =
    SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b + SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a b'
```

#### `SingularityLab.Geometry.SG31Spec.genTensorC2.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E) (x T a b c d : E),
  SingularityLab.Geometry.SG31Spec.genTensorC2 M x T a b c d =
    ((M.g x) T) a * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T b c * ((M.g x) T) d -
          ((M.g x) T) b * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a c * ((M.g x) T) d -
        ((M.g x) T) a * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T b d * ((M.g x) T) c +
      ((M.g x) T) b * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a d * ((M.g x) T) c
```

### 模块 `SingularityLab.Geometry.SG31Conj`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.frame_comb_ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {a : ℝ},
  (∀ (i j : Fin d), S.gA γ (e i) (e j) a = if i = j then 1 else 0) → ∀ {c : Fin d → ℝ}, c ≠ 0 → ∑ j, c j • e j a ≠ 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {a b : ℝ},
          a ∈ I →
            b ∈ I →
              a < b →
                (∀ (j : Fin d), J j a = 0) →
                  (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                    (S.jacobiMatA γ e J b).det = 0 → S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.DetZeroConjNull S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E}
  {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {a b : ℝ},
          a ∈ I →
            b ∈ I →
              a < b →
                (∀ (j : Fin d), J j a = 0) →
                  (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                    (S.jacobiMatA γ e J b).det = 0 →
                      ∃ J',
                        S.IsJacobiAlong γ J' I ∧
                          J' a = 0 ∧
                            J' b = 0 ∧
                              S.covDA γ J' a ≠ 0 ∧
                                (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧
                                  ∀ (μ : ℝ), S.covDA γ J' a ≠ μ • SingularityLab.Geometry.vel γ a
```

### 模块 `SingularityLab.Geometry.SG31Focus`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E},
  S.IsTimelikeFrameAlong γ e Set.univ →
    Module.finrank ℝ E = d + 1 →
      SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
        (∀ (a b : ℝ), a < b → ¬S.IsConjugateAlong γ Set.univ a b) → ∀ (t : ℝ), S.tidalA γ e t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuous_tidalA_univ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E},
  S.IsSpacetimeGeodesic γ Set.univ → (∀ (i : Fin d), S.IsParallelAlong γ (e i) Set.univ) → Continuous (S.tidalA γ e)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.isMaximal_of_univ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X},
  S.IsSpacetimeGeodesic γ Set.univ → S.IsMaximalSpacetimeGeodesic γ Set.univ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E},
  S.IsNullFrameAlong γ l e Set.univ →
    Module.finrank ℝ E = d + 1 + 1 →
      SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
        (∀ (a b : ℝ),
            a < b →
              ∀ (J' : ℝ → E),
                S.IsJacobiAlong γ J' Set.univ →
                  J' a = 0 → J' b = 0 → (∀ (μ : ℝ), S.covDA γ J' a ≠ μ • SingularityLab.Geometry.vel γ a) → False) →
          ∀ (t : ℝ), S.tidalA γ e t = 0
```

### 模块 `SingularityLab.Geometry.SG31Budget`（13 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_mats`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {a : ℝ},
  (∀ (i j : Fin d), S.gA γ (e i) (e j) a = if i = j then 1 else 0) →
    (∀ (j : Fin d), J j a = 0) →
      (∀ (j : Fin d), S.covDA γ (J j) a = e j a) → S.jacobiMatA γ e J a = 0 ∧ S.jacobiMatA' γ e J a = 1
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike_of_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ} {e J : Fin d → ℝ → E},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
            a ∈ I →
              a < t₁ →
                Set.Icc t₁ t₂ ⊆ I →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J t₁).det ≠ 0 →
                        SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                          ContinuousOn α (Set.Icc t₁ t₂) →
                            (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                              (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                  1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                    ∃ b ∈ Set.Ioc t₁ t₂, S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.BudgetFocusingNull S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.screen_components_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {c : Fin d → ℝ}
  {t : ℝ},
  (∀ (i : Fin d), ∑ j, c j * S.jacobiMatA γ e J t i j = 0) →
    ∀ (i : Fin d), S.gA γ (e i) (fun τ => ∑ j, c j • J j τ) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike_of_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ} {e : Fin d → ℝ → E},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      0 < d →
        ∀ {B₀ : Matrix (Fin d) (Fin d) ℝ},
          B₀.transpose = B₀ →
            ∀ {t₀ t₂ κ : ℝ} {α : ℝ → ℝ},
              t₀ ∈ I →
                Set.Icc t₀ t₂ ⊆ I →
                  B₀.trace = -(↑d * κ) →
                    ContinuousOn α (Set.Icc t₀ t₂) →
                      (∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t) →
                        (∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                          ∫ (t : ℝ) in t₀..t₂, α t < κ →
                            1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀) →
                              ∃ t₁ ∈ Set.Ioc t₀ t₂, SingularityLab.Geometry.SG31Spec.IsTLFocalForData S γ I e B₀ t₀ t₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA_diag`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ} {a b : ℝ},
  S.IsSpacetimeGeodesic γ I →
    (∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
      Set.Icc a b ⊆ I → ContinuousOn (fun t => (S.tidalA γ e t).trace) (Set.Icc a b)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull_of_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E}
  {e J : Fin d → ℝ → E},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
            a ∈ I →
              a < t₁ →
                Set.Icc t₁ t₂ ⊆ I →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J t₁).det ≠ 0 →
                        SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                          ContinuousOn α (Set.Icc t₁ t₂) →
                            (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                              (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                  1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                    ∃ b ∈ Set.Ioc t₁ t₂,
                                      S.IsConjugateAlong γ I a b ∧
                                        ∃ J',
                                          S.IsJacobiAlong γ J' I ∧
                                            J' a = 0 ∧
                                              J' b = 0 ∧ ∀ (μ : ℝ), S.covDA γ J' a ≠ μ • SingularityLab.Geometry.vel γ a
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero_surface`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ} {t₀ : ℝ},
  S.IsSpacetimeGeodesic γ I →
    t₀ ∈ I →
      (∀ t ∈ I, SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) →
        (∀ t ∈ I,
            SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) →
          S.jacobiMatA γ e J t₀ = 1 →
            ∀ {B₀ : Matrix (Fin d) (Fin d) ℝ},
              B₀.transpose = B₀ →
                S.jacobiMatA' γ e J t₀ = B₀ →
                  ∀ {t : ℝ},
                    t ∈ I → SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {e : Fin d → ℝ → E},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        ∀ {B₀ : Matrix (Fin d) (Fin d) ℝ},
          B₀.transpose = B₀ →
            ∀ {t₀ t₂ κ : ℝ} {α : ℝ → ℝ},
              t₀ ∈ I →
                Set.Icc t₀ t₂ ⊆ I →
                  B₀.trace = -(↑d * κ) →
                    ContinuousOn α (Set.Icc t₀ t₂) →
                      (∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t) →
                        (∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                          ∫ (t : ℝ) in t₀..t₂, α t < κ →
                            1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀) →
                              ∃ t₁ ∈ Set.Ioc t₀ t₂, SingularityLab.Geometry.SG31Spec.IsNullFocalForData S γ I e B₀ t₀ t₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_perp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ} {a : ℝ},
  S.IsSpacetimeGeodesic γ I →
    (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
      a ∈ I →
        (∀ (j : Fin d), J j a = 0) →
          (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
            (∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) a = 0) →
              ∀ (j : Fin d),
                ∀ t ∈ I,
                  S.gA γ (SingularityLab.Geometry.vel γ) (J j) t = 0 ∧
                    S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike S
```

### 模块 `SingularityLab.Geometry.SG31Consumer`（2 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer S
```

### 模块 `SingularityLab.Geometry.SG31Main`（3 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.completeTimelike_focus_noMax`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {d : ℕ},
  Module.finrank ℝ E = d + 1 →
    ∀ {γ : ℝ → X},
      S.IsSpacetimeGeodesic γ Set.univ →
        (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t < 0) →
          SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
            (∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t)) →
              ∃ a b,
                a < b ∧
                  S.IsConjugateAlong γ Set.univ a b ∧
                    ∀ (a' c : ℝ),
                      a' ≤ a →
                        b < c →
                          S.CCPiece γ a' c →
                            ∀ (C : Set X),
                              IsOpen C →
                                (∀ t ∈ Set.Icc a' c, γ t ∈ C) → ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn S C γ a' c
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG31Spec.SG31MainRoot S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.sg31FocusingParts`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X),
  SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing S ∧
    SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing S ∧
      SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer S ∧
        SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax S
```

### 模块 `SingularityLab.Geometry.SG31Ctl`（10 项）

#### `SingularityLab.Geometry.SG31Spec.ctl_ricA_gamT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamT t = 2
```

#### `SingularityLab.Geometry.SG31Spec.ctl_ricA_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamN t = 2
```

#### `SingularityLab.Geometry.SG31Spec.ctlPWNull30PK`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG31Spec.CtlPWNull30PK
```

#### `SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK
```

#### `SingularityLab.Geometry.SG31Spec.ctl_maximal_gamT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG23Spec.Spw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamT Set.univ
```

#### `SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw
```

#### `SingularityLab.Geometry.SG31Spec.ctlNonGenericK`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG31Spec.CtlNonGenericK
```

#### `SingularityLab.Geometry.SG31Spec.ctl_vel_gamN_ne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN t ≠ 0
```

#### `SingularityLab.Geometry.SG31Spec.ctl_maximal_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG23Spec.Spw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamN Set.univ
```

#### `SingularityLab.Geometry.SG31Spec.ctl_gA_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamN
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN) t =
    0
```

### 模块 `SingularityLab.Geometry.P07PlusSpec`（14 项）

#### `SingularityLab.Geometry.P07PlusSpec.HFixed`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyTimelike`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.OldFixed`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusWitnessIncomplete`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (E : Type u_1) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        (X : Type u_2) →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [Fact (Module.finrank ℝ E = 4)] → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusNegativeRicciOnTestLine`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusCandidateElimination`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (E : Type u_1) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        (X : Type u_2) →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [Fact (Module.finrank ℝ E = 4)] → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusNullHalfLineCompensation`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.IsCompleteTimelikeLine`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.IsCompleteNullLine`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.NewFixed`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusSameSpacetimePackage`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusNonemptyNull`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusWitness`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.P07PlusSpec.P07PlusTimelikeCompensation`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

### 模块 `SingularityLab.Geometry.P07PlusMain`（6 项）

#### `SingularityLab.Geometry.P07PlusSpec.p07PlusWitnessIncomplete`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)], SingularityLab.Geometry.P07PlusSpec.P07PlusWitnessIncomplete E X
```

#### `SingularityLab.Geometry.P07PlusSpec.p07PlusCandidateElimination`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)], SingularityLab.Geometry.P07PlusSpec.P07PlusCandidateElimination E X
```

#### `SingularityLab.Geometry.P07PlusSpec.p07Plus_causallyComplete_elimination`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.IsCausallyComplete →
    ¬(SingularityLab.Geometry.P07PlusSpec.HFixed S ∧ SingularityLab.Geometry.P07PlusSpec.NewFixed S)
```

#### `SingularityLab.Geometry.P07PlusSpec.p07Plus_planeWave_elimination`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (q : ℝ → ℝ) (hq : ContDiff ℝ (↑⊤) q), ¬(SingularityLab.Geometry.PlaneWave.spacetime q hq).CausalGeneric
```

#### `SingularityLab.Geometry.P07PlusSpec.p07Plus_flrw_elimination`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ (↑⊤) a) (hpos : ∀ (t : ℝ), 0 < a t),
  ¬((SingularityLab.Geometry.CosmicFlrw.spacetime a ha hpos).TimelikePlateauAverage ∧
      (SingularityLab.Geometry.CosmicFlrw.spacetime a ha hpos).CausalGeneric)
```

#### `SingularityLab.Geometry.P07PlusSpec.p07Plus_witness_incomplete`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X),
  SingularityLab.Geometry.P07PlusSpec.P07PlusSameSpacetimePackage S → ¬S.IsCausallyComplete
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

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-31 名称不含撇号的全部 91 个声明的 `#print axioms`（名称含撇号的 0 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-31 的纯构造与透明具名块（`pw3`、`PW3Props`、`FamilyStayIn`、`ConjugateScaleProps`、三个建设/排除根、`SpliceNoInteriorConjugate`、`MainRoot30` 与七个控制目标；下列沿用文字中的 SG-29 名称为历史模板：`LengthMaxIn`、`threeSplice`、`CornerSurgeryProps`、`MaxForcesProportionalProps`、`geodesicShift`、`geodesicTheta`、`GeodesicSpliceRigidityProps`、`MainRoot`，控制输入 `tlA`/`tlB`/`tlChain`/`nlA`/`nlB`/`nlChain`/`nlParam`/`npt`/`tcA`/`tcB`/`tcChain` 与五个控制目标、P0 两条）的深层 `#print`；§4 角点手术、§5 正比例、§6 仿射拼接刚性、重参工具，以及 §7.1/§7.2/§7.3 控制与关键控制引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.SG31Generic declares 31 constants
[dep-mod] SingularityLab.Geometry.SG31Conj declares 8 constants
[dep-mod] SingularityLab.Geometry.SG31Focus declares 13 constants
[dep-mod] SingularityLab.Geometry.SG31Budget declares 13 constants
[dep-mod] SingularityLab.Geometry.SG31Consumer declares 9 constants
[dep-mod] SingularityLab.Geometry.SG31Main declares 3 constants
[dep-mod] SingularityLab.Geometry.SG31Ctl declares 10 constants
[dep-mod] SingularityLab.Geometry.SG31Spec declares 23 constants
[dep-mod] SingularityLab.Geometry.SG31CtlSpec declares 10 constants
SG-DEP PASS: SG-31 modules 120 constants across 9 modules; the 57 core constants never reach the smooth LorentzMetric or LorentzSpacetime; 24 C1 constructions/targets store no SG-31 production theorem; LorentzSpacetimeC2 keeps exactly the seven SG-19 fields
[reg-input] target SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike (closed by SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike)
  (d : ℕ)  [data]
  (a✝⁸ : Module.finrank ℝ E = d + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (e : Fin d → ℝ → E)  [data]
  (J : Fin d → ℝ → E)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁷ : S.IsTimelikeFrameAlong γ e I)  [parallel orthonormal timelike frame along γ (data)]
  (a✝⁶ : ∀ (j : Fin d), S.IsJacobiAlong γ (J j) I)  [data]
  (a✝⁵ : a ∈ I)  [membership]
  (a✝⁴ : b ∈ I)  [membership]
  (a✝³ : a < b)  [strict order of the parameters / positive dimension / strict budget]
  (a✝² : ∀ (j : Fin d), J j a = 0)  [data]
  (a✝¹ : ∀ (j : Fin d), S.covDA γ (J j) a = e j a)  [data]
  (a✝ : (S.jacobiMatA γ e J b).det = 0)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
[reg-input] target SingularityLab.Geometry.SG31Spec.DetZeroConjNull (closed by SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull)
  (d : ℕ)  [data]
  (a✝⁸ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (l : ℝ → E)  [data]
  (e : Fin d → ℝ → E)  [data]
  (J : Fin d → ℝ → E)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁷ : S.IsNullFrameAlong γ l e I)  [parallel null screen frame along γ (data)]
  (a✝⁶ : ∀ (j : Fin d), S.IsJacobiAlong γ (J j) I)  [data]
  (a✝⁵ : a ∈ I)  [membership]
  (a✝⁴ : b ∈ I)  [membership]
  (a✝³ : a < b)  [strict order of the parameters / positive dimension / strict budget]
  (a✝² : ∀ (j : Fin d), J j a = 0)  [data]
  (a✝¹ : ∀ (j : Fin d), S.covDA γ (J j) a = e j a)  [data]
  (a✝ : (S.jacobiMatA γ e J b).det = 0)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
[reg-input] target SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj (closed by SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj)
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (J : ℝ → E)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (μ : ℝ)  [data]
  (a✝⁸ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (a✝⁷ : a ∈ I)  [membership]
  (a✝⁶ : b ∈ I)  [membership]
  (a✝⁵ : a < b)  [strict order of the parameters / positive dimension / strict budget]
  (a✝⁴ : SingularityLab.Geometry.vel γ b ≠ 0)  [non-degeneracy (non-zero velocity / non-zero determinant)]
  (a✝³ : S.IsJacobiAlong γ J I)  [actual C² Jacobi field (data)]
  (a✝² : J a = 0)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹ : J b = 0)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝ : S.covDA γ J a = μ • SingularityLab.Geometry.vel γ a)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
[reg-input] target SingularityLab.Geometry.SG31Spec.GenericTidalIff (closed by SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff)
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing (exempted for this target only, never an output): a✝ : Exists
[reg-input] target SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing (closed by SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing)
  (d : ℕ)  [data]
  (a✝⁴ : Module.finrank ℝ E = d + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (γ : ℝ → X)  [data]
  (a✝³ : S.IsSpacetimeGeodesic γ Set.univ)  [given space-time geodesic (data, not existence)]
  (a✝² : ∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t < 0)  [data]
  (a✝¹ : SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ))  [frozen plateau-average Ricci condition along γ (contract input)]
  (a✝ : ∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t))  [existence hypothesis of the contract (exempted per target, printed)]
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing (exempted for this target only, never an output): a✝² : Exists
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing (exempted for this target only, never an output): a✝ : Exists
[reg-input] target SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing (closed by SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing)
  (d : ℕ)  [data]
  (a✝⁵ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (γ : ℝ → X)  [data]
  (a✝⁴ : S.IsSpacetimeGeodesic γ Set.univ)  [given space-time geodesic (data, not existence)]
  (a✝³ : ∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0)  [data]
  (a✝² : ∃ t₀, SingularityLab.Geometry.vel γ t₀ ≠ 0)  [existence hypothesis of the contract (exempted per target, printed)]
  (a✝¹ : SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ))  [frozen plateau-average Ricci condition along γ (contract input)]
  (a✝ : ∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t))  [existence hypothesis of the contract (exempted per target, printed)]
[reg-input] allowed caller weight-profile continuity of SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike (exempted for this target only): a✝⁴ : ContinuousOn
  α (Set.Icc t₁ t₂)
[reg-input] target SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike (closed by SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike)
  (d : ℕ)  [data]
  (a✝¹⁵ : Module.finrank ℝ E = d + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹⁴ : 0 < d)  [strict order of the parameters / positive dimension / strict budget]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (e : Fin d → ℝ → E)  [data]
  (J : Fin d → ℝ → E)  [data]
  (a : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (t₂ : ℝ)  [data]
  (κ : ℝ)  [data]
  (α : ℝ → ℝ)  [data]
  (a✝¹³ : S.IsTimelikeFrameAlong γ e I)  [parallel orthonormal timelike frame along γ (data)]
  (a✝¹² : ∀ (j : Fin d), S.IsJacobiAlong γ (J j) I)  [data]
  (a✝¹¹ : a ∈ I)  [membership]
  (a✝¹⁰ : a < t₁)  [strict order of the parameters / positive dimension / strict budget]
  (a✝⁹ : Set.Icc t₁ t₂ ⊆ I)  [order of the parameters]
  (a✝⁸ : ∀ (j : Fin d), J j a = 0)  [data]
  (a✝⁷ : ∀ (j : Fin d), S.covDA γ (J j) a = e j a)  [data]
  (a✝⁶ : (S.jacobiMatA γ e J t₁).det ≠ 0)  [non-degeneracy (non-zero velocity / non-zero determinant)]
  (a✝⁵ : SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ))  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁴ : ContinuousOn α (Set.Icc t₁ t₂))  [caller weight profile α continuous on the segment (exempted per target, printed)]
  (a✝³ : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t)  [data]
  (a✝² : ∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t)  [data]
  (a✝¹ : ∫ (t : ℝ) in t₁..t₂, α t < κ)  [strict order of the parameters / positive dimension / strict budget]
  (a✝ : 1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁))  [order of the parameters]
[reg-input] allowed caller weight-profile continuity of SingularityLab.Geometry.SG31Spec.BudgetFocusingNull (exempted for this target only): a✝⁴ : ContinuousOn
  α (Set.Icc t₁ t₂)
[reg-input] target SingularityLab.Geometry.SG31Spec.BudgetFocusingNull (closed by SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull)
  (d : ℕ)  [data]
  (a✝¹⁵ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹⁴ : 0 < d)  [strict order of the parameters / positive dimension / strict budget]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (l : ℝ → E)  [data]
  (e : Fin d → ℝ → E)  [data]
  (J : Fin d → ℝ → E)  [data]
  (a : ℝ)  [data]
  (t₁ : ℝ)  [data]
  (t₂ : ℝ)  [data]
  (κ : ℝ)  [data]
  (α : ℝ → ℝ)  [data]
  (a✝¹³ : S.IsNullFrameAlong γ l e I)  [parallel null screen frame along γ (data)]
  (a✝¹² : ∀ (j : Fin d), S.IsJacobiAlong γ (J j) I)  [data]
  (a✝¹¹ : a ∈ I)  [membership]
  (a✝¹⁰ : a < t₁)  [strict order of the parameters / positive dimension / strict budget]
  (a✝⁹ : Set.Icc t₁ t₂ ⊆ I)  [order of the parameters]
  (a✝⁸ : ∀ (j : Fin d), J j a = 0)  [data]
  (a✝⁷ : ∀ (j : Fin d), S.covDA γ (J j) a = e j a)  [data]
  (a✝⁶ : (S.jacobiMatA γ e J t₁).det ≠ 0)  [non-degeneracy (non-zero velocity / non-zero determinant)]
  (a✝⁵ : SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ))  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁴ : ContinuousOn α (Set.Icc t₁ t₂))  [caller weight profile α continuous on the segment (exempted per target, printed)]
  (a✝³ : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t)  [data]
  (a✝² : ∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t)  [data]
  (a✝¹ : ∫ (t : ℝ) in t₁..t₂, α t < κ)  [strict order of the parameters / positive dimension / strict budget]
  (a✝ : 1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁))  [order of the parameters]
[reg-input] allowed caller weight-profile continuity of SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull (exempted for this target only): a✝⁴ : ContinuousOn
  α (Set.Icc t₀ t₂)
[reg-input] target SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull (closed by SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull)
  (d : ℕ)  [data]
  (a✝¹¹ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹⁰ : 0 < d)  [strict order of the parameters / positive dimension / strict budget]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (l : ℝ → E)  [data]
  (e : Fin d → ℝ → E)  [data]
  (B₀ : Matrix (Fin d) (Fin d) ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₂ : ℝ)  [data]
  (κ : ℝ)  [data]
  (α : ℝ → ℝ)  [data]
  (a✝⁹ : S.IsNullFrameAlong γ l e I)  [parallel null screen frame along γ (data)]
  (a✝⁸ : t₀ ∈ I)  [membership]
  (a✝⁷ : Set.Icc t₀ t₂ ⊆ I)  [order of the parameters]
  (a✝⁶ : B₀.transpose = B₀)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁵ : B₀.trace = -(↑d * κ))  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁴ : ContinuousOn α (Set.Icc t₀ t₂))  [caller weight profile α continuous on the segment (exempted per target, printed)]
  (a✝³ : ∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t)  [data]
  (a✝² : ∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t)  [data]
  (a✝¹ : ∫ (t : ℝ) in t₀..t₂, α t < κ)  [strict order of the parameters / positive dimension / strict budget]
  (a✝ : 1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀))  [order of the parameters]
[reg-input] allowed caller weight-profile continuity of SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike (exempted for this target only): a✝⁴ : ContinuousOn
  α (Set.Icc t₀ t₂)
[reg-input] target SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike (closed by SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike)
  (d : ℕ)  [data]
  (a✝¹¹ : Module.finrank ℝ E = d + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹⁰ : 0 < d)  [strict order of the parameters / positive dimension / strict budget]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (e : Fin d → ℝ → E)  [data]
  (B₀ : Matrix (Fin d) (Fin d) ℝ)  [data]
  (t₀ : ℝ)  [data]
  (t₂ : ℝ)  [data]
  (κ : ℝ)  [data]
  (α : ℝ → ℝ)  [data]
  (a✝⁹ : S.IsTimelikeFrameAlong γ e I)  [parallel orthonormal timelike frame along γ (data)]
  (a✝⁸ : t₀ ∈ I)  [membership]
  (a✝⁷ : Set.Icc t₀ t₂ ⊆ I)  [order of the parameters]
  (a✝⁶ : B₀.transpose = B₀)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁵ : B₀.trace = -(↑d * κ))  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁴ : ContinuousOn α (Set.Icc t₀ t₂))  [caller weight profile α continuous on the segment (exempted per target, printed)]
  (a✝³ : ∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t)  [data]
  (a✝² : ∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t)  [data]
  (a✝¹ : ∫ (t : ℝ) in t₀..t₂, α t < κ)  [strict order of the parameters / positive dimension / strict budget]
  (a✝ : 1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀))  [order of the parameters]
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer (exempted for this target only, never an output): a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.IsMaximalSpacetimeGeodesic
[reg-input] target SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer (closed by SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer)
  (d : ℕ)  [data]
  (a✝⁶ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝⁵ : 0 < d)  [strict order of the parameters / positive dimension / strict budget]
  (G : ℝ → X)  [data]
  (D : Set ℝ)  [data]
  (t₁ : ℝ)  [data]
  (θ₁ : ℝ)  [data]
  (a✝⁴ : S.IsMaximalSpacetimeGeodesic G D)  [declared maximal affine domain of the caller's geodesic (contract M3 data, exempted per target)]
  (a✝³ : 0 ∈ D)  [membership]
  (a✝² : S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) 0 = 0)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (a✝¹ : SingularityLab.Geometry.SG31Spec.C2ReconvergingAt S d G D t₁ θ₁)  [declared reconvergence data at t₁ with expansion θ₁ (contract M3 initial data)]
  (a✝ : ∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t)  [data]
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax (exempted for this target only, never an output): a✝² : Exists
[reg-input] allowed contract hypothesis of SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax (exempted for this target only, never an output): a✝ : Exists
[reg-input] target SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax (closed by SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax)
  (d : ℕ)  [data]
  (a✝⁵ : Module.finrank ℝ E = d + 1 + 1)  [equality of data (dimension / null velocity / zero values / trace / symmetry / expansion)]
  (γ : ℝ → X)  [data]
  (a✝⁴ : S.IsSpacetimeGeodesic γ Set.univ)  [given space-time geodesic (data, not existence)]
  (a✝³ : ∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t ≤ 0)  [data]
  (a✝² : ∃ t₀, SingularityLab.Geometry.vel γ t₀ ≠ 0)  [existence hypothesis of the contract (exempted per target, printed)]
  (a✝¹ : SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ))  [frozen plateau-average Ricci condition along γ (contract input)]
  (a✝ : ∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t))  [existence hypothesis of the contract (exempted per target, printed)]
[reg-input] target SingularityLab.Geometry.SG31Spec.SG31MainRoot (closed by SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot)
[reg-input] control SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK :
  SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK
[reg-input] control SingularityLab.Geometry.SG31Spec.ctlPWNull30PK :
  SingularityLab.Geometry.SG31Spec.CtlPWNull30PK
[reg-input] control SingularityLab.Geometry.SG31Spec.ctlNonGenericK :
  SingularityLab.Geometry.SG31Spec.CtlNonGenericK
[reg-input] control SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw :
  SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw
SG-REG-INPUT PASS: 13 general SG-31 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 179 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-27 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / uniqueness / EqOn / germ / Lipschitz premise or a field-regularity premise; the 10 per-target exemptions fixed by the SG-31 contract (HP genericity / non-degeneracy existence hypotheses, the declared maximal affine domain of the consumer, the caller's continuous weight profile α) are each printed above
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sub_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_sum_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_self_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.tidalFormC2_smul_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.genTensorC2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.exists_g_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_timelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.isGenericVecC2_iff_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.ricci_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_tidalFormC2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_timelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.isGenericAtC2_iff_tidalA_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.gA_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.ricA_comp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.frame_comb_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.conjugate_of_det_zero_null_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.continuous_tidalA_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_timelike_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.tidalA_eq_zero_null_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.isMaximal_of_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.continuousOn_tidalA_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.pointSource_mats' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike_of_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull_of_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.screen_components_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.wronskian_zero_surface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull_of_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike_of_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.sg31FocusingParts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.completeTimelike_focus_noMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_ricA_gamT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_ricA_gamN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_gA_gamN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_vel_gamN_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_maximal_gamT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctl_maximal_gamN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctlPWNull30PK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctlNonGenericK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.tidalFormC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.genTensorC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.IsGenericVecC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.IsGenericAtC2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.IsNullFocalForData' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.IsTLFocalForData' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.C2ReconvergingAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.DetZeroConjNull' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.GenericTidalIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.BudgetFocusingNull' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.SG31MainRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.CtlPWNull30PK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.CtlNonGenericK' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.SG31Spec.tidalFormC2.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → E → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T a b => ((M.g x) (M.riem x a T T)) b
def SingularityLab.Geometry.SG31Spec.genTensorC2.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → E → E → E → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T a b c d =>
  ((M.g x) T) a * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T b c * ((M.g x) T) d -
        ((M.g x) T) b * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a c * ((M.g x) T) d -
      ((M.g x) T) a * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T b d * ((M.g x) T) c +
    ((M.g x) T) b * SingularityLab.Geometry.SG31Spec.tidalFormC2 M x T a d * ((M.g x) T) c
def SingularityLab.Geometry.SG31Spec.IsGenericVecC2.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetricC2 E → E → E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T =>
  ∃ a b c d, SingularityLab.Geometry.SG31Spec.genTensorC2 M x T a b c d ≠ 0
def SingularityLab.Geometry.SG31Spec.IsGenericAtC2.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    x v =>
  SingularityLab.Geometry.SG31Spec.IsGenericVecC2 (S.met x) (↑(chartAt E x) x) v
def SingularityLab.Geometry.SG31Spec.IsNullFocalForData.{u_1, u_2} : {E : Type u_1} →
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
                      {d : ℕ} → (ℝ → X) → Set ℝ → (Fin d → ℝ → E) → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    {d} γ I e B₀ t₀ t₁ =>
  t₀ ∈ I ∧
    t₁ ∈ I ∧
      t₀ < t₁ ∧
        ∃ c J,
          c ≠ 0 ∧
            S.IsJacobiAlong γ J I ∧
              J t₀ = ∑ j, c j • e j t₀ ∧
                S.covDA γ J t₀ = ∑ i, B₀.mulVec c i • e i t₀ ∧
                  (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) J t = 0) ∧
                    ∃ β, J t₁ = β • SingularityLab.Geometry.vel γ t₁
def SingularityLab.Geometry.SG31Spec.IsTLFocalForData.{u_1, u_2} : {E : Type u_1} →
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
                      {d : ℕ} → (ℝ → X) → Set ℝ → (Fin d → ℝ → E) → Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    {d} γ I e B₀ t₀ t₁ =>
  t₀ ∈ I ∧
    t₁ ∈ I ∧
      t₀ < t₁ ∧
        ∃ c J,
          c ≠ 0 ∧
            S.IsJacobiAlong γ J I ∧
              J t₀ = ∑ j, c j • e j t₀ ∧
                S.covDA γ J t₀ = ∑ i, B₀.mulVec c i • e i t₀ ∧
                  (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) J t = 0) ∧ J t₁ = 0
def SingularityLab.Geometry.SG31Spec.C2ReconvergingAt.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → ℕ → (ℝ → X) → Set ℝ → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    d G D t₁ θ₁ =>
  ∃ l f J,
    S.IsNullFrameAlong G l f D ∧
      (∀ (j : Fin d), S.IsJacobiAlong G (J j) D) ∧
        (∀ (j : Fin d), J j 0 = 0) ∧
          (∀ (j : Fin d), S.covDA G (J j) 0 = f j 0) ∧
            t₁ ∈ D ∧
              0 < t₁ ∧
                (S.jacobiMatA G f J t₁).det ≠ 0 ∧
                  SingularityLab.MatrixODE.theta (S.jacobiMatA G f J t₁) (S.jacobiMatA' G f J t₁) = θ₁ ∧ θ₁ < 0
def SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 →
      ∀ (γ : ℝ → X) (I : Set ℝ) (e J : Fin d → ℝ → E) (a b : ℝ),
        S.IsTimelikeFrameAlong γ e I →
          (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
            a ∈ I →
              b ∈ I →
                a < b →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J b).det = 0 → S.IsConjugateAlong γ I a b
def SingularityLab.Geometry.SG31Spec.DetZeroConjNull.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e J : Fin d → ℝ → E) (a b : ℝ),
        S.IsNullFrameAlong γ l e I →
          (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
            a ∈ I →
              b ∈ I →
                a < b →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J b).det = 0 →
                        S.IsConjugateAlong γ I a b ∧
                          ∃ J',
                            S.IsJacobiAlong γ J' I ∧
                              J' a = 0 ∧
                                J' b = 0 ∧
                                  (∃ i, S.gA γ (e i) (S.covDA γ J') a ≠ 0) ∧
                                    ∀ (μ : ℝ), S.covDA γ J' a ≠ μ • SingularityLab.Geometry.vel γ a
def SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (γ : ℝ → X) (I : Set ℝ) (J : ℝ → E) (a b μ : ℝ),
    S.IsSpacetimeGeodesic γ I →
      a ∈ I →
        b ∈ I →
          a < b →
            SingularityLab.Geometry.vel γ b ≠ 0 →
              S.IsJacobiAlong γ J I →
                J a = 0 →
                  J b = 0 →
                    S.covDA γ J a = μ • SingularityLab.Geometry.vel γ a → μ = 0 ∧ ∀ t ∈ I, J t = 0 ∧ S.covDA γ J t = 0
def SingularityLab.Geometry.SG31Spec.GenericTidalIff.{u_1, u_2} : {E : Type u_1} →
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
  (∀ (d : ℕ),
      Module.finrank ℝ E = d + 1 →
        ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E) (t : ℝ),
          S.IsTimelikeFrameAlong γ e I →
            t ∈ I →
              (SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t) ↔
                S.tidalA γ e t ≠ 0)) ∧
    ∀ (d : ℕ),
      Module.finrank ℝ E = d + 1 + 1 →
        ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e : Fin d → ℝ → E) (t : ℝ),
          S.IsNullFrameAlong γ l e I →
            t ∈ I →
              (SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t) ↔
                S.tidalA γ e t ≠ 0)
def SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 →
      ∀ (γ : ℝ → X),
        S.IsSpacetimeGeodesic γ Set.univ →
          (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t < 0) →
            SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
              (∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t)) →
                S.IsMaximalSpacetimeGeodesic γ Set.univ ∧ ∃ a b, a < b ∧ S.IsConjugateAlong γ Set.univ a b
def SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ (γ : ℝ → X),
        S.IsSpacetimeGeodesic γ Set.univ →
          (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
            (∃ t₀, SingularityLab.Geometry.vel γ t₀ ≠ 0) →
              SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
                (∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t)) →
                  S.IsMaximalSpacetimeGeodesic γ Set.univ ∧
                    ∃ a b,
                      a < b ∧
                        S.IsConjugateAlong γ Set.univ a b ∧
                          ∃ J,
                            S.IsJacobiAlong γ J Set.univ ∧
                              J a = 0 ∧ J b = 0 ∧ ∀ (μ : ℝ), S.covDA γ J a ≠ μ • SingularityLab.Geometry.vel γ a
def SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 →
      0 < d →
        ∀ (γ : ℝ → X) (I : Set ℝ) (e J : Fin d → ℝ → E) (a t₁ t₂ κ : ℝ) (α : ℝ → ℝ),
          S.IsTimelikeFrameAlong γ e I →
            (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
              a ∈ I →
                a < t₁ →
                  Set.Icc t₁ t₂ ⊆ I →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                        (S.jacobiMatA γ e J t₁).det ≠ 0 →
                          SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                            ContinuousOn α (Set.Icc t₁ t₂) →
                              (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                                (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                  ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                    1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                      ∃ b ∈ Set.Ioc t₁ t₂, S.IsConjugateAlong γ I a b
def SingularityLab.Geometry.SG31Spec.BudgetFocusingNull.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e J : Fin d → ℝ → E) (a t₁ t₂ κ : ℝ) (α : ℝ → ℝ),
          S.IsNullFrameAlong γ l e I →
            (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
              a ∈ I →
                a < t₁ →
                  Set.Icc t₁ t₂ ⊆ I →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                        (S.jacobiMatA γ e J t₁).det ≠ 0 →
                          SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                            ContinuousOn α (Set.Icc t₁ t₂) →
                              (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                                (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                  ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                    1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                      ∃ b ∈ Set.Ioc t₁ t₂,
                                        S.IsConjugateAlong γ I a b ∧
                                          ∃ J',
                                            S.IsJacobiAlong γ J' I ∧
                                              J' a = 0 ∧
                                                J' b = 0 ∧
                                                  ∀ (μ : ℝ), S.covDA γ J' a ≠ μ • SingularityLab.Geometry.vel γ a
def SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        ∀ (γ : ℝ → X) (I : Set ℝ) (l : ℝ → E) (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ) (t₀ t₂ κ : ℝ)
          (α : ℝ → ℝ),
          S.IsNullFrameAlong γ l e I →
            t₀ ∈ I →
              Set.Icc t₀ t₂ ⊆ I →
                B₀.transpose = B₀ →
                  B₀.trace = -(↑d * κ) →
                    ContinuousOn α (Set.Icc t₀ t₂) →
                      (∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t) →
                        (∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                          ∫ (t : ℝ) in t₀..t₂, α t < κ →
                            1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀) →
                              ∃ t₁ ∈ Set.Ioc t₀ t₂, SingularityLab.Geometry.SG31Spec.IsNullFocalForData S γ I e B₀ t₀ t₁
def SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 →
      0 < d →
        ∀ (γ : ℝ → X) (I : Set ℝ) (e : Fin d → ℝ → E) (B₀ : Matrix (Fin d) (Fin d) ℝ) (t₀ t₂ κ : ℝ) (α : ℝ → ℝ),
          S.IsTimelikeFrameAlong γ e I →
            t₀ ∈ I →
              Set.Icc t₀ t₂ ⊆ I →
                B₀.transpose = B₀ →
                  B₀.trace = -(↑d * κ) →
                    ContinuousOn α (Set.Icc t₀ t₂) →
                      (∀ t ∈ Set.Icc t₀ t₂, 0 ≤ α t) →
                        (∀ t ∈ Set.Icc t₀ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                          ∫ (t : ℝ) in t₀..t₂, α t < κ →
                            1 ≤ (κ - ∫ (t : ℝ) in t₀..t₂, α t) * (t₂ - t₀) →
                              ∃ t₁ ∈ Set.Ioc t₀ t₂, SingularityLab.Geometry.SG31Spec.IsTLFocalForData S γ I e B₀ t₀ t₁
def SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        ∀ (G : ℝ → X) (D : Set ℝ) (t₁ θ₁ : ℝ),
          S.IsMaximalSpacetimeGeodesic G D →
            0 ∈ D →
              S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) 0 = 0 →
                SingularityLab.Geometry.SG31Spec.C2ReconvergingAt S d G D t₁ θ₁ →
                  (∀ t ∈ D, t₁ ≤ t → 0 ≤ S.ricA G t) →
                    (∃ b ∈ D,
                        t₁ < b ∧
                          b ≤ t₁ + ↑d / -θ₁ ∧
                            Set.Icc 0 b ⊆ D ∧
                              S.IsConjugateAlong G D 0 b ∧
                                ∀ c ∈ D,
                                  b < c →
                                    S.CCPiece G 0 c →
                                      ∀ (C : Set X),
                                        IsOpen C →
                                          (∀ t ∈ Set.Icc 0 c, G t ∈ C) →
                                            ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn S C G 0 c) ∨
                      ∀ t ∈ D, t < t₁ + ↑d / -θ₁
def SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (d : ℕ),
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ (γ : ℝ → X),
        S.IsSpacetimeGeodesic γ Set.univ →
          (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t ≤ 0) →
            (∃ t₀, SingularityLab.Geometry.vel γ t₀ ≠ 0) →
              SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
                (∃ t, SingularityLab.Geometry.SG31Spec.IsGenericAtC2 S (γ t) (SingularityLab.Geometry.vel γ t)) →
                  ∃ a b,
                    a < b ∧
                      S.IsConjugateAlong γ Set.univ a b ∧
                        ∀ (a' c : ℝ),
                          a' ≤ a →
                            b < c →
                              S.CCPiece γ a' c →
                                ∀ (C : Set X),
                                  IsOpen C →
                                    (∀ t ∈ Set.Icc a' c, γ t ∈ C) →
                                      ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn S C γ a' c
def SingularityLab.Geometry.SG31Spec.SG31MainRoot.{u_1, u_2} : {E : Type u_1} →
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
  SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike S ∧
    SingularityLab.Geometry.SG31Spec.DetZeroConjNull S ∧
      SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing S ∧
        SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing S ∧
          SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer S ∧
            SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax S
def SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamT Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamT
          (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT)
          (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamT) t =
        -1) ∧
    (∀ (t : ℝ), SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamT t = 2) ∧
      SingularityLab.MatrixODE.PlateauAverageNonneg
          (SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamT) ∧
        SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamT Set.univ 0 Real.pi
def SingularityLab.Geometry.SG31Spec.CtlPWNull30PK : Prop :=
SingularityLab.Geometry.SG23Spec.Spw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamN Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.SG23Spec.Spw.gA SingularityLab.Geometry.PlaneWave.gamN
          (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN)
          (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN) t =
        0) ∧
    (∀ (t : ℝ), SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN t ≠ 0) ∧
      (∀ (t : ℝ), SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamN t = 2) ∧
        SingularityLab.MatrixODE.PlateauAverageNonneg
            (SingularityLab.Geometry.SG23Spec.Spw.ricA SingularityLab.Geometry.PlaneWave.gamN) ∧
          SingularityLab.Geometry.SG23Spec.Spw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamN Set.univ 0
            Real.pi
def SingularityLab.Geometry.SG31Spec.CtlNonGenericK : Prop :=
∀ (x : SingularityLab.Geometry.Minkowski.E4),
  ¬SingularityLab.Geometry.SG31Spec.IsGenericAtC2 SingularityLab.Geometry.SG23Spec.Spw x
      (SingularityLab.Geometry.Minkowski.ev 1)
def SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw : Prop :=
SingularityLab.Geometry.SG31Spec.SG31MainRoot SingularityLab.Geometry.SG23Spec.Spw
@SingularityLab.Geometry.LorentzSpacetimeC2.sg31MainRoot.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.SG31MainRoot.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjTimelike.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.DetZeroConjTimelike.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.detZeroConjNull.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.DetZeroConjNull.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
    S
@SingularityLab.Geometry.LorentzSpacetimeC2.tangentJacobiNoConj.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.TangentJacobiNoConj.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.genericTidalIff.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.GenericTidalIff.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
    S
@SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualTimelikeFocusing.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.C2ActualTimelikeFocusing.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualNullFocusing.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.C2ActualNullFocusing.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingTimelike.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.BudgetFocusingTimelike.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.budgetFocusingNull.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.BudgetFocusingNull.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalNull.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.SurfaceDataFocalNull.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.surfaceDataFocalTimelike.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.SurfaceDataFocalTimelike.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.c2ActualFocusingConsumer.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.C2ActualFocusingConsumer.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.completeFocusNoMax.{u_1,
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
  @SingularityLab.Geometry.SG31Spec.CompleteFocusNoMax.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
SingularityLab.Geometry.SG31Spec.ctlPWTimelike30PK : SingularityLab.Geometry.SG31Spec.CtlPWTimelike30PK
SingularityLab.Geometry.SG31Spec.ctlPWNull30PK : SingularityLab.Geometry.SG31Spec.CtlPWNull30PK
SingularityLab.Geometry.SG31Spec.ctlNonGenericK : SingularityLab.Geometry.SG31Spec.CtlNonGenericK
SingularityLab.Geometry.SG31Spec.ctlRootsOnSpw : SingularityLab.Geometry.SG31Spec.CtlRootsOnSpw
```

