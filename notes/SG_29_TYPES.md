# SG-29 完整类型附录（自动生成自 `logs/sg29_run3/audit.log`）

审计结论行：

- `SG-ELISIONS: 201 public constants with ⋯ in the default print: 194 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 296 SingularityLab modules in the import closure, 7613 constants checked (5748 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-29 modules 95 constants across 14 modules; 16 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 35, all on the reuse list; Lorentz/LeviCivita algebra constants: 71); 24 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (0 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 27 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 38 positive calls`
- `SG-REG-INPUT PASS: 3 general SG-29 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 57 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders`
- `SG-AUDIT-LOCAL PASS: 28 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-29 新增 14 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.SG29Spec`（8 项）

#### `SingularityLab.Geometry.SG29Spec.geodesicShift`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.SG29Spec.threeSplice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {X : Type u_2} → (ℝ → X) → (ℝ → X) → (ℝ → X) → ℝ → ℝ → ℝ → X
```

#### `SingularityLab.Geometry.SG29Spec.geodesicTheta`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.SG29Spec.CornerSurgeryProps`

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

#### `SingularityLab.Geometry.SG29Spec.LengthMaxIn`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Set X → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps`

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

#### `SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps`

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

#### `SingularityLab.Geometry.SG29Spec.MainRoot`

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

### 模块 `SingularityLab.Geometry.SG29CtlSpec`（17 项）

#### `SingularityLab.Geometry.SG29Spec.nlChain`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.tcChain`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier
```

#### `SingularityLab.Geometry.SG29Spec.tlB`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.npt`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.ControlSHNullSplice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.tcA`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier
```

#### `SingularityLab.Geometry.SG29Spec.nlParam`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.Geometry.SG29Spec.tlA`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.nlA`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.tcB`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier
```

#### `SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.nlAxis`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.nlB`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.SG29Spec.ControlSHTLSplice`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.tlChain`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX
```

### 模块 `SingularityLab.Geometry.SG29P0Spec`（2 项）

#### `SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG29Spec.SHNullChainReadings`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

### 模块 `SingularityLab.Geometry.SG29Reparam`（9 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} (σ : ℝ → X) {u v : ℝ},
  u < v → S.properTimeC2 (fun t => σ ((t - u) / (v - u))) u v = S.properTimeC2 σ 0 1
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {σ : ℝ → X} {a b l m : ℝ},
  S.TLPiece σ a b → 0 < l → S.TLPiece (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.comp_affine'`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ},
  M.IsGeodesic c K → ∀ {l : ℝ}, l ≠ 0 → ∀ (m : ℝ), M.IsGeodesic (fun s => c (l * s + m)) ((fun s => l * s + m) ⁻¹' K)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} (σ : ℝ → X) {l : ℝ},
  0 < l → ∀ (m a b : ℝ), S.properTimeC2 (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l) = S.properTimeC2 σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {σ : ℝ → X} {a b l m : ℝ},
  S.CCPiece σ a b → 0 < l → S.CCPiece (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (σ : ℝ → X) (l m t : ℝ),
  SingularityLab.Geometry.vel (fun s => σ (l * s + m)) t = l • SingularityLab.Geometry.vel σ (l * t + m)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {l : ℝ}, l ≠ 0 → ∀ (c : ℝ), S.IsSpacetimeGeodesic (fun s => γ (l * s + c)) ((fun s => l * s + c) ⁻¹' I)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} (σ : ℝ → X) (l m t : ℝ),
  S.gA (fun s => σ (l * s + m)) (SingularityLab.Geometry.vel fun s => σ (l * s + m))
      (SingularityLab.Geometry.vel fun s => σ (l * s + m)) t =
    l ^ 2 * S.gA σ (SingularityLab.Geometry.vel σ) (SingularityLab.Geometry.vel σ) (l * t + m)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {σ : ℝ → X} {u v : ℝ},
  S.TLPiece σ 0 1 → u < v → S.TLPiece (fun t => σ ((t - u) / (v - u))) u v
```

### 模块 `SingularityLab.Geometry.SG29Surgery`（1 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG29Spec.CornerSurgeryProps S
```

### 模块 `SingularityLab.Geometry.SG29Proportional`（1 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps S
```

### 模块 `SingularityLab.Geometry.SG29Rigidity`（4 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (m k t : ℝ), ¬t ≤ m → SingularityLab.Geometry.SG29Spec.geodesicTheta m k t = m + k * (t - m)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (m k : ℝ), SingularityLab.Geometry.SG29Spec.geodesicShift m k m = m
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps S
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (m k s : ℝ), k ≠ 0 → SingularityLab.Geometry.SG29Spec.geodesicShift m k s = k⁻¹ * s + (m - k⁻¹ * m)
```

### 模块 `SingularityLab.Geometry.SG29MainRoot`（1 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG29Spec.MainRoot S
```

### 模块 `SingularityLab.Geometry.SG29P0`（2 项）

#### `SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption
```

#### `SingularityLab.Geometry.SG29Spec.shNullChainReadings`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.SHNullChainReadings
```

### 模块 `SingularityLab.Geometry.SG29CtlTL`（2 项）

#### `SingularityLab.Geometry.SG29Spec.gammaH_eq_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  SingularityLab.Geometry.HalfSpace.gammaH s =
    ↑SingularityLab.Geometry.HalfSpace.chart.symm (s • SingularityLab.Geometry.StrictC2.ev 0)
```

#### `SingularityLab.Geometry.SG29Spec.controlSHTLSplice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
```

### 模块 `SingularityLab.Geometry.SG29CtlNull`（2 项）

#### `SingularityLab.Geometry.SG29Spec.controlSHNullSplice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.ControlSHNullSplice
```

#### `SingularityLab.Geometry.SG29Spec.nlB.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀
  (Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4)
  (lam : ℝ),
  SingularityLab.Geometry.SG29Spec.nlB Φ lam =
    SingularityLab.Geometry.SG28Spec.shift
      (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
        (SingularityLab.Geometry.SG29Spec.nlAxis lam) (SingularityLab.Geometry.SG29Spec.nlAxis (3 * lam)))
```

### 模块 `SingularityLab.Geometry.SG29CtlSurgery`（2 项）

#### `SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery
```

#### `SingularityLab.Geometry.SG28Spec.nullChain.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀
  (Φ : SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4)
  (lam : ℝ),
  SingularityLab.Geometry.SG28Spec.nullChain Φ lam =
    SingularityLab.Geometry.SG28Spec.splice (SingularityLab.Geometry.SG28Spec.nullA Φ lam)
      (SingularityLab.Geometry.SG28Spec.nullB Φ lam) 1
```

### 模块 `SingularityLab.Geometry.SG29CtlNonlin`（10 项）

#### `SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam
```

#### `SingularityLab.Geometry.SG29Spec.nlParam_contDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), ContDiffAt ℝ 1 SingularityLab.Geometry.SG29Spec.nlParam t
```

#### `SingularityLab.Geometry.SG29Spec.npt_gA`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.HalfSpace.SH.gA SingularityLab.Geometry.SG29Spec.npt
      (SingularityLab.Geometry.vel SingularityLab.Geometry.SG29Spec.npt)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.SG29Spec.npt) t =
    -(1 + 2 * t) ^ 2
```

#### `SingularityLab.Geometry.SG29Spec.nlParam_continuous`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Continuous SingularityLab.Geometry.SG29Spec.nlParam
```

#### `SingularityLab.Geometry.SG29Spec.npt_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.vel SingularityLab.Geometry.SG29Spec.npt t =
    (1 + 2 * t) • SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.SG29Spec.npt_properTime`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {δ : ℝ},
  0 < δ → SingularityLab.Geometry.HalfSpace.SH.properTimeC2 SingularityLab.Geometry.SG29Spec.npt 0 δ = δ + δ ^ 2
```

#### `SingularityLab.Geometry.SG29Spec.nlParam.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.SG29Spec.nlParam t = t + t ^ 2
```

#### `SingularityLab.Geometry.SG29Spec.npt_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  deriv (fun s => ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.SG29Spec.npt s)) t =
    (1 + 2 * t) • SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.SG29Spec.npt_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.SG29Spec.npt t) =
    SingularityLab.Geometry.SG29Spec.nlParam t • SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.SG29Spec.nlParam_hasDerivAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), HasDerivAt SingularityLab.Geometry.SG29Spec.nlParam (1 + 2 * t) t
```

### 模块 `SingularityLab.Geometry.SG29CtlTwo`（9 项）

#### `SingularityLab.Geometry.SG29Spec.tc_gamma_tlPiece`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam a b : ℝ},
  3 * lam < 1 →
    a < b →
      Set.Icc a b ⊆ Set.Icc 0 (3 * lam) →
        SingularityLab.Geometry.TwoChart.S.TLPiece SingularityLab.Geometry.TwoChart.gamma a b
```

#### `SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29
```

#### `SingularityLab.Geometry.SG29Spec.tc_ePlus_fun`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (fun r => ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.TwoChart.gamma r)) =
  SingularityLab.Geometry.TwoChart.cPlus
```

#### `SingularityLab.Geometry.SG29Spec.tc_eMinus`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.TwoChart.gamma s) =
    s • SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.SG29Spec.tc_ePlus`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ),
  ↑SingularityLab.Geometry.TwoChart.ePlus (SingularityLab.Geometry.TwoChart.gamma s) =
    SingularityLab.Geometry.TwoChart.cPlus s
```

#### `SingularityLab.Geometry.SG29Spec.tc_timeField_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.TwoChart.S.timeField SingularityLab.Geometry.TwoChart.ePlus
      SingularityLab.Geometry.TwoChart.ePlus_mem (SingularityLab.Geometry.TwoChart.cPlus t) =
    SingularityLab.Geometry.StrictC2.ev 0 + (2 * t) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.SG29Spec.tc_vel_B`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tcB lam) 1 =
      (2 * lam) • SingularityLab.Geometry.StrictC2.ev 0 + (4 * lam ^ 2) • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.SG29Spec.tc_metric_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  (((SingularityLab.Geometry.TwoChart.S.metric SingularityLab.Geometry.TwoChart.ePlus
              SingularityLab.Geometry.TwoChart.ePlus_mem).g
          (SingularityLab.Geometry.TwoChart.cPlus t))
        (SingularityLab.Geometry.StrictC2.ev 0 + (2 * t) • SingularityLab.Geometry.StrictC2.ev 1))
      (SingularityLab.Geometry.StrictC2.ev 0 + (2 * t) • SingularityLab.Geometry.StrictC2.ev 1) =
    -1
```

#### `SingularityLab.Geometry.SG29Spec.tc_vel_A`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {lam : ℝ},
  0 < lam →
    SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tcA lam) 1 =
      lam • SingularityLab.Geometry.StrictC2.ev 0 + (2 * lam ^ 2) • SingularityLab.Geometry.StrictC2.ev 1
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

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-29 名称不含撇号的全部 65 个声明的 `#print axioms`（名称含撇号的 2 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-29 的纯构造与透明具名块（`LengthMaxIn`、`threeSplice`、`CornerSurgeryProps`、`MaxForcesProportionalProps`、`geodesicShift`、`geodesicTheta`、`GeodesicSpliceRigidityProps`、`MainRoot`，控制输入 `tlA`/`tlB`/`tlChain`/`nlA`/`nlB`/`nlChain`/`nlParam`/`npt`/`tcA`/`tcB`/`tcChain` 与五个控制目标、P0 两条）的深层 `#print`；§4 角点手术、§5 正比例、§6 仿射拼接刚性、重参工具，以及 §7.1/§7.2/§7.3 控制与关键控制引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.SG29Reparam declares 13 constants
[dep-mod] SingularityLab.Geometry.SG29Surgery declares 1 constants
[dep-mod] SingularityLab.Geometry.SG29Proportional declares 1 constants
[dep-mod] SingularityLab.Geometry.SG29Rigidity declares 11 constants
[dep-mod] SingularityLab.Geometry.SG29MainRoot declares 1 constants
[dep-mod] SingularityLab.Geometry.SG29P0 declares 2 constants
[dep-mod] SingularityLab.Geometry.SG29CtlTL declares 2 constants
[dep-mod] SingularityLab.Geometry.SG29CtlNull declares 2 constants
[dep-mod] SingularityLab.Geometry.SG29CtlSurgery declares 2 constants
[dep-mod] SingularityLab.Geometry.SG29CtlNonlin declares 10 constants
[dep-mod] SingularityLab.Geometry.SG29CtlTwo declares 9 constants
[dep-mod] SingularityLab.Geometry.SG29Spec declares 8 constants
[dep-mod] SingularityLab.Geometry.SG29CtlSpec declares 29 constants
[dep-mod] SingularityLab.Geometry.SG29P0Spec declares 4 constants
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
SG-DEP PASS: SG-29 modules 95 constants across 14 modules; 16 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth exp / normal neighbourhood / second/length variation / non-maximality / conjugate / control / bridge / HP constant (frozen metric-independent tools reached: 35, all on the reuse list; Lorentz/LeviCivita algebra constants: 71); 24 control constants never reach the old smooth SecondVariation / LengthVariation / NonMaximal / Conjugate / ConjugateNull / NullNonMax / IndexForm / Jacobi / AlongFrame / flow / exp / HP modules, and outside the plane-wave control (0 constants, one-way smooth→C² bridge permitted) stay inside core + SG-17 … SG-25 layers + their targets + Minkowski pointwise form + reuse list with no bridge; 0 constructions and 27 C1 targets/blocks/inputs store no SG-28 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 38 positive calls
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.CornerSurgeryProps: a✝⁹ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.CornerSurgeryProps: a✝⁸ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] target SingularityLab.Geometry.SG29Spec.CornerSurgeryProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps)
  (C : Set X)  [data]
  (a✝¹² : IsOpen C)  [data]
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
  (a✝⁶ : ∀ t ∈ Set.Icc a m, σ₀ t ∈ C)  [data]
  (a✝⁵ : ∀ t ∈ Set.Icc m b, σ₁ t ∈ C)  [data]
  (a✝⁴ : ∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m)  [data]
  (α : ℝ)  [data]
  (β : ℝ)  [data]
  (a✝³ : a < α)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝² : α < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝¹ : m < β)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝ : β < b)  [order of the endpoints / negative actual total index (§4 input)]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps: a✝⁵ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps: a✝ : SingularityLab.Geometry.SG29Spec.LengthMaxIn
[reg-input] target SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps)
  (C : Set X)  [data]
  (a✝⁸ : IsOpen C)  [data]
  (σ₀ : ℝ → X)  [data]
  (σ₁ : ℝ → X)  [data]
  (a : ℝ)  [data]
  (m : ℝ)  [data]
  (b : ℝ)  [data]
  (a✝⁷ : a < m)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁶ : m < b)  [order of the endpoints / negative actual total index (§4 input)]
  (a✝⁵ : S.CCPiece σ₀ a m)  [data]
  (a✝⁴ : S.CCPiece σ₁ m b)  [data]
  (a✝³ : σ₀ m = σ₁ m)  [equality of data (null velocity / zero values / junction match / P(t₁) = −D_tJ(t₁))]
  (a✝² : ∀ t ∈ Set.Icc a m, σ₀ t ∈ C)  [data]
  (a✝¹ : ∀ t ∈ Set.Icc m b, σ₁ t ∈ C)  [data]
  (a✝ : SingularityLab.Geometry.SG29Spec.LengthMaxIn S C (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m) a b)  [data]
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps: a✝⁵ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps: a✝⁴ : SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
[reg-input] allowed declared piece data in SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps: a✝ : SingularityLab.Geometry.SG29Spec.LengthMaxIn
[reg-input] target SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps (closed by SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps)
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
[reg-input] control SingularityLab.Geometry.SG29Spec.controlSHTLSplice :
  SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
[reg-input] control SingularityLab.Geometry.SG29Spec.controlSHNullSplice :
  SingularityLab.Geometry.SG29Spec.ControlSHNullSplice
[reg-input] control SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery :
  SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery
[reg-input] control SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam :
  SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam
[reg-input] control SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29 :
  SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29
[reg-input] control SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption :
  SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption
[reg-input] control SingularityLab.Geometry.SG29Spec.shNullChainReadings :
  SingularityLab.Geometry.SG29Spec.SHNullChainReadings
SG-REG-INPUT PASS: 3 general SG-29 targets over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 57 hypothesis binders (closed by theorems of exactly these types): no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, PlaneWave, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 … SG-28 property-block / LocalComparisonAt / LocRep / famC / exp construction / log / inverse / equivalence / fderiv / existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise; the only non-order/membership/equality binders are the DECLARED piece data of contract §3/§4 (`CCPiece`, `PWC2`, `IsPWFutureCausalC2`, `IsPWFutureTimelikeC2`, `logRel0`, and membership in the declared §4 balls `chartBallSet e (e p) ro/ri`) as hypotheses about the caller's own curves and points, each printed above; 0 C1Along binders
'SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG29Spec.shNullChainReadings' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.gammaH_eq_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.controlSHTLSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.controlSHNullSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlParam_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlParam_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlParam_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt_gA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt_properTime' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_eMinus' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_ePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_ePlus_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_metric_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_timeField_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_gamma_tlPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_vel_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tc_vel_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.LengthMaxIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.threeSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.CornerSurgeryProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.geodesicShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.geodesicTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG29Spec.MainRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tlA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tlB' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tlChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlAxis' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlB' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.nlParam' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.npt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.ControlSHTLSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.ControlSHNullSplice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tcA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tcB' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.tcChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.SG29Spec.SHNullChainReadings' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.SG29Spec.LengthMaxIn.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → Set X → (ℝ → X) → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    C c a b =>
  S.IsPWFutureCausalC2 c a b ∧
    (∀ t ∈ Set.Icc a b, c t ∈ C) ∧
      ∀ (d : ℝ → X) (u v : ℝ),
        S.IsPWFutureCausalC2 d u v →
          (∀ t ∈ Set.Icc u v, d t ∈ C) → d u = c a → d v = c b → S.properTimeC2 d u v ≤ S.properTimeC2 c a b
def SingularityLab.Geometry.SG29Spec.threeSplice.{u_2} : {X : Type u_2} → (ℝ → X) → (ℝ → X) → (ℝ → X) → ℝ → ℝ → ℝ → X :=
fun {X} σ₀ r σ₁ a' b' t => if t ≤ a' then σ₀ t else if t ≤ b' then r ((t - a') / (b' - a')) else σ₁ t
def SingularityLab.Geometry.SG29Spec.CornerSurgeryProps.{u_1, u_2} : {E : Type u_1} →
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
      ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ),
        a < m →
          m < b →
            S.CCPiece σ₀ a m →
              S.CCPiece σ₁ m b →
                σ₀ m = σ₁ m →
                  (∀ t ∈ Set.Icc a m, σ₀ t ∈ C) →
                    (∀ t ∈ Set.Icc m b, σ₁ t ∈ C) →
                      (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₁ m ≠ c • SingularityLab.Geometry.vel σ₀ m) →
                        ∀ (α β : ℝ),
                          a < α →
                            α < m →
                              m < β →
                                β < b →
                                  ∃ a' b' r,
                                    α < a' ∧
                                      a' < m ∧
                                        m < b' ∧
                                          b' < β ∧
                                            S.TLPiece r 0 1 ∧
                                              r 0 = σ₀ a' ∧
                                                r 1 = σ₁ b' ∧
                                                  (∀ t ∈ Set.Icc 0 1, r t ∈ C) ∧
                                                    S.properTimeC2 σ₀ a' m + S.properTimeC2 σ₁ m b' <
                                                        S.properTimeC2 r 0 1 ∧
                                                      S.IsPWFutureCausalC2
                                                          (SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r σ₁ a' b') a
                                                          b ∧
                                                        (∀ t ∈ Set.Icc a b,
                                                            SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r σ₁ a' b'
                                                                t ∈
                                                              C) ∧
                                                          SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r σ₁ a' b' a =
                                                              σ₀ a ∧
                                                            SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r σ₁ a' b'
                                                                  b =
                                                                σ₁ b ∧
                                                              Set.EqOn
                                                                  (SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r σ₁
                                                                    a' b')
                                                                  σ₀ (Set.Icc a a') ∧
                                                                Set.EqOn
                                                                    (SingularityLab.Geometry.SG29Spec.threeSplice σ₀ r
                                                                      σ₁ a' b')
                                                                    σ₁ (Set.Icc b' b) ∧
                                                                  S.properTimeC2
                                                                        (SingularityLab.Geometry.SG29Spec.threeSplice σ₀
                                                                          r σ₁ a' b')
                                                                        a b =
                                                                      S.properTimeC2 σ₀ a a' + S.properTimeC2 r 0 1 +
                                                                        S.properTimeC2 σ₁ b' b ∧
                                                                    S.properTimeC2
                                                                        (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁
                                                                          m)
                                                                        a b <
                                                                      S.properTimeC2
                                                                        (SingularityLab.Geometry.SG29Spec.threeSplice σ₀
                                                                          r σ₁ a' b')
                                                                        a b
def SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps.{u_1, u_2} : {E : Type u_1} →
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
      ∀ (σ₀ σ₁ : ℝ → X) (a m b : ℝ),
        a < m →
          m < b →
            S.CCPiece σ₀ a m →
              S.CCPiece σ₁ m b →
                σ₀ m = σ₁ m →
                  (∀ t ∈ Set.Icc a m, σ₀ t ∈ C) →
                    (∀ t ∈ Set.Icc m b, σ₁ t ∈ C) →
                      SingularityLab.Geometry.SG29Spec.LengthMaxIn S C (SingularityLab.Geometry.SG28Spec.splice σ₀ σ₁ m)
                          a b →
                        ∃ k, 0 < k ∧ SingularityLab.Geometry.vel σ₁ m = k • SingularityLab.Geometry.vel σ₀ m
def SingularityLab.Geometry.SG29Spec.geodesicShift : ℝ → ℝ → ℝ → ℝ :=
fun m k s => m + (s - m) / k
def SingularityLab.Geometry.SG29Spec.geodesicTheta : ℝ → ℝ → ℝ → ℝ :=
fun m k t => if t ≤ m then t else m + k * (t - m)
def SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps.{u_1, u_2} : {E : Type u_1} →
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
                                        m ∈ J ∧
                                          Γ m = γ₀ m ∧
                                            SingularityLab.Geometry.vel Γ m = SingularityLab.Geometry.vel γ₀ m ∧
                                              I₀ ⊆ J ∧
                                                {s | SingularityLab.Geometry.SG29Spec.geodesicShift m k s ∈ I₁} ⊆ J ∧
                                                  Set.EqOn γ₀ Γ I₀ ∧
                                                    Set.EqOn
                                                        (fun s =>
                                                          γ₁ (SingularityLab.Geometry.SG29Spec.geodesicShift m k s))
                                                        Γ
                                                        {s |
                                                          SingularityLab.Geometry.SG29Spec.geodesicShift m k s ∈ I₁} ∧
                                                      Set.Icc a (m + k * (b - m)) ⊆ J ∧
                                                        Γ a = γ₀ a ∧
                                                          Γ (m + k * (b - m)) = γ₁ b ∧
                                                            S.IsPWFutureCausalC2 Γ a (m + k * (b - m)) ∧
                                                              (∀ t ∈ Set.Icc a (m + k * (b - m)), Γ t ∈ C) ∧
                                                                S.properTimeC2 Γ a (m + k * (b - m)) =
                                                                    S.properTimeC2
                                                                      (SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m)
                                                                      a b ∧
                                                                  ∀ t ∈ Set.Icc a b,
                                                                    SingularityLab.Geometry.SG28Spec.splice γ₀ γ₁ m t =
                                                                      Γ
                                                                        (SingularityLab.Geometry.SG29Spec.geodesicTheta
                                                                          m k t)
def SingularityLab.Geometry.SG29Spec.MainRoot.{u_1, u_2} : {E : Type u_1} →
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
  SingularityLab.Geometry.SG29Spec.CornerSurgeryProps S ∧
    SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps S ∧
      SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps S
def SingularityLab.Geometry.SG29Spec.tlA : ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun lam t => SingularityLab.Geometry.HalfSpace.gammaH (lam * t)
def SingularityLab.Geometry.SG29Spec.tlB : ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun lam t => SingularityLab.Geometry.HalfSpace.gammaH (lam + 2 * lam * (t - 1))
def SingularityLab.Geometry.SG29Spec.tlChain : ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun lam =>
  SingularityLab.Geometry.SG28Spec.splice (SingularityLab.Geometry.SG29Spec.tlA lam)
    (SingularityLab.Geometry.SG29Spec.tlB lam) 1
def SingularityLab.Geometry.SG29Spec.nlAxis : ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun t =>
  ↑SingularityLab.Geometry.HalfSpace.chart.symm
    (t • (SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2))
def SingularityLab.Geometry.SG29Spec.nlA : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
    (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) (SingularityLab.Geometry.SG29Spec.nlAxis lam)
def SingularityLab.Geometry.SG29Spec.nlB : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.SG28Spec.shift
    (SingularityLab.Geometry.HalfSpace.SH.radialC SingularityLab.Geometry.HalfSpace.chart Φ
      (SingularityLab.Geometry.SG29Spec.nlAxis lam) (SingularityLab.Geometry.SG29Spec.nlAxis (3 * lam)))
def SingularityLab.Geometry.SG29Spec.nlChain : (SingularityLab.Geometry.StrictC2.E4 →
    SingularityLab.Geometry.StrictC2.E4 → SingularityLab.Geometry.StrictC2.E4) →
  ℝ → ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun Φ lam =>
  SingularityLab.Geometry.SG28Spec.splice (SingularityLab.Geometry.SG29Spec.nlA Φ lam)
    (SingularityLab.Geometry.SG29Spec.nlB Φ lam) 1
def SingularityLab.Geometry.SG29Spec.nlParam : ℝ → ℝ :=
fun t => t + t ^ 2
def SingularityLab.Geometry.SG29Spec.npt : ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun t =>
  ↑SingularityLab.Geometry.HalfSpace.chart.symm
    (SingularityLab.Geometry.SG29Spec.nlParam t • SingularityLab.Geometry.StrictC2.ev 0)
def SingularityLab.Geometry.SG29Spec.tcA : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier :=
fun lam t => SingularityLab.Geometry.TwoChart.gamma (lam * t)
def SingularityLab.Geometry.SG29Spec.tcB : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier :=
fun lam t => SingularityLab.Geometry.TwoChart.gamma (lam + 2 * lam * (t - 1))
def SingularityLab.Geometry.SG29Spec.tcChain : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier :=
fun lam =>
  SingularityLab.Geometry.SG28Spec.splice (SingularityLab.Geometry.SG29Spec.tcA lam)
    (SingularityLab.Geometry.SG29Spec.tcB lam) 1
def SingularityLab.Geometry.SG29Spec.ControlSHTLSplice : Prop :=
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
              SingularityLab.Geometry.HalfSpace.SH.CCPiece (SingularityLab.Geometry.SG29Spec.tlA lam) 0 1 ∧
                SingularityLab.Geometry.HalfSpace.SH.CCPiece (SingularityLab.Geometry.SG29Spec.tlB lam) 1 2 ∧
                  SingularityLab.Geometry.SG29Spec.tlA lam 1 = SingularityLab.Geometry.SG29Spec.tlB lam 1 ∧
                    (∀ t ∈ Set.Icc 0 1, SingularityLab.Geometry.SG29Spec.tlA lam t ∈ R) ∧
                      (∀ t ∈ Set.Icc 1 2, SingularityLab.Geometry.SG29Spec.tlB lam t ∈ R) ∧
                        SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tlA lam) 1 =
                            lam • SingularityLab.Geometry.StrictC2.ev 0 ∧
                          SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tlB lam) 1 =
                              (2 * lam) • SingularityLab.Geometry.StrictC2.ev 0 ∧
                            SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                  (SingularityLab.Geometry.SG29Spec.tlChain lam) 0 2 =
                                3 * lam ∧
                              SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                                  (SingularityLab.Geometry.SG29Spec.tlChain lam) 0 2 ∧
                                (∃ k,
                                    0 < k ∧
                                      SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tlB lam) 1 =
                                        k • SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tlA lam) 1) ∧
                                  ∃ Γ J,
                                    SingularityLab.Geometry.HalfSpace.SH.IsMaximalSpacetimeGeodesic Γ J ∧
                                      1 ∈ J ∧
                                        Γ 0 = SingularityLab.Geometry.SG29Spec.tlA lam 0 ∧
                                          HasDerivWithinAt
                                              (fun t =>
                                                ↑SingularityLab.Geometry.HalfSpace.chart
                                                  (SingularityLab.Geometry.SG29Spec.tlChain lam t))
                                              (lam • SingularityLab.Geometry.StrictC2.ev 0) (Set.Iic 1) 1 ∧
                                            HasDerivWithinAt
                                                (fun t =>
                                                  ↑SingularityLab.Geometry.HalfSpace.chart
                                                    (SingularityLab.Geometry.SG29Spec.tlChain lam t))
                                                ((2 * lam) • SingularityLab.Geometry.StrictC2.ev 0) (Set.Ici 1) 1 ∧
                                              ¬DifferentiableAt ℝ
                                                  (fun t =>
                                                    ↑SingularityLab.Geometry.HalfSpace.chart
                                                      (SingularityLab.Geometry.SG29Spec.tlChain lam t))
                                                  1
def SingularityLab.Geometry.SG29Spec.ControlSHNullSplice : Prop :=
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
              SingularityLab.Geometry.HalfSpace.SH.properTimeC2 (SingularityLab.Geometry.SG29Spec.nlChain Φ lam) 0 2 =
                  0 ∧
                SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                    (SingularityLab.Geometry.SG29Spec.nlChain Φ lam) 0 2 ∧
                  (∃ k,
                      0 < k ∧
                        SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.nlB Φ lam) 1 =
                          k • SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.nlA Φ lam) 1) ∧
                    ∃ Γ J,
                      SingularityLab.Geometry.HalfSpace.SH.IsMaximalSpacetimeGeodesic Γ J ∧
                        SingularityLab.Geometry.HalfSpace.SH.gA Γ (SingularityLab.Geometry.vel Γ)
                              (SingularityLab.Geometry.vel Γ) 1 =
                            0 ∧
                          ¬SingularityLab.Geometry.HalfSpace.SH.TLPiece Γ 0 2
def SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery : Prop :=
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
            SingularityLab.Geometry.HalfSpace.SH.CCPiece (SingularityLab.Geometry.SG28Spec.nullA Φ lam) 0 1 ∧
              SingularityLab.Geometry.HalfSpace.SH.CCPiece (SingularityLab.Geometry.SG28Spec.nullB Φ lam) 1 2 ∧
                SingularityLab.Geometry.SG28Spec.nullA Φ lam 1 = SingularityLab.Geometry.SG28Spec.nullB Φ lam 1 ∧
                  (∀ t ∈ Set.Icc 0 1, SingularityLab.Geometry.SG28Spec.nullA Φ lam t ∈ R) ∧
                    (∀ t ∈ Set.Icc 1 2, SingularityLab.Geometry.SG28Spec.nullB Φ lam t ∈ R) ∧
                      ¬SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                          (SingularityLab.Geometry.SG28Spec.nullChain Φ lam) 0 2
def SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam : Prop :=
∃ δ ρ κ ro ri Φ,
  0 < δ ∧
    δ < 1 / 4 ∧
      SingularityLab.Geometry.SG29Spec.nlParam δ < ri ∧
        SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
            SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
            (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
          have R :=
            SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
              (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ro;
          (∀ t ∈ Set.Icc 0 δ, SingularityLab.Geometry.SG29Spec.npt t ∈ R) ∧
            SingularityLab.Geometry.SG29Spec.LengthMaxIn SingularityLab.Geometry.HalfSpace.SH R
                SingularityLab.Geometry.SG29Spec.npt 0 δ ∧
              (∃ k,
                  0 < k ∧
                    SingularityLab.Geometry.vel (fun t => SingularityLab.Geometry.SG29Spec.npt (t + δ / 2)) 0 =
                        k • SingularityLab.Geometry.vel (fun t => SingularityLab.Geometry.SG29Spec.npt (δ / 2 + t)) 0 ∧
                      k = 1) ∧
                ¬∃ Γ J,
                    SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic Γ J ∧
                      Set.Icc 0 δ ⊆ J ∧ Set.EqOn SingularityLab.Geometry.SG29Spec.npt Γ (Set.Icc 0 δ)
def SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29 : Prop :=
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
                SingularityLab.Geometry.TwoChart.S.CCPiece (SingularityLab.Geometry.SG29Spec.tcA lam) 0 1 ∧
                  SingularityLab.Geometry.TwoChart.S.CCPiece (SingularityLab.Geometry.SG29Spec.tcB lam) 1 2 ∧
                    SingularityLab.Geometry.SG29Spec.tcA lam 1 = SingularityLab.Geometry.SG29Spec.tcB lam 1 ∧
                      SingularityLab.Geometry.TwoChart.S.logRho SingularityLab.Geometry.TwoChart.eMinus
                            SingularityLab.Geometry.TwoChart.eMinus_mem Φm (SingularityLab.Geometry.TwoChart.H.symm 0)
                            (SingularityLab.Geometry.TwoChart.gamma (3 * lam)) =
                          3 * lam ∧
                        SingularityLab.Geometry.TwoChart.S.logRho SingularityLab.Geometry.TwoChart.ePlus
                              SingularityLab.Geometry.TwoChart.ePlus_mem Φp (SingularityLab.Geometry.TwoChart.H.symm 0)
                              (SingularityLab.Geometry.TwoChart.gamma (3 * lam)) =
                            3 * lam ∧
                          SingularityLab.Geometry.TwoChart.S.properTimeC2 (SingularityLab.Geometry.SG29Spec.tcChain lam)
                                0 2 =
                              3 * lam ∧
                            chartAt SingularityLab.Geometry.HalfSpace.E4 (SingularityLab.Geometry.SG29Spec.tcA lam 1) =
                                SingularityLab.Geometry.TwoChart.ePlus ∧
                              SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tcA lam) 1 =
                                  lam • SingularityLab.Geometry.StrictC2.ev 0 +
                                    (2 * lam ^ 2) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tcB lam) 1 =
                                    (2 * lam) • SingularityLab.Geometry.StrictC2.ev 0 +
                                      (4 * lam ^ 2) • SingularityLab.Geometry.StrictC2.ev 1 ∧
                                  SingularityLab.Geometry.vel (SingularityLab.Geometry.SG29Spec.tcA lam) 1 ≠
                                      lam • SingularityLab.Geometry.StrictC2.ev 0 ∧
                                    (∀ t ∈ Set.Icc 0 1, SingularityLab.Geometry.SG29Spec.tcA lam t ∈ Rm) ∧
                                      (∀ t ∈ Set.Icc 1 2, SingularityLab.Geometry.SG29Spec.tcB lam t ∈ Rm) ∧
                                        (∀ t ∈ Set.Icc 0 1, SingularityLab.Geometry.SG29Spec.tcA lam t ∈ Rp) ∧
                                          (∀ t ∈ Set.Icc 1 2, SingularityLab.Geometry.SG29Spec.tcB lam t ∈ Rp) ∧
                                            SingularityLab.Geometry.SG29Spec.LengthMaxIn
                                                SingularityLab.Geometry.TwoChart.S Rm
                                                (SingularityLab.Geometry.SG29Spec.tcChain lam) 0 2 ∧
                                              SingularityLab.Geometry.SG29Spec.LengthMaxIn
                                                  SingularityLab.Geometry.TwoChart.S Rp
                                                  (SingularityLab.Geometry.SG29Spec.tcChain lam) 0 2 ∧
                                                (∃ k,
                                                    0 < k ∧
                                                      SingularityLab.Geometry.vel
                                                          (SingularityLab.Geometry.SG29Spec.tcB lam) 1 =
                                                        k •
                                                          SingularityLab.Geometry.vel
                                                            (SingularityLab.Geometry.SG29Spec.tcA lam) 1) ∧
                                                  ∃ Γ J,
                                                    SingularityLab.Geometry.TwoChart.S.IsMaximalSpacetimeGeodesic Γ J ∧
                                                      1 ∈ J ∧
                                                        Γ 0 = SingularityLab.Geometry.SG29Spec.tcA lam 0 ∧
                                                          SingularityLab.Geometry.TwoChart.S.properTimeC2 Γ 0 3 =
                                                            3 * lam
def SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      SingularityLab.Geometry.SG28Spec.RadialChainProps SingularityLab.Geometry.HalfSpace.SH
          SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
          (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)) ro ri Φ ∧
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
                        (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                        ri ∧
                    y ∈
                        SingularityLab.Geometry.chartBallSet SingularityLab.Geometry.HalfSpace.chart
                          (↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                          ri ∧
                      x ≠ z ∧
                        z ≠ y ∧
                          SingularityLab.Geometry.HalfSpace.SH.logRel0 SingularityLab.Geometry.HalfSpace.chart
                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x z ∧
                            SingularityLab.Geometry.HalfSpace.SH.logRel0 SingularityLab.Geometry.HalfSpace.chart
                                SingularityLab.Geometry.HalfSpace.chart_mem Φ z y ∧
                              (∀ (c : ℝ),
                                  0 < c →
                                    SingularityLab.Geometry.vel
                                        (SingularityLab.Geometry.SG28Spec.shift
                                          (SingularityLab.Geometry.HalfSpace.SH.radialC
                                            SingularityLab.Geometry.HalfSpace.chart Φ z y))
                                        1 ≠
                                      c •
                                        SingularityLab.Geometry.vel
                                          (SingularityLab.Geometry.HalfSpace.SH.radialC
                                            SingularityLab.Geometry.HalfSpace.chart Φ x z)
                                          1) ∧
                                SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                      (SingularityLab.Geometry.SG28Spec.splice
                                        (SingularityLab.Geometry.HalfSpace.SH.radialC
                                          SingularityLab.Geometry.HalfSpace.chart Φ x z)
                                        (SingularityLab.Geometry.SG28Spec.shift
                                          (SingularityLab.Geometry.HalfSpace.SH.radialC
                                            SingularityLab.Geometry.HalfSpace.chart Φ z y))
                                        1)
                                      0 2 =
                                    SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                                        SingularityLab.Geometry.HalfSpace.chart_mem Φ x z +
                                      SingularityLab.Geometry.HalfSpace.SH.logRho
                                        SingularityLab.Geometry.HalfSpace.chart
                                        SingularityLab.Geometry.HalfSpace.chart_mem Φ z y ∧
                                  SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                        (SingularityLab.Geometry.SG28Spec.splice
                                          (SingularityLab.Geometry.HalfSpace.SH.radialC
                                            SingularityLab.Geometry.HalfSpace.chart Φ x z)
                                          (SingularityLab.Geometry.SG28Spec.shift
                                            (SingularityLab.Geometry.HalfSpace.SH.radialC
                                              SingularityLab.Geometry.HalfSpace.chart Φ z y))
                                          1)
                                        0 2 <
                                      SingularityLab.Geometry.HalfSpace.SH.logRho
                                        SingularityLab.Geometry.HalfSpace.chart
                                        SingularityLab.Geometry.HalfSpace.chart_mem Φ x y ∧
                                    SingularityLab.Geometry.HalfSpace.SH.logRelT SingularityLab.Geometry.HalfSpace.chart
                                        SingularityLab.Geometry.HalfSpace.chart_mem Φ x y ∧
                                      SingularityLab.Geometry.HalfSpace.SH.TLPiece
                                          (SingularityLab.Geometry.HalfSpace.SH.radialC
                                            SingularityLab.Geometry.HalfSpace.chart Φ x y)
                                          0 1 ∧
                                        SingularityLab.Geometry.HalfSpace.SH.properTimeC2
                                              (SingularityLab.Geometry.HalfSpace.SH.radialC
                                                SingularityLab.Geometry.HalfSpace.chart Φ x y)
                                              0 1 =
                                            SingularityLab.Geometry.HalfSpace.SH.logRho
                                              SingularityLab.Geometry.HalfSpace.chart
                                              SingularityLab.Geometry.HalfSpace.chart_mem Φ x y ∧
                                          ∀ t ∈ Set.Icc 0 1,
                                            SingularityLab.Geometry.HalfSpace.SH.radialC
                                                SingularityLab.Geometry.HalfSpace.chart Φ x y t ∈
                                              SingularityLab.Geometry.chartBallSet
                                                SingularityLab.Geometry.HalfSpace.chart
                                                (↑SingularityLab.Geometry.HalfSpace.chart
                                                  (↑SingularityLab.Geometry.HalfSpace.chart.symm 0))
                                                ro
def SingularityLab.Geometry.SG29Spec.SHNullChainReadings : Prop :=
↑SingularityLab.Geometry.HalfSpace.chart (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) = 0 ∧
  ∃ ρ κ ro ri Φ ε,
    SingularityLab.Geometry.SG27Spec.LocalComparisonAt SingularityLab.Geometry.HalfSpace.SH
        SingularityLab.Geometry.HalfSpace.chart SingularityLab.Geometry.HalfSpace.chart_mem
        (↑SingularityLab.Geometry.HalfSpace.chart.symm 0) ρ κ ro ri Φ ∧
      0 < ε ∧
        ∀ (lam : ℝ),
          0 < lam →
            lam < ε →
              SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                    SingularityLab.Geometry.HalfSpace.chart_mem Φ (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)
                    (SingularityLab.Geometry.SG27Spec.qNH lam) =
                  0 ∧
                SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                      SingularityLab.Geometry.HalfSpace.chart_mem Φ (SingularityLab.Geometry.SG27Spec.qNH lam)
                      (SingularityLab.Geometry.SG27Spec.qTH (2 * lam)) =
                    0 ∧
                  SingularityLab.Geometry.HalfSpace.SH.logRho SingularityLab.Geometry.HalfSpace.chart
                        SingularityLab.Geometry.HalfSpace.chart_mem Φ (↑SingularityLab.Geometry.HalfSpace.chart.symm 0)
                        (SingularityLab.Geometry.SG27Spec.qTH (2 * lam)) =
                      2 * lam ∧
                    SingularityLab.Geometry.HalfSpace.SH.properTimeC2 (SingularityLab.Geometry.SG28Spec.nullChain Φ lam)
                        0 2 =
                      0
@SingularityLab.Geometry.LorentzSpacetimeC2.cornerSurgeryProps.{u_1,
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
  @SingularityLab.Geometry.SG29Spec.CornerSurgeryProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.maxForcesProportionalProps.{u_1,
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
  @SingularityLab.Geometry.SG29Spec.MaxForcesProportionalProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.geodesicSpliceRigidityProps.{u_1,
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
  @SingularityLab.Geometry.SG29Spec.GeodesicSpliceRigidityProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
@SingularityLab.Geometry.LorentzSpacetimeC2.mainRoot.{u_1,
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
  @SingularityLab.Geometry.SG29Spec.MainRoot.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_eq : ∀ (m k s : Real)
  (hk : @Ne.{1} Real k (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Eq.{1} Real (SingularityLab.Geometry.SG29Spec.geodesicShift m k s)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Inv.inv.{0} Real Real.instInv k) s)
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) m
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Inv.inv.{0} Real Real.instInv k) m)))
SingularityLab.Geometry.LorentzSpacetimeC2.geodesicShift_self : ∀ (m k : Real),
  @Eq.{1} Real (SingularityLab.Geometry.SG29Spec.geodesicShift m k m) m
SingularityLab.Geometry.LorentzSpacetimeC2.geodesicTheta_eq : ∀ (m k t : Real)
  (ht : Not (@LE.le.{0} Real Real.instLE t m)),
  @Eq.{1} Real (SingularityLab.Geometry.SG29Spec.geodesicTheta m k t)
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) m
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) k
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t m)))
@SingularityLab.Geometry.LorentzSpacetimeC2.vel_comp_affine_local.{u_1,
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
  (σ : Real → X) (l m t : Real),
  @Eq.{u_1 + 1} E
    (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
      (fun (s : Real) =>
        σ
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
      t)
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
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l t) m)))
@SingularityLab.Geometry.LorentzSpacetimeC2.gA_comp_affine.{u_1,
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
  (σ : Real → X) (l m t : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      S
      (fun (s : Real) =>
        σ
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 fun (s : Real) =>
        σ
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 fun (s : Real) =>
        σ
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
      t)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
      (@HPow.hPow.{0, 0, 0} Real Nat Real
        (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) l
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (@SingularityLab.Geometry.LorentzSpacetimeC2.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S σ (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ)
        (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ)
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l t) m)))
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_affine.{u_1,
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
  (σ : Real → X) {l : Real}
  (hl : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) l)
  (m a b : Real),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S
      (fun (s : Real) =>
        σ
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) a m) l)
      (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) b m) l))
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ a b)
@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2_comp_div.{u_1,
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
  (σ : Real → X) {u v : Real} (huv : @LT.lt.{0} Real Real.instLT u v),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S
      (fun (t : Real) =>
        σ
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t u)
            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) v u)))
      u v)
    (@SingularityLab.Geometry.LorentzSpacetimeC2.properTimeC2.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 S σ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
@SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_affine.{u_1,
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
  {σ : Real → X} {a b l m : Real}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ a b)
  (hl : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) l),
  @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
    (fun (s : Real) =>
      σ
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) a m) l)
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) b m) l)
@SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.comp_affine.{u_1,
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
  {σ : Real → X} {a b l m : Real}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ a b)
  (hl : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) l),
  @SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
    (fun (s : Real) =>
      σ
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) m))
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) a m) l)
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) b m) l)
@SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.comp_div.{u_1,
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
  {σ : Real → X} {u v : Real}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S σ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
  (huv : @LT.lt.{0} Real Real.instLT u v),
  @SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S
    (fun (t : Real) =>
      σ
        (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t u)
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) v u)))
    u v
@SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.comp_affine'.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  {l : Real} (hl : @Ne.{1} Real l (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (c : Real),
  @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S
    (fun (s : Real) =>
      γ
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) c))
    (@Set.preimage.{0, 0} Real Real
      (fun (s : Real) =>
        @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) l s) c)
      I)
SingularityLab.Geometry.SG29Spec.controlSHTLSplice : SingularityLab.Geometry.SG29Spec.ControlSHTLSplice
SingularityLab.Geometry.SG29Spec.controlSHNullSplice : SingularityLab.Geometry.SG29Spec.ControlSHNullSplice
SingularityLab.Geometry.SG29Spec.controlSHNullCornerSurgery : SingularityLab.Geometry.SG29Spec.ControlSHNullCornerSurgery
SingularityLab.Geometry.SG29Spec.controlSHNonlinearParam : SingularityLab.Geometry.SG29Spec.ControlSHNonlinearParam
SingularityLab.Geometry.SG29Spec.controlTwoChartStrict29 : SingularityLab.Geometry.SG29Spec.ControlTwoChartStrict29
SingularityLab.Geometry.SG29Spec.shNullRadialChainConsumption : SingularityLab.Geometry.SG29Spec.SHNullRadialChainConsumption
SingularityLab.Geometry.SG29Spec.shNullChainReadings : SingularityLab.Geometry.SG29Spec.SHNullChainReadings
```

