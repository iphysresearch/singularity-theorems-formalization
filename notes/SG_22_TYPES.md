# SG-22 完整类型附录（自动生成自 `logs/sg22_run1/audit.log`）

审计结论行：

- `SG-ELISIONS: 182 public constants with ⋯ in the default print: 175 proof arguments only, 7 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 216 SingularityLab modules in the import closure, 6530 constants checked (4910 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module traversal 7 / prefix 6`
- `SG-DEP PASS: SG-22 modules 187 constants across 8 modules; 37 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: 41, all on the reuse list; Lorentz/LeviCivita algebra constants: 67); 64 control constants stay inside core + SG-17 … SG-21 layers + their targets + Minkowski pointwise form + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); 13 constructions and 11 C1 targets/blocks store no SG-22 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 33 positive calls`
- `SG-REG-INPUT PASS: 2 core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 31 binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 property-block / LocRep / famC premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; 0 CurveDiffAt/AlongDiffAt binders; 0 explicit dimension equations; no bridge theorem`
- `SG-AUDIT-LOCAL PASS: 27 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-22 新增 8 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.C2HalfDefs`（35 项）

#### `SingularityLab.Geometry.HalfSpace.E4`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Type
```

#### `SingularityLab.Geometry.HalfSpace.coord_mk`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y : SingularityLab.Geometry.HalfSpace.E4) (hy : y ∈ SingularityLab.Geometry.HalfSpace.U),
  SingularityLab.Geometry.HalfSpace.coord (SingularityLab.Geometry.HalfSpace.mk y hy) = y
```

#### `SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  TopologicalSpace SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Topology.IsOpenEmbedding SingularityLab.Geometry.HalfSpace.coord
```

#### `SingularityLab.Geometry.HalfSpace.fderiv_transition_self`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {y : SingularityLab.Geometry.HalfSpace.E4},
  y ∈
      (SingularityLab.Geometry.transition SingularityLab.Geometry.HalfSpace.chart
          SingularityLab.Geometry.HalfSpace.chart).source →
    fderiv ℝ
        (↑(SingularityLab.Geometry.transition SingularityLab.Geometry.HalfSpace.chart
            SingularityLab.Geometry.HalfSpace.chart))
        y =
      ContinuousLinearMap.id ℝ SingularityLab.Geometry.HalfSpace.E4
```

#### `SingularityLab.Geometry.HalfSpace.coord_injective`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Function.Injective SingularityLab.Geometry.HalfSpace.coord
```

#### `SingularityLab.Geometry.HalfSpace.chart.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.chart =
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.coord
    SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord
```

#### `SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ChartedSpace SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.mk_coord`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX),
  SingularityLab.Geometry.HalfSpace.mk (SingularityLab.Geometry.HalfSpace.coord x) ⋯ = x
```

#### `SingularityLab.Geometry.HalfSpace.atlas_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  atlas SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX =
  {SingularityLab.Geometry.HalfSpace.chart}
```

#### `SingularityLab.Geometry.HalfSpace.HX`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Type
```

#### `SingularityLab.Geometry.HalfSpace.SH`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzSpacetimeC2 SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  HasGroupoid SingularityLab.Geometry.HalfSpace.HX
  (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ SingularityLab.Geometry.HalfSpace.E4))
```

#### `SingularityLab.Geometry.HalfSpace.instT2SpaceHX`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  T2Space SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.coord`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.HX → SingularityLab.Geometry.HalfSpace.E4
```

#### `SingularityLab.Geometry.HalfSpace.mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {y : SingularityLab.Geometry.HalfSpace.E4}, y ∈ SingularityLab.Geometry.HalfSpace.U ↔ y 1 < 1
```

#### `SingularityLab.Geometry.HalfSpace.chart_symm_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {y : SingularityLab.Geometry.HalfSpace.E4} (hy : y ∈ SingularityLab.Geometry.HalfSpace.U),
  ↑SingularityLab.Geometry.HalfSpace.chart.symm y = SingularityLab.Geometry.HalfSpace.mk y hy
```

#### `SingularityLab.Geometry.HalfSpace.eta_e0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.StrictC2.ev 0))
    (SingularityLab.Geometry.StrictC2.ev 0) =
  -1
```

#### `SingularityLab.Geometry.HalfSpace.mem_atlas_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {e : OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4},
  e ∈ atlas SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX ↔
    e = SingularityLab.Geometry.HalfSpace.chart
```

#### `SingularityLab.Geometry.HalfSpace.mk`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (y : SingularityLab.Geometry.HalfSpace.E4) →
  y ∈ SingularityLab.Geometry.HalfSpace.U → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.chart`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
```

#### `SingularityLab.Geometry.HalfSpace.chart_target`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.chart.target = SingularityLab.Geometry.HalfSpace.U
```

#### `SingularityLab.Geometry.HalfSpace.chart_source`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.chart.source = Set.univ
```

#### `SingularityLab.Geometry.HalfSpace.instNonemptyHX`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Nonempty SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.flat`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4 →
  SingularityLab.Geometry.LorentzMetricC2 SingularityLab.Geometry.HalfSpace.E4
```

#### `SingularityLab.Geometry.HalfSpace.isOpen_U`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  IsOpen SingularityLab.Geometry.HalfSpace.U
```

#### `SingularityLab.Geometry.HalfSpace.chart_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX),
  ↑SingularityLab.Geometry.HalfSpace.chart x = SingularityLab.Geometry.HalfSpace.coord x
```

#### `SingularityLab.Geometry.HalfSpace.transition_eq_self`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {y : SingularityLab.Geometry.HalfSpace.E4},
  y ∈ (SingularityLab.Geometry.HalfSpace.chart.symm.trans SingularityLab.Geometry.HalfSpace.chart).source →
    ↑(SingularityLab.Geometry.HalfSpace.chart.symm.trans SingularityLab.Geometry.HalfSpace.chart) y = y
```

#### `SingularityLab.Geometry.HalfSpace.chart_target.match_1_2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ (y : SingularityLab.Geometry.HalfSpace.E4) (motive : y ∈ Set.range SingularityLab.Geometry.HalfSpace.coord → Prop)
  (x : y ∈ Set.range SingularityLab.Geometry.HalfSpace.coord),
  (∀ (x : SingularityLab.Geometry.HalfSpace.HX) (hx : SingularityLab.Geometry.HalfSpace.coord x = y), motive ⋯) →
    motive x
```

#### `SingularityLab.Geometry.HalfSpace.chartAt_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX),
  chartAt SingularityLab.Geometry.HalfSpace.E4 x = SingularityLab.Geometry.HalfSpace.chart
```

#### `SingularityLab.Geometry.HalfSpace.gammaH`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SecondCountableTopology SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.U`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Set SingularityLab.Geometry.HalfSpace.E4
```

#### `SingularityLab.Geometry.HalfSpace.chart_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.chart ∈
  atlas SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX
```

#### `SingularityLab.Geometry.HalfSpace.coord_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX),
  SingularityLab.Geometry.HalfSpace.coord x ∈ SingularityLab.Geometry.HalfSpace.U
```

### 模块 `SingularityLab.Geometry.SG22Spec`（11 项）

#### `SingularityLab.Geometry.SG22Spec.ControlCompactN`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG22Spec.VariationProps`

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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop
```

#### `SingularityLab.Geometry.SG22Spec.NegativeHalfspace`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG22Spec.z0`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → E × E
```

#### `SingularityLab.Geometry.SG22Spec.FamilyProps`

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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop
```

#### `SingularityLab.Geometry.SG22Spec.jacPath`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → ℝ → (ℝ → E) → ℝ → E × E
```

#### `SingularityLab.Geometry.SG22Spec.RealizationProps`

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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop
```

#### `SingularityLab.Geometry.SG22Spec.NegativeChartBoundary`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG22Spec.CompactSegment`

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

#### `SingularityLab.Geometry.SG22Spec.ControlCompactT`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Prop
```

#### `SingularityLab.Geometry.SG22Spec.EndpointProps`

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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop
```

### 模块 `SingularityLab.Geometry.C2CompactBase`（9 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {p : X} {v : E} {t₀ : ℝ} {σ : ℝ → X} {K : Set ℝ},
  S.IsSpacetimeGeodesic σ K →
    ∀ {T : ℝ},
      T ∈ K →
        T ∈ S.maxDom p v t₀ →
          σ T = S.maxGeo p v t₀ T →
            SingularityLab.Geometry.vel σ T = SingularityLab.Geometry.vel (S.maxGeo p v t₀) T →
              K ⊆ S.maxDom p v t₀ ∧ Set.EqOn σ (S.maxGeo p v t₀) K
```

#### `SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetricC2 E} {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × E × E → E × E},
  M.IsC1PhaseFlow t₀ ε V Φ → ∀ (t₁ : ℝ), M.IsC1PhaseFlow t₁ ε V fun p => Φ (p.1 + (t₀ - t₁), p.2)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t : ℝ},
      t ∈ I →
        ∀ {e : OpenPartialHomeomorph X E},
          e ∈ atlas E X →
            γ t ∈ e.source →
              SingularityLab.Geometry.vel γ t =
                (SingularityLab.Geometry.trD e (chartAt E (γ t)) (γ t)) (deriv (fun s => ↑e (γ s)) t)
```

#### `SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetricC2 E} {c : ℝ → E} {K : Set ℝ},
  M.IsGeodesic c K → ∀ {t : ℝ}, t ∈ K → HasDerivAt (fun τ => (c τ, deriv c τ)) (M.geodesicField (c t, deriv c t)) t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maxDom`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → ℝ → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (p : X) (v : E) (t₀ : ℝ),
  t₀ ∈ S.maxDom p v t₀ ∧
    S.maxGeo p v t₀ t₀ = p ∧
      SingularityLab.Geometry.vel (S.maxGeo p v t₀) t₀ = v ∧
        S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
          ∀ (γ' : ℝ → X) (J : Set ℝ),
            S.IsSpacetimeGeodesic γ' J →
              t₀ ∈ J →
                γ' t₀ = p →
                  SingularityLab.Geometry.vel γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ Set.EqOn γ' (S.maxGeo p v t₀) J
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → ℝ → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {P : Type u_3} {C : P → ℝ → X} {q : P} {t : ℝ} {I : Set ℝ},
  S.IsSpacetimeGeodesic (C q) I →
    t ∈ I →
      ∀ {e e' : OpenPartialHomeomorph X E},
        e ∈ atlas E X →
          e' ∈ atlas E X →
            C q t ∈ e.source →
              C q t ∈ e'.source →
                SingularityLab.Geometry.phaseRead e' C q t =
                  (↑(SingularityLab.Geometry.transition e e') (SingularityLab.Geometry.phaseRead e C q t).1,
                    (fderiv ℝ (↑(SingularityLab.Geometry.transition e e'))
                        (SingularityLab.Geometry.phaseRead e C q t).1)
                      (SingularityLab.Geometry.phaseRead e C q t).2)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ},
  S.IsSpacetimeGeodesic γ₁ I₁ →
    S.IsSpacetimeGeodesic γ₂ I₂ →
      ∀ {t : ℝ},
        t ∈ I₁ →
          t ∈ I₂ →
            Set.EqOn γ₁ γ₂ (I₁ ∩ I₂) →
              ∀ [inst_8 : (r : ℝ) → Decidable (r ∈ I₁)], S.IsSpacetimeGeodesic (I₁.piecewise γ₁ γ₂) (I₁ ∪ I₂)
```

### 模块 `SingularityLab.Geometry.C2CompactProp`（18 项）

#### `SingularityLab.Geometry.contDiffAt_comp_of_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type u_2}
  {G : Type u_3} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : NormedAddCommGroup G]
  [inst_6 : NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E} {y : F},
  ContDiffAt ℝ 1 g y → ContDiffAt ℝ 1 f x → f x = y → ContDiffAt ℝ 1 (g ∘ f) x
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ} (he₀ : e₀ ∈ atlas E X)
  {z₀ : E × E},
  z₀.1 ∈ e₀.target →
    ∃ ε V₀ Φ₀,
      (S.metric e₀ he₀).IsC1PhaseFlow t₀ ε V₀ Φ₀ ∧
        z₀ ∈ V₀ ∧
          ∀ z ∈ V₀,
            ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
              S.LocRep e₀ t₀ t z ∧ S.famC e₀ t₀ z t = SingularityLab.Geometry.phaseCurve e₀ Φ₀ z t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.domC`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → E × E → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ} (z : E × E),
  t₀ ∈ S.domC e₀ t₀ z ∧
    S.famC e₀ t₀ z t₀ = ↑e₀.symm z.1 ∧
      SingularityLab.Geometry.vel (S.famC e₀ t₀ z) t₀ =
          (SingularityLab.Geometry.trD e₀ (chartAt E (↑e₀.symm z.1)) (↑e₀.symm z.1)) z.2 ∧
        S.IsSpacetimeGeodesic (S.famC e₀ t₀ z) (S.domC e₀ t₀ z) ∧
          ∀ (γ' : ℝ → X) (J : Set ℝ),
            S.IsSpacetimeGeodesic γ' J →
              t₀ ∈ J →
                γ' t₀ = ↑e₀.symm z.1 →
                  SingularityLab.Geometry.vel γ' t₀ =
                      (SingularityLab.Geometry.trD e₀ (chartAt E (↑e₀.symm z.1)) (↑e₀.symm z.1)) z.2 →
                    J ⊆ S.domC e₀ t₀ z ∧ Set.EqOn γ' (S.famC e₀ t₀ z) J
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.of_flow`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ} {W : Set (E × E)} {Ψ : ℝ × E × E → E × E},
  (S.metric e he).IsC1PhaseFlow T' ε W Ψ →
    ∀ {U : Set (E × E)},
      IsOpen U →
        ∀ {w : E × E → E × E},
          ContDiffOn ℝ 1 w U →
            Set.MapsTo w U W →
              (∀ z ∈ U,
                  T' ∈ S.domC e₀ t₀ z ∧
                    S.famC e₀ t₀ z T' = ↑e.symm (w z).1 ∧
                      SingularityLab.Geometry.vel (S.famC e₀ t₀ z) T' =
                        (SingularityLab.Geometry.trD e (chartAt E (↑e.symm (w z).1)) (↑e.symm (w z).1)) (w z).2) →
                ∀ {t₁ : ℝ}, t₁ ∈ Set.Ioo (T' - ε) (T' + ε) → ∀ {z₁ : E × E}, z₁ ∈ U → S.LocRep e₀ t₀ t₁ z₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ → ContinuousAt (fun q => S.famC e₀ t₀ q.2 q.1) (t₁, z₁)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ →
    ∀ {e' : OpenPartialHomeomorph X E},
      e' ∈ atlas E X →
        S.famC e₀ t₀ z₁ t₁ ∈ e'.source →
          ContDiffAt ℝ 1 (fun z => SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t₁) z₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.famC`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → E × E → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ}
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T' ε : ℝ} {W : Set (E × E)} {Ψ : ℝ × E × E → E × E},
  (S.metric e he).IsC1PhaseFlow T' ε W Ψ →
    ∀ {U : Set (E × E)} {w : E × E → E × E},
      Set.MapsTo w U W →
        (∀ z ∈ U,
            T' ∈ S.domC e₀ t₀ z ∧
              S.famC e₀ t₀ z T' = ↑e.symm (w z).1 ∧
                SingularityLab.Geometry.vel (S.famC e₀ t₀ z) T' =
                  (SingularityLab.Geometry.trD e (chartAt E (↑e.symm (w z).1)) (↑e.symm (w z).1)) (w z).2) →
          ∀ z ∈ U,
            Set.Ioo (T' - ε) (T' + ε) ⊆ S.domC e₀ t₀ z ∧
              Set.EqOn (S.famC e₀ t₀ z) (SingularityLab.Geometry.phaseCurve e Ψ (w z)) (Set.Ioo (T' - ε) (T' + ε))
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.eventually`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ → ∀ᶠ (p : ℝ × E × E) in nhds (t₁, z₁), S.LocRep e₀ t₀ p.1 p.2
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep`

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
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → ℝ → E × E → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.box`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ → ∃ a b U, t₁ ∈ Set.Ioo a b ∧ IsOpen U ∧ z₁ ∈ U ∧ ∀ t ∈ Set.Ioo a b, ∀ z ∈ U, S.LocRep e₀ t₀ t z
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ T' : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ T' z₁ →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {T ε : ℝ} {W : Set (E × E)} {Φ : ℝ × E × E → E × E},
      (S.metric e he).IsC1PhaseFlow T ε W Φ →
        T ∈ Set.Ioo (T' - ε) (T' + ε) →
          S.famC e₀ t₀ z₁ T' ∈ e.source →
            SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) z₁ T' ∈ W → S.LocRep e₀ t₀ T z₁
```

#### `SingularityLab.Geometry.phaseRead_congr_nhds`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {P : Type u_3} {P' : Type u_4} {C : P → ℝ → X}
  {C' : P' → ℝ → X} {q : P} {q' : P'} {t : ℝ} (e' : OpenPartialHomeomorph X E),
  C q =ᶠ[nhds t] C' q' → SingularityLab.Geometry.phaseRead e' C q t = SingularityLab.Geometry.phaseRead e' C' q' t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ →
    ∀ {e' : OpenPartialHomeomorph X E},
      e' ∈ atlas E X →
        S.famC e₀ t₀ z₁ t₁ ∈ e'.source →
          ContDiffAt ℝ 1 (fun q => SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) q.2 q.1) (t₁, z₁)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt_slice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ → ContinuousAt (fun z => S.famC e₀ t₀ z t₁) z₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.mem_dom`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ → t₁ ∈ S.domC e₀ t₀ z₁
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ : ℝ},
  e₀ ∈ atlas E X →
    ∀ {γ : ℝ → X} {I : Set ℝ},
      S.IsSpacetimeGeodesic γ I →
        t₀ ∈ I →
          γ t₀ ∈ e₀.source →
            (I ⊆ S.domC e₀ t₀ (↑e₀ (γ t₀), deriv (fun t => ↑e₀ (γ t)) t₀) ∧
                Set.EqOn γ (S.famC e₀ t₀ (↑e₀ (γ t₀), deriv (fun t => ↑e₀ (γ t)) t₀)) I) ∧
              ∀ T ∈ I, S.LocRep e₀ t₀ T (↑e₀ (γ t₀), deriv (fun t => ↑e₀ (γ t)) t₀)
```

### 模块 `SingularityLab.Geometry.C2CompactFamily`（4 项）

#### `SingularityLab.Geometry.LorentzMetricC2.phaseDom.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetricC2 E), M.phaseDom = M.U ×ˢ Set.univ
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_phaseCurve`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₁ ε : ℝ}
  {W : Set (E × E)} {Φ : ℝ × E × E → E × E},
  (S.metric e he).IsC1PhaseFlow t₁ ε W Φ →
    ∀ {z : E × E},
      z ∈ W →
        ∀ {t : ℝ},
          t ∈ Set.Ioo (t₁ - ε) (t₁ + ε) →
            SingularityLab.Geometry.phaseRead e (SingularityLab.Geometry.phaseCurve e Φ) z t = Φ (t, z)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {a b t₀ : ℝ},
  S.IsSpacetimeGeodesic γ I →
    a ≤ b →
      Set.Icc a b ⊆ I →
        t₀ ∈ Set.Icc a b →
          ∃ L R V,
            Set.Icc L R ⊆ I ∧
              (∀ t ∈ Set.Ioo L R, ∀ z ∈ V, S.LocRep (chartAt E (γ t₀)) t₀ t z) ∧
                Set.EqOn γ (S.famC (chartAt E (γ t₀)) t₀ (SingularityLab.Geometry.SG22Spec.z0 γ t₀)) I ∧
                  SingularityLab.Geometry.SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ →
    ∀ {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X),
      S.famC e₀ t₀ z₁ t₁ ∈ e'.source →
        ∃ ε' W' Φ' κ U',
          (S.metric e' he').IsC1PhaseFlow t₁ ε' W' Φ' ∧
            (∀ z ∈ W',
                ∀ t ∈ Set.Ioo (t₁ - ε') (t₁ + ε'),
                  HasFDerivAt (fun q => Φ' (t, q)) (SingularityLab.Geometry.initDeriv Φ' t z) z) ∧
              (∀ z ∈ W', SingularityLab.Geometry.initDeriv Φ' t₁ z = ContinuousLinearMap.id ℝ (E × E)) ∧
                (∀ z ∈ W',
                    ∀ t ∈ Set.Ioo (t₁ - ε') (t₁ + ε'),
                      ∀ (h : E × E),
                        HasDerivAt (fun τ => (SingularityLab.Geometry.initDeriv Φ' τ z) h)
                          ((fderiv ℝ (S.metric e' he').geodesicField (Φ' (t, z)))
                            ((SingularityLab.Geometry.initDeriv Φ' t z) h))
                          t) ∧
                  0 < κ ∧
                    κ ≤ ε' ∧
                      IsOpen U' ∧
                        z₁ ∈ U' ∧
                          ContDiffOn ℝ 1 (fun z => SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t₁) U' ∧
                            ∀ z ∈ U',
                              SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t₁ ∈ W' ∧
                                ∀ t ∈ Set.Ioo (t₁ - κ) (t₁ + κ),
                                  S.LocRep e₀ t₀ t z ∧
                                    S.famC e₀ t₀ z t ∈ e'.source ∧
                                      SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t =
                                          Φ' (t, SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t₁) ∧
                                        S.famC e₀ t₀ z t =
                                          SingularityLab.Geometry.phaseCurve e' Φ'
                                            (SingularityLab.Geometry.phaseRead e' (S.famC e₀ t₀) z t₁) t
```

### 模块 `SingularityLab.Geometry.C2CompactJacobi`（8 项）

#### `SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X), SingularityLab.Geometry.SG22Spec.CompactSegment S
```

#### `SingularityLab.Geometry.SG22Spec.jacPath.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X) (γ : ℝ → X) (t₀ : ℝ) (J₀ : ℝ → E) (s : ℝ),
  SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s =
    ((SingularityLab.Geometry.SG22Spec.z0 γ t₀).1 + s • J₀ t₀,
      (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2 +
        s •
          (S.covDA γ J₀ t₀ -
            (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
              (J₀ t₀)))
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)},
  S.IsSpacetimeGeodesic γ I →
    t₀ ∈ I →
      a ≤ b →
        SingularityLab.Geometry.SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) →
          SingularityLab.Geometry.SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) →
            SingularityLab.Geometry.SG22Spec.EndpointProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {e₀ : OpenPartialHomeomorph X E} {t₀ t₁ : ℝ} {z₁ : E × E},
  S.LocRep e₀ t₀ t₁ z₁ →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
      S.famC e₀ t₀ z₁ t₁ ∈ e.source →
        ∀ {zc : ℝ → E × E} {δ : ℝ},
          0 < δ →
            ContDiffOn ℝ 1 zc (Set.Ioo (-δ) δ) →
              zc 0 = z₁ →
                S.JacobiAt (S.famC e₀ t₀ z₁) (SingularityLab.Geometry.varField fun s => S.famC e₀ t₀ (zc s)) t₁ ∧
                  HasDerivAt (fun s => SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) (zc s) t₁)
                      ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) q t₁) z₁) (deriv zc 0))
                      0 ∧
                    SingularityLab.Geometry.rep e (S.famC e₀ t₀ z₁)
                          (SingularityLab.Geometry.varField fun s => S.famC e₀ t₀ (zc s)) t₁ =
                        ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) q t₁) z₁)
                            (deriv zc 0)).1 ∧
                      SingularityLab.Geometry.rep e (S.famC e₀ t₀ z₁)
                          (S.covDA (S.famC e₀ t₀ z₁) (SingularityLab.Geometry.varField fun s => S.famC e₀ t₀ (zc s)))
                          t₁ =
                        ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) q t₁) z₁)
                              (deriv zc 0)).2 +
                          (((S.metric e he).Γ (SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) z₁ t₁).1)
                              (SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) z₁ t₁).2)
                            ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e (S.famC e₀ t₀) q t₁) z₁)
                                (deriv zc 0)).1
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)},
  S.IsSpacetimeGeodesic γ I →
    SingularityLab.Geometry.SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) →
      SingularityLab.Geometry.SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) →
        SingularityLab.Geometry.SG22Spec.RealizationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.rep_congr_point`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [inst_6 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e : OpenPartialHomeomorph X E} {γ γ' : ℝ → X}
  {V : ℝ → E} {t : ℝ}, γ t = γ' t → SingularityLab.Geometry.rep e γ V t = SingularityLab.Geometry.rep e γ' V t
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_eq_id_of_eqOn`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Set (E × E)},
  IsOpen V →
    ∀ {f : E × E → E × E},
      (∀ z ∈ V, f z = z) → ∀ {z₀ : E × E}, z₀ ∈ V → fderiv ℝ f z₀ = ContinuousLinearMap.id ℝ (E × E)
```

#### `SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  {S : SingularityLab.Geometry.LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {a b t₀ L R : ℝ} {V : Set (E × E)},
  (∀ t ∈ Set.Ioo L R, ∀ z ∈ V, S.LocRep (chartAt E (γ t₀)) t₀ t z) →
    SingularityLab.Geometry.SG22Spec.FamilyProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀) →
      SingularityLab.Geometry.SG22Spec.VariationProps S γ I a b t₀ L R V (S.famC (chartAt E (γ t₀)) t₀)
```

### 模块 `SingularityLab.Geometry.C2CompactCtl`（29 项）

#### `SingularityLab.Geometry.TwoChart.control_compactT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.ControlCompactT
```

#### `SingularityLab.Geometry.TwoChart.control_compactN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.ControlCompactN
```

#### `SingularityLab.Geometry.TwoChart.contDiff_zV`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ 1 SingularityLab.Geometry.TwoChart.zV
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  -1 < t →
    HasDerivAt
      (fun s =>
        SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.ePlus SingularityLab.Geometry.TwoChart.famN s
          t)
      (SingularityLab.Geometry.StrictC2.ev 1, 0) 0
```

#### `SingularityLab.Geometry.TwoChart.negative_chartBoundary`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.NegativeChartBoundary
```

#### `SingularityLab.Geometry.TwoChart.a_neg_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.StrictC2.a (-2) = 9
```

#### `SingularityLab.Geometry.TwoChart.family_ident`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {γ : ℝ → SingularityLab.Geometry.TwoChart.Carrier} {L R : ℝ}
  {V : Set (SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4)}
  {C :
    SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4 →
      ℝ → SingularityLab.Geometry.TwoChart.Carrier},
  SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.TwoChart.S γ Set.univ (-2) 2 0 L R V C →
    ∀ {fam : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier},
      (∀ (s : ℝ), SingularityLab.Geometry.TwoChart.S.IsSpacetimeGeodesic (fam s) Set.univ) →
        ∀ {zf : ℝ → SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4},
          Continuous zf →
            zf 0 = SingularityLab.Geometry.SG22Spec.z0 γ 0 →
              (∀ (s : ℝ), fam s 0 ∈ (chartAt SingularityLab.Geometry.TwoChart.E4 (γ 0)).source) →
                (∀ (s : ℝ),
                    SingularityLab.Geometry.phaseRead (chartAt SingularityLab.Geometry.TwoChart.E4 (γ 0)) fam s 0 =
                      zf s) →
                  ∃ δ > 0, ∀ s ∈ Set.Ioo (-δ) δ, zf s ∈ V ∧ ∀ t ∈ Set.Ioo L R, C (zf s) t = fam s t
```

#### `SingularityLab.Geometry.SG22Spec.z0.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (γ : ℝ → X) (t₀ : ℝ),
  SingularityLab.Geometry.SG22Spec.z0 γ t₀ = (↑(chartAt E (γ t₀)) (γ t₀), deriv (fun t => ↑(chartAt E (γ t₀)) (γ t)) t₀)
```

#### `SingularityLab.Geometry.TwoChart.rep_physField_e1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {γ : ℝ → SingularityLab.Geometry.TwoChart.Carrier} {c : ℝ → ℝ}
  {e : OpenPartialHomeomorph SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4},
  e = SingularityLab.Geometry.TwoChart.eMinus ∨ e = SingularityLab.Geometry.TwoChart.ePlus →
    ∀ {t : ℝ},
      γ t ∈ e.source →
        SingularityLab.Geometry.rep e γ
            (SingularityLab.Geometry.TwoChart.physField γ fun r => c r • SingularityLab.Geometry.StrictC2.ev 1) t =
          c t • SingularityLab.Geometry.StrictC2.ev 1
```

#### `SingularityLab.Geometry.TwoChart.a_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.StrictC2.a 2 = 9
```

#### `SingularityLab.Geometry.TwoChart.contDiff_zT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ 1 SingularityLab.Geometry.TwoChart.zT
```

#### `SingularityLab.Geometry.TwoChart.fderiv_endPhase`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {γ : ℝ → SingularityLab.Geometry.TwoChart.Carrier} {L R : ℝ}
  {V : Set (SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4)}
  {C :
    SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4 →
      ℝ → SingularityLab.Geometry.TwoChart.Carrier},
  SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.TwoChart.S γ Set.univ (-2) 2 0 L R V C →
    ∀ {ea eb : OpenPartialHomeomorph SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4},
      ea ∈ atlas SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.Carrier →
        eb ∈ atlas SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.Carrier →
          ∀ {a' b' : ℝ},
            a' ∈ Set.Ioo L R →
              b' ∈ Set.Ioo L R →
                γ a' ∈ ea.source →
                  γ b' ∈ eb.source →
                    ∀ (h : SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4),
                      (fderiv ℝ
                            (fun z =>
                              (SingularityLab.Geometry.phaseRead ea C z a',
                                SingularityLab.Geometry.phaseRead eb C z b'))
                            (SingularityLab.Geometry.SG22Spec.z0 γ 0))
                          h =
                        ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead ea C q a')
                              (SingularityLab.Geometry.SG22Spec.z0 γ 0))
                            h,
                          (fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead eb C q b')
                              (SingularityLab.Geometry.SG22Spec.z0 γ 0))
                            h)
```

#### `SingularityLab.Geometry.TwoChart.famT_mem_ePlus`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ), SingularityLab.Geometry.TwoChart.famT s 0 ∈ SingularityLab.Geometry.TwoChart.ePlus.source
```

#### `SingularityLab.Geometry.TwoChart.z0_gamma`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.z0 SingularityLab.Geometry.TwoChart.gamma 0 =
  (0, SingularityLab.Geometry.StrictC2.ev 0)
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_zV`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ), HasDerivAt SingularityLab.Geometry.TwoChart.zV (0, SingularityLab.Geometry.StrictC2.ev 1) s
```

#### `SingularityLab.Geometry.TwoChart.read_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {γ : ℝ → SingularityLab.Geometry.TwoChart.Carrier} {L R : ℝ}
  {V : Set (SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4)}
  {C :
    SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4 →
      ℝ → SingularityLab.Geometry.TwoChart.Carrier},
  SingularityLab.Geometry.SG22Spec.VariationProps SingularityLab.Geometry.TwoChart.S γ Set.univ (-2) 2 0 L R V C →
    ∀ {fam : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier}
      {zf : ℝ → SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4},
      ContDiff ℝ 1 zf →
        zf 0 = SingularityLab.Geometry.SG22Spec.z0 γ 0 →
          ∀ {δ : ℝ},
            0 < δ →
              (∀ s ∈ Set.Ioo (-δ) δ, zf s ∈ V ∧ ∀ t ∈ Set.Ioo L R, C (zf s) t = fam s t) →
                ∀
                  {e :
                    OpenPartialHomeomorph SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4},
                  e ∈ atlas SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.Carrier →
                    ∀ {t : ℝ},
                      t ∈ Set.Ioo L R →
                        γ t ∈ e.source →
                          ∀ {D : SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4},
                            HasDerivAt (fun s => SingularityLab.Geometry.phaseRead e fam s t) D 0 →
                              (fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q t)
                                    (SingularityLab.Geometry.SG22Spec.z0 γ 0))
                                  (deriv zf 0) =
                                D
```

#### `SingularityLab.Geometry.TwoChart.chartAt_gammaN_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.TwoChart.gammaN 0) =
  SingularityLab.Geometry.TwoChart.ePlus
```

#### `SingularityLab.Geometry.TwoChart.chartAt_gamma_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.TwoChart.gamma 0) =
  SingularityLab.Geometry.TwoChart.ePlus
```

#### `SingularityLab.Geometry.TwoChart.famN_mem_ePlus`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ), SingularityLab.Geometry.TwoChart.famN s 0 ∈ SingularityLab.Geometry.TwoChart.ePlus.source
```

#### `SingularityLab.Geometry.TwoChart.contDiff_zN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ 1 SingularityLab.Geometry.TwoChart.zN
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  t < 1 →
    HasDerivAt
      (fun s =>
        SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.eMinus SingularityLab.Geometry.TwoChart.famT
          s t)
      (SingularityLab.Geometry.StrictC2.ev 1, 0) 0
```

#### `SingularityLab.Geometry.TwoChart.varField_congr_family`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀
  {C :
    SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4 →
      ℝ → SingularityLab.Geometry.TwoChart.Carrier}
  {zf : ℝ → SingularityLab.Geometry.TwoChart.E4 × SingularityLab.Geometry.TwoChart.E4}
  {fam : ℝ → ℝ → SingularityLab.Geometry.TwoChart.Carrier} {L R δ : ℝ},
  0 < δ →
    (∀ s ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Ioo L R, C (zf s) t = fam s t) →
      ∀ {t : ℝ},
        t ∈ Set.Ioo L R →
          SingularityLab.Geometry.varField (fun s => C (zf s)) t = SingularityLab.Geometry.varField fam t
```

#### `SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {σ₁ σ₂ : ℝ → SingularityLab.Geometry.TwoChart.Carrier} {K₁ K₂ : Set ℝ},
  SingularityLab.Geometry.TwoChart.S.IsSpacetimeGeodesic σ₁ K₁ →
    SingularityLab.Geometry.TwoChart.S.IsSpacetimeGeodesic σ₂ K₂ →
      ∀ {t : ℝ},
        t ∈ K₁ →
          t ∈ K₂ →
            ∀ {e : OpenPartialHomeomorph SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4},
              e ∈ atlas SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.Carrier →
                σ₁ t ∈ e.source →
                  σ₂ t ∈ e.source →
                    (↑e (σ₁ t), deriv (fun τ => ↑e (σ₁ τ)) t) = (↑e (σ₂ t), deriv (fun τ => ↑e (σ₂ τ)) t) →
                      Set.EqOn σ₁ σ₂ (K₁ ∩ K₂)
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  t < 1 →
    HasDerivAt
      (fun s =>
        SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.eMinus SingularityLab.Geometry.TwoChart.famN
          s t)
      (SingularityLab.Geometry.StrictC2.ev 1, 0) 0
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_zT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ), HasDerivAt SingularityLab.Geometry.TwoChart.zT (SingularityLab.Geometry.StrictC2.ev 1, 0) s
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_zN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (s : ℝ), HasDerivAt SingularityLab.Geometry.TwoChart.zN (SingularityLab.Geometry.StrictC2.ev 1, 0) s
```

#### `SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  -1 < t →
    HasDerivAt
      (fun s =>
        SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.ePlus SingularityLab.Geometry.TwoChart.famT s
          t)
      (SingularityLab.Geometry.StrictC2.ev 1, 0) 0
```

#### `SingularityLab.Geometry.TwoChart.Bint_neg_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.TwoChart.Bint (-2) < 0
```

#### `SingularityLab.Geometry.TwoChart.z0_gammaN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.z0 SingularityLab.Geometry.TwoChart.gammaN 0 =
  (0, SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2)
```

### 模块 `SingularityLab.Geometry.C2HalfNeg`（9 项）

#### `SingularityLab.Geometry.HalfSpace.met_g`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX) (y : SingularityLab.Geometry.HalfSpace.E4),
  (SingularityLab.Geometry.HalfSpace.SH.met x).g y = SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.HalfSpace.gammaH_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.HalfSpace.gammaH t) =
    t • SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.HalfSpace.negative_halfspace`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.SG22Spec.NegativeHalfspace
```

#### `SingularityLab.Geometry.HalfSpace.chart_of_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {s : ℝ} {σ : ℝ → SingularityLab.Geometry.HalfSpace.HX} {K : Set ℝ},
  SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic σ K →
    0 ∈ K →
      σ 0 = SingularityLab.Geometry.HalfSpace.gammaH 0 →
        SingularityLab.Geometry.vel σ 0 =
            SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1 →
          ∀ t ∈ K,
            ↑SingularityLab.Geometry.HalfSpace.chart (σ t) =
                t • (SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1) ∧
              s * t < 1
```

#### `SingularityLab.Geometry.HalfSpace.vel_gammaH`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.vel SingularityLab.Geometry.HalfSpace.gammaH t = SingularityLab.Geometry.StrictC2.ev 0
```

#### `SingularityLab.Geometry.HalfSpace.flat_Γ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4),
  (SingularityLab.Geometry.HalfSpace.flat e).Γ = fun x => 0
```

#### `SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic SingularityLab.Geometry.HalfSpace.gammaH Set.univ
```

#### `SingularityLab.Geometry.HalfSpace.gammaH_isGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.HalfSpace.SH.metric SingularityLab.Geometry.HalfSpace.chart
      SingularityLab.Geometry.HalfSpace.chart_mem).IsGeodesic
  (fun t => ↑SingularityLab.Geometry.HalfSpace.chart (SingularityLab.Geometry.HalfSpace.gammaH t)) Set.univ
```

#### `SingularityLab.Geometry.HalfSpace.met_Γ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.HalfSpace.HX), (SingularityLab.Geometry.HalfSpace.SH.met x).Γ = fun x => 0
```

## 2. 全库默认打印中的 `⋯` 逐项分类（182 个公开常量）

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

## 3. 审计日志尾段原文（`[dep-mod]`/`[dep-reuse]`/`SG-DEP`/`SG-DEP-PRIVATE`/`SG-REG-INPUT`；SG-22 名称不含撇号的全部 112 个声明的 `#print axioms`（名称含撇号的 0 个声明不发请求，其公理见各自 `#sg_audit` 条目）；SG-22 内部构造（`maxGeo`、`maxDom`、`famC`、`domC`、`LocRep`）、半空间输入构造（`U`、`HX`、`coord`、`mk`、`chart`、`flat`、`SH`、`gammaH`）与 C1 目标/性质块（`z0`、`jacPath`、`FamilyProps`、`VariationProps`、`RealizationProps`、`EndpointProps`、`CompactSegment`、`ControlCompactT`、`ControlCompactN`、`NegativeChartBoundary`、`NegativeHalfspace`）的完整 `#print`；一般紧段共同族主定理、传播/局部表示/输出图流/变分各关键引理、两图紧段控制与两条负控制的 `pp.all` 类型）

该段共 64 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.C2CompactBase declares 10 constants
[dep-mod] SingularityLab.Geometry.C2CompactProp declares 18 constants
[dep-mod] SingularityLab.Geometry.C2CompactFamily declares 5 constants
[dep-mod] SingularityLab.Geometry.C2CompactJacobi declares 8 constants
[dep-mod] SingularityLab.Geometry.C2HalfDefs declares 62 constants
[dep-mod] SingularityLab.Geometry.C2CompactCtl declares 42 constants
[dep-mod] SingularityLab.Geometry.C2HalfNeg declares 13 constants
[dep-mod] SingularityLab.Geometry.SG22Spec declares 29 constants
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
 SingularityLab.Geometry.transition_isInvertible,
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
 SingularityLab.Geometry.rot3L._proof_33,
 SingularityLab.Geometry.rot3L._proof_9,
 SingularityLab.Geometry.IsSymmForm._proof_3,
 SingularityLab.Geometry.rot3L._proof_38,
 SingularityLab.Geometry.IsLorentzian,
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
SG-DEP PASS: SG-22 modules 187 constants across 8 modules; 37 core constants reach no smooth LorentzMetric / LorentzSpacetime / smooth flow / Nemytskii / old smooth or C³ Jacobi / exp / control / bridge / HP constant (frozen metric-independent tools reached: 41, all on the reuse list; Lorentz/LeviCivita algebra constants: 67); 64 control constants stay inside core + SG-17 … SG-21 layers + their targets + Minkowski pointwise form + reuse list (no bridge, no old smooth Jacobi/AlongFrame, no smooth flow/Nemytskii/exp/HP); 13 constructions and 11 C1 targets/blocks store no SG-22 post-C1 production theorem; LorentzSpacetimeC2 fields exactly the seven SG-19 fields; 33 positive calls
[reg-input] core SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment
  (E : Type u_1)  [type]
  (inst✝⁷ : NormedAddCommGroup E)  [instance]
  (inst✝⁶ : NormedSpace ℝ E)  [instance]
  (inst✝⁵ : FiniteDimensional ℝ E)  [instance]
  (X : Type u_2)  [type]
  (inst✝⁴ : TopologicalSpace X)  [instance]
  (inst✝³ : T2Space X)  [instance]
  (inst✝² : SecondCountableTopology X)  [instance]
  (inst✝¹ : ChartedSpace E X)  [instance]
  (inst✝ : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E)))  [instance]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
[reg-input] core SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact
  (E : Type u_1)  [type]
  (inst✝⁷ : NormedAddCommGroup E)  [instance]
  (inst✝⁶ : NormedSpace ℝ E)  [instance]
  (inst✝⁵ : FiniteDimensional ℝ E)  [instance]
  (X : Type u_2)  [type]
  (inst✝⁴ : TopologicalSpace X)  [instance]
  (inst✝³ : T2Space X)  [instance]
  (inst✝² : SecondCountableTopology X)  [instance]
  (inst✝¹ : ChartedSpace E X)  [instance]
  (inst✝ : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E)))  [instance]
  (S : SingularityLab.Geometry.LorentzSpacetimeC2 E X)  [actual C² space-time input]
  (γ : ℝ → X)  [data]
  (I : Set ℝ)  [data]
  (a : ℝ)  [data]
  (b : ℝ)  [data]
  (t₀ : ℝ)  [data]
  (hγ : S.IsSpacetimeGeodesic γ I)  [given space-time geodesic (data, not existence)]
  (hab : a ≤ b)  [data]
  (habI : Set.Icc a b ⊆ I)  [data]
  (ht₀ : t₀ ∈ Set.Icc a b)  [membership]
[reg-input] control SingularityLab.Geometry.TwoChart.control_compactT :
  SingularityLab.Geometry.SG22Spec.ControlCompactT
[reg-input] control SingularityLab.Geometry.TwoChart.control_compactN :
  SingularityLab.Geometry.SG22Spec.ControlCompactN
[reg-input] control SingularityLab.Geometry.TwoChart.negative_chartBoundary :
  SingularityLab.Geometry.SG22Spec.NegativeChartBoundary
[reg-input] control SingularityLab.Geometry.HalfSpace.negative_halfspace :
  SingularityLab.Geometry.SG22Spec.NegativeHalfspace
SG-REG-INPUT PASS: 2 core theorems over an arbitrary model space, an arbitrary charted X and an arbitrary LorentzSpacetimeC2 with 31 binders: no binder mentions the smooth layer, ChartChange, Minkowski, StrictC2, TwoChart, HalfSpace, smooth flow/Nemytskii/exp or Fact; no binder is an IsC1PhaseFlow / initDeriv / variation / SG-22 property-block / LocRep / famC premise, an existence/uniqueness/EqOn/germ/maximality/Lipschitz premise or a regularity premise on a constructed object; 0 CurveDiffAt/AlongDiffAt binders; 0 explicit dimension equations; no bridge theorem
'SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maxDom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.contDiffAt_comp_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.phaseRead_congr_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.famC' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.domC' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.box' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.mem_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.of_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_phaseCurve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.rep_congr_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_eq_id_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.E4' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.U' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.isOpen_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.mem_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.HX' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.coord_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.coord_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.mk_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.coord_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.atlas_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chartAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.mem_atlas_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.transition_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.fderiv_transition_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.eta_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.SH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.gammaH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.chartAt_gamma_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.chartAt_gammaN_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.famT_mem_ePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.famN_mem_ePlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.a_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.a_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.Bint_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.z0_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.z0_gammaN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_zT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_zN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_zV' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.contDiff_zT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.contDiff_zN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.contDiff_zV' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.family_ident' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.read_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_eMinus_famN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.hasDerivAt_ePlus_famN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.rep_physField_e1' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.varField_congr_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.control_compactT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.fderiv_endPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.control_compactN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.TwoChart.negative_chartBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.flat_Γ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.met_g' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.met_Γ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.gammaH_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.gammaH_isGeodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.HalfSpace.vel_gammaH' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.chart_of_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.HalfSpace.negative_halfspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.z0' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.jacPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.FamilyProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.VariationProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.RealizationProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.EndpointProps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.CompactSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.ControlCompactT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.ControlCompactN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.NegativeChartBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.SG22Spec.NegativeHalfspace' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → ℝ → ℝ → X :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    p v t₀ =>
  Classical.choose ⋯
def SingularityLab.Geometry.LorentzSpacetimeC2.maxDom.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → X → E → ℝ → Set ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    p v t₀ =>
  Classical.choose ⋯
def SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → E × E → ℝ → X :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e₀ t₀ z =>
  S.maxGeo (↑e₀.symm z.1) ((SingularityLab.Geometry.trD e₀ (chartAt E (↑e₀.symm z.1)) (↑e₀.symm z.1)) z.2) t₀
def SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → E × E → Set ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e₀ t₀ z =>
  S.maxDom (↑e₀.symm z.1) ((SingularityLab.Geometry.trD e₀ (chartAt E (↑e₀.symm z.1)) (↑e₀.symm z.1)) z.2) t₀
def SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → OpenPartialHomeomorph X E → ℝ → ℝ → E × E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    e₀ t₀ t₁ z₁ =>
  ∃ e,
    ∃ (he : e ∈ atlas E X),
      ∃ t₂ ε W Ψ U w,
        (S.metric e he).IsC1PhaseFlow t₂ ε W Ψ ∧
          t₁ ∈ Set.Ioo (t₂ - ε) (t₂ + ε) ∧
            IsOpen U ∧
              z₁ ∈ U ∧
                ContDiffOn ℝ 1 w U ∧
                  Set.MapsTo w U W ∧
                    ∀ z ∈ U,
                      Set.Ioo (t₂ - ε) (t₂ + ε) ⊆ S.domC e₀ t₀ z ∧
                        Set.EqOn (S.famC e₀ t₀ z) (SingularityLab.Geometry.phaseCurve e Ψ (w z))
                          (Set.Ioo (t₂ - ε) (t₂ + ε))
def SingularityLab.Geometry.HalfSpace.U : Set SingularityLab.Geometry.HalfSpace.E4 :=
{y | y 1 < 1}
def SingularityLab.Geometry.HalfSpace.HX : Type :=
↑SingularityLab.Geometry.HalfSpace.U
def SingularityLab.Geometry.HalfSpace.coord : SingularityLab.Geometry.HalfSpace.HX →
  SingularityLab.Geometry.HalfSpace.E4 :=
fun x => ↑x
def SingularityLab.Geometry.HalfSpace.mk : (y : SingularityLab.Geometry.HalfSpace.E4) →
  y ∈ SingularityLab.Geometry.HalfSpace.U → SingularityLab.Geometry.HalfSpace.HX :=
fun y hy => ⟨y, hy⟩
def SingularityLab.Geometry.HalfSpace.chart : OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX
  SingularityLab.Geometry.HalfSpace.E4 :=
Topology.IsOpenEmbedding.toOpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.coord
  SingularityLab.Geometry.HalfSpace.isOpenEmbedding_coord
def SingularityLab.Geometry.HalfSpace.flat : OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX
    SingularityLab.Geometry.HalfSpace.E4 →
  SingularityLab.Geometry.LorentzMetricC2 SingularityLab.Geometry.HalfSpace.E4 :=
fun e => { U := e.target, isOpen_U := ⋯, g := fun x => SingularityLab.Geometry.Minkowski.eta, c2 := ⋯, lorentz := ⋯ }
def SingularityLab.Geometry.HalfSpace.SH : SingularityLab.Geometry.LorentzSpacetimeC2
  SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX :=
{ metric := fun e x => SingularityLab.Geometry.HalfSpace.flat e,
  domain := SingularityLab.Geometry.HalfSpace.SH._proof_2, compat := SingularityLab.Geometry.HalfSpace.SH._proof_3,
  timeField := fun x x_1 x_2 => SingularityLab.Geometry.StrictC2.ev 0,
  timeField_timelike := SingularityLab.Geometry.HalfSpace.SH._proof_4,
  timeField_cont := SingularityLab.Geometry.HalfSpace.SH._proof_5,
  timeField_compat := SingularityLab.Geometry.HalfSpace.SH._proof_6 }
def SingularityLab.Geometry.HalfSpace.gammaH : ℝ → SingularityLab.Geometry.HalfSpace.HX :=
fun t => SingularityLab.Geometry.HalfSpace.mk (t • SingularityLab.Geometry.StrictC2.ev 0) ⋯
def SingularityLab.Geometry.SG22Spec.z0.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → E × E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X] γ t₀ =>
  (↑(chartAt E (γ t₀)) (γ t₀), deriv (fun t => ↑(chartAt E (γ t₀)) (γ t)) t₀)
def SingularityLab.Geometry.SG22Spec.jacPath.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    SingularityLab.Geometry.LorentzSpacetimeC2 E X → (ℝ → X) → ℝ → (ℝ → E) → ℝ → E × E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ t₀ J₀ s =>
  ((SingularityLab.Geometry.SG22Spec.z0 γ t₀).1 + s • J₀ t₀,
    (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2 +
      s •
        (S.covDA γ J₀ t₀ -
          (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1) (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
            (J₀ t₀)))
def SingularityLab.Geometry.SG22Spec.FamilyProps.{u_1, u_2} : {E : Type u_1} →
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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ I a b t₀ L R V C =>
  L < a ∧
    b < R ∧
      Set.Ioo L R ⊆ I ∧
        IsOpen V ∧
          V ⊆ (chartAt E (γ t₀)).target ×ˢ Set.univ ∧
            SingularityLab.Geometry.SG22Spec.z0 γ t₀ ∈ V ∧
              (∀ z ∈ V,
                  S.IsSpacetimeGeodesic (C z) (Set.Ioo L R) ∧
                    C z t₀ = ↑(chartAt E (γ t₀)).symm z.1 ∧
                      SingularityLab.Geometry.phaseRead (chartAt E (γ t₀)) C z t₀ = z ∧
                        SingularityLab.Geometry.vel (C z) t₀ =
                          (SingularityLab.Geometry.trD (chartAt E (γ t₀)) (chartAt E (C z t₀)) (C z t₀)) z.2) ∧
                (∃ η > 0,
                    Set.Ioo (t₀ - η) (t₀ + η) ⊆ Set.Ioo L R ∧
                      ∀ z ∈ V, ∀ t ∈ Set.Ioo (t₀ - η) (t₀ + η), C z t ∈ (chartAt E (γ t₀)).source) ∧
                  (∀ t ∈ Set.Ioo L R,
                      C (SingularityLab.Geometry.SG22Spec.z0 γ t₀) t = γ t ∧
                        SingularityLab.Geometry.vel (C (SingularityLab.Geometry.SG22Spec.z0 γ t₀)) t =
                          SingularityLab.Geometry.vel γ t) ∧
                    ContinuousOn (fun p => C p.2 p.1) (Set.Ioo L R ×ˢ V) ∧
                      (∀ e ∈ atlas E X,
                          ∀ p ∈ Set.Ioo L R ×ˢ V,
                            C p.2 p.1 ∈ e.source →
                              ContDiffAt ℝ 1 (fun q => SingularityLab.Geometry.phaseRead e C q.2 q.1) p) ∧
                        (∀ (e e' : OpenPartialHomeomorph X E),
                            e ∈ atlas E X →
                              e' ∈ atlas E X →
                                ∀ p ∈ Set.Ioo L R ×ˢ V,
                                  C p.2 p.1 ∈ e.source →
                                    C p.2 p.1 ∈ e'.source →
                                      SingularityLab.Geometry.phaseRead e' C p.2 p.1 =
                                        (↑(SingularityLab.Geometry.transition e e')
                                            (SingularityLab.Geometry.phaseRead e C p.2 p.1).1,
                                          (fderiv ℝ (↑(SingularityLab.Geometry.transition e e'))
                                              (SingularityLab.Geometry.phaseRead e C p.2 p.1).1)
                                            (SingularityLab.Geometry.phaseRead e C p.2 p.1).2)) ∧
                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                            ∀ p ∈ Set.Ioo L R ×ˢ V,
                              C p.2 p.1 ∈ e.source →
                                HasDerivAt (fun τ => SingularityLab.Geometry.phaseRead e C p.2 τ)
                                    ((S.metric e he).geodesicField (SingularityLab.Geometry.phaseRead e C p.2 p.1))
                                    p.1 ∧
                                  HasFDerivAt (fun q => SingularityLab.Geometry.phaseRead e C q p.1)
                                      (fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q p.1) p.2) p.2 ∧
                                    ∀ (h : E × E),
                                      HasDerivAt
                                        (fun τ => (fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q τ) p.2) h)
                                        ((fderiv ℝ (S.metric e he).geodesicField
                                            (SingularityLab.Geometry.phaseRead e C p.2 p.1))
                                          ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q p.1) p.2) h))
                                        p.1
def SingularityLab.Geometry.SG22Spec.VariationProps.{u_1, u_2} : {E : Type u_1} →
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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ _I _a _b t₀ L R V C =>
  ∀ (zc : ℝ → E × E) (δ : ℝ),
    0 < δ →
      (∀ s ∈ Set.Ioo (-δ) δ, zc s ∈ V) →
        ContDiffOn ℝ 1 zc (Set.Ioo (-δ) δ) →
          zc 0 = SingularityLab.Geometry.SG22Spec.z0 γ t₀ →
            (∀ s ∈ Set.Ioo (-δ) δ, S.IsSpacetimeGeodesic (C (zc s)) (Set.Ioo L R)) ∧
              (∀ t ∈ Set.Ioo L R, C (zc 0) t = γ t) ∧
                (∀ e ∈ atlas E X,
                    ∀ s ∈ Set.Ioo (-δ) δ,
                      ∀ t ∈ Set.Ioo L R,
                        C (zc s) t ∈ e.source →
                          ContDiffAt ℝ 1 (fun q => SingularityLab.Geometry.phaseRead e (fun r => C (zc r)) q.1 q.2)
                            (s, t)) ∧
                  S.IsJacobiAlong γ (SingularityLab.Geometry.varField fun s => C (zc s)) (Set.Ioo L R) ∧
                    SingularityLab.Geometry.varField (fun s => C (zc s)) t₀ = (deriv zc 0).1 ∧
                      S.covDA γ (SingularityLab.Geometry.varField fun s => C (zc s)) t₀ =
                          (deriv zc 0).2 +
                            (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                                (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
                              (deriv zc 0).1 ∧
                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                          ∀ t ∈ Set.Ioo L R,
                            γ t ∈ e.source →
                              HasDerivAt (fun s => SingularityLab.Geometry.phaseRead e C (zc s) t)
                                  ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q t)
                                      (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                    (deriv zc 0))
                                  0 ∧
                                SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.varField fun s => C (zc s)) t =
                                    ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q t)
                                          (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                        (deriv zc 0)).1 ∧
                                  SingularityLab.Geometry.rep e γ
                                      (S.covDA γ (SingularityLab.Geometry.varField fun s => C (zc s))) t =
                                    ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q t)
                                            (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                          (deriv zc 0)).2 +
                                      (((S.metric e he).Γ (↑e (γ t))) (deriv (fun τ => ↑e (γ τ)) t))
                                        ((fderiv ℝ (fun q => SingularityLab.Geometry.phaseRead e C q t)
                                              (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                            (deriv zc 0)).1
def SingularityLab.Geometry.SG22Spec.RealizationProps.{u_1, u_2} : {E : Type u_1} →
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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ I _a _b t₀ L R V C =>
  ∀ (J₀ : ℝ → E),
    S.IsJacobiAlong γ J₀ I →
      ∃ δ > 0,
        (∀ s ∈ Set.Ioo (-δ) δ, SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s ∈ V) ∧
          (∀ s ∈ Set.Ioo (-δ) δ,
              S.IsSpacetimeGeodesic (C (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s)) (Set.Ioo L R)) ∧
            (∀ s ∈ Set.Ioo (-δ) δ,
                SingularityLab.Geometry.phaseRead (chartAt E (γ t₀)) C
                    (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s) t₀ =
                  SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s) ∧
              (∀ t ∈ Set.Ioo L R, C (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ 0) t = γ t) ∧
                S.IsJacobiAlong γ
                    (SingularityLab.Geometry.varField fun s => C (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s))
                    (Set.Ioo L R) ∧
                  ∀ t ∈ Set.Ioo L R,
                    SingularityLab.Geometry.varField (fun s => C (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s))
                          t =
                        J₀ t ∧
                      S.covDA γ
                          (SingularityLab.Geometry.varField fun s =>
                            C (SingularityLab.Geometry.SG22Spec.jacPath S γ t₀ J₀ s))
                          t =
                        S.covDA γ J₀ t
def SingularityLab.Geometry.SG22Spec.EndpointProps.{u_1, u_2} : {E : Type u_1} →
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
                      (ℝ → X) → Set ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Set (E × E) → (E × E → ℝ → X) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] S
    γ I a b t₀ L R V C =>
  (∀ (h : E × E),
      ∃ Jh,
        S.IsJacobiAlong γ Jh I ∧
          Jh t₀ = h.1 ∧
            S.covDA γ Jh t₀ =
              h.2 +
                (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                    (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
                  h.1) ∧
    ∀ (ea : OpenPartialHomeomorph X E) (hea : ea ∈ atlas E X) (eb : OpenPartialHomeomorph X E) (heb : eb ∈ atlas E X),
      γ a ∈ ea.source →
        γ b ∈ eb.source →
          ∃ V',
            IsOpen V' ∧
              SingularityLab.Geometry.SG22Spec.z0 γ t₀ ∈ V' ∧
                V' ⊆ V ∧
                  (∀ z ∈ V', C z a ∈ ea.source ∧ C z b ∈ eb.source) ∧
                    ContDiffOn ℝ 1 (fun z => (↑ea (C z a), ↑eb (C z b))) V' ∧
                      ContDiffOn ℝ 1
                          (fun z =>
                            (SingularityLab.Geometry.phaseRead ea C z a, SingularityLab.Geometry.phaseRead eb C z b))
                          V' ∧
                        HasFDerivAt (fun z => (↑ea (C z a), ↑eb (C z b)))
                            (fderiv ℝ (fun z => (↑ea (C z a), ↑eb (C z b))) (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                            (SingularityLab.Geometry.SG22Spec.z0 γ t₀) ∧
                          HasFDerivAt
                              (fun z =>
                                (SingularityLab.Geometry.phaseRead ea C z a,
                                  SingularityLab.Geometry.phaseRead eb C z b))
                              (fderiv ℝ
                                (fun z =>
                                  (SingularityLab.Geometry.phaseRead ea C z a,
                                    SingularityLab.Geometry.phaseRead eb C z b))
                                (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                              (SingularityLab.Geometry.SG22Spec.z0 γ t₀) ∧
                            (∀ (h : E × E) (Jh : ℝ → E),
                                S.IsJacobiAlong γ Jh (Set.Ioo L R) →
                                  Jh t₀ = h.1 →
                                    S.covDA γ Jh t₀ =
                                        h.2 +
                                          (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                                              (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
                                            h.1 →
                                      (fderiv ℝ (fun z => (↑ea (C z a), ↑eb (C z b)))
                                              (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                            h =
                                          (SingularityLab.Geometry.rep ea γ Jh a,
                                            SingularityLab.Geometry.rep eb γ Jh b) ∧
                                        (fderiv ℝ
                                              (fun z =>
                                                (SingularityLab.Geometry.phaseRead ea C z a,
                                                  SingularityLab.Geometry.phaseRead eb C z b))
                                              (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                            h =
                                          ((SingularityLab.Geometry.rep ea γ Jh a,
                                              SingularityLab.Geometry.rep ea γ (S.covDA γ Jh) a -
                                                (((S.metric ea hea).Γ (↑ea (γ a))) (deriv (fun τ => ↑ea (γ τ)) a))
                                                  (SingularityLab.Geometry.rep ea γ Jh a)),
                                            SingularityLab.Geometry.rep eb γ Jh b,
                                            SingularityLab.Geometry.rep eb γ (S.covDA γ Jh) b -
                                              (((S.metric eb heb).Γ (↑eb (γ b))) (deriv (fun τ => ↑eb (γ τ)) b))
                                                (SingularityLab.Geometry.rep eb γ Jh b))) ∧
                              ∀ (J₀ : ℝ → E),
                                S.IsJacobiAlong γ J₀ I →
                                  (fderiv ℝ (fun z => (↑ea (C z a), ↑eb (C z b)))
                                          (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                        (J₀ t₀,
                                          S.covDA γ J₀ t₀ -
                                            (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                                                (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
                                              (J₀ t₀)) =
                                      (SingularityLab.Geometry.rep ea γ J₀ a, SingularityLab.Geometry.rep eb γ J₀ b) ∧
                                    (fderiv ℝ
                                          (fun z =>
                                            (SingularityLab.Geometry.phaseRead ea C z a,
                                              SingularityLab.Geometry.phaseRead eb C z b))
                                          (SingularityLab.Geometry.SG22Spec.z0 γ t₀))
                                        (J₀ t₀,
                                          S.covDA γ J₀ t₀ -
                                            (((S.met (γ t₀)).Γ (SingularityLab.Geometry.SG22Spec.z0 γ t₀).1)
                                                (SingularityLab.Geometry.SG22Spec.z0 γ t₀).2)
                                              (J₀ t₀)) =
                                      ((SingularityLab.Geometry.rep ea γ J₀ a,
                                          SingularityLab.Geometry.rep ea γ (S.covDA γ J₀) a -
                                            (((S.metric ea hea).Γ (↑ea (γ a))) (deriv (fun τ => ↑ea (γ τ)) a))
                                              (SingularityLab.Geometry.rep ea γ J₀ a)),
                                        SingularityLab.Geometry.rep eb γ J₀ b,
                                        SingularityLab.Geometry.rep eb γ (S.covDA γ J₀) b -
                                          (((S.metric eb heb).Γ (↑eb (γ b))) (deriv (fun τ => ↑eb (γ τ)) b))
                                            (SingularityLab.Geometry.rep eb γ J₀ b))
def SingularityLab.Geometry.SG22Spec.CompactSegment.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (γ : ℝ → X) (I : Set ℝ) (a b t₀ : ℝ),
    S.IsSpacetimeGeodesic γ I →
      a ≤ b →
        Set.Icc a b ⊆ I →
          t₀ ∈ Set.Icc a b →
            ∃ L R V C,
              SingularityLab.Geometry.SG22Spec.FamilyProps S γ I a b t₀ L R V C ∧
                SingularityLab.Geometry.SG22Spec.VariationProps S γ I a b t₀ L R V C ∧
                  SingularityLab.Geometry.SG22Spec.RealizationProps S γ I a b t₀ L R V C ∧
                    SingularityLab.Geometry.SG22Spec.EndpointProps S γ I a b t₀ L R V C
def SingularityLab.Geometry.SG22Spec.ControlCompactT : Prop :=
SingularityLab.Geometry.TwoChart.gamma 2 ∉ SingularityLab.Geometry.TwoChart.eMinus.source ∧
  SingularityLab.Geometry.TwoChart.gamma (-2) ∉ SingularityLab.Geometry.TwoChart.ePlus.source ∧
    chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.TwoChart.gamma 0) =
        SingularityLab.Geometry.TwoChart.ePlus ∧
      SingularityLab.Geometry.SG22Spec.z0 SingularityLab.Geometry.TwoChart.gamma 0 =
          (0, SingularityLab.Geometry.StrictC2.ev 0) ∧
        SingularityLab.Geometry.TwoChart.zT 0 = (0, SingularityLab.Geometry.StrictC2.ev 0) ∧
          SingularityLab.Geometry.TwoChart.zV 0 = (0, SingularityLab.Geometry.StrictC2.ev 0) ∧
            SingularityLab.Geometry.StrictC2.a 2 = 9 ∧
              SingularityLab.Geometry.StrictC2.a (-2) = 9 ∧
                0 < SingularityLab.Geometry.TwoChart.Bint 2 ∧
                  SingularityLab.Geometry.TwoChart.Bint (-2) < 0 ∧
                    ∃ L R V C,
                      SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.TwoChart.S
                          SingularityLab.Geometry.TwoChart.gamma Set.univ (-2) 2 0 L R V C ∧
                        SingularityLab.Geometry.SG22Spec.VariationProps SingularityLab.Geometry.TwoChart.S
                            SingularityLab.Geometry.TwoChart.gamma Set.univ (-2) 2 0 L R V C ∧
                          SingularityLab.Geometry.SG22Spec.RealizationProps SingularityLab.Geometry.TwoChart.S
                              SingularityLab.Geometry.TwoChart.gamma Set.univ (-2) 2 0 L R V C ∧
                            SingularityLab.Geometry.SG22Spec.EndpointProps SingularityLab.Geometry.TwoChart.S
                                SingularityLab.Geometry.TwoChart.gamma Set.univ (-2) 2 0 L R V C ∧
                              (∃ δ > 0,
                                  ∀ s ∈ Set.Ioo (-δ) δ,
                                    SingularityLab.Geometry.TwoChart.zT s ∈ V ∧
                                      ∀ t ∈ Set.Ioo L R,
                                        C (SingularityLab.Geometry.TwoChart.zT s) t =
                                          SingularityLab.Geometry.TwoChart.famT s t) ∧
                                (∀ t ∈ Set.Ioo L R,
                                    SingularityLab.Geometry.varField
                                          (fun s => C (SingularityLab.Geometry.TwoChart.zT s)) t =
                                        SingularityLab.Geometry.TwoChart.tJ t ∧
                                      SingularityLab.Geometry.TwoChart.S.covDA SingularityLab.Geometry.TwoChart.gamma
                                          (SingularityLab.Geometry.varField fun s =>
                                            C (SingularityLab.Geometry.TwoChart.zT s))
                                          t =
                                        SingularityLab.Geometry.TwoChart.physField
                                          SingularityLab.Geometry.TwoChart.gamma
                                          (fun r =>
                                            (SingularityLab.Geometry.StrictC2.da r /
                                                SingularityLab.Geometry.StrictC2.a r) •
                                              SingularityLab.Geometry.StrictC2.ev 1)
                                          t) ∧
                                  (∀ t ∈ Set.Ioo L R,
                                      t < 1 →
                                        (fderiv ℝ
                                              (fun q =>
                                                SingularityLab.Geometry.phaseRead
                                                  SingularityLab.Geometry.TwoChart.eMinus C q t)
                                              (SingularityLab.Geometry.TwoChart.zT 0))
                                            (SingularityLab.Geometry.StrictC2.ev 1, 0) =
                                          (SingularityLab.Geometry.StrictC2.ev 1, 0)) ∧
                                    (∀ t ∈ Set.Ioo L R,
                                        -1 < t →
                                          (fderiv ℝ
                                                (fun q =>
                                                  SingularityLab.Geometry.phaseRead
                                                    SingularityLab.Geometry.TwoChart.ePlus C q t)
                                                (SingularityLab.Geometry.TwoChart.zT 0))
                                              (SingularityLab.Geometry.StrictC2.ev 1, 0) =
                                            (SingularityLab.Geometry.StrictC2.ev 1, 0)) ∧
                                      (∃ δ > 0, ∀ s ∈ Set.Ioo (-δ) δ, SingularityLab.Geometry.TwoChart.zV s ∈ V) ∧
                                        (∀ t ∈ Set.Ioo L R,
                                            SingularityLab.Geometry.varField
                                                  (fun s => C (SingularityLab.Geometry.TwoChart.zV s)) t =
                                                SingularityLab.Geometry.TwoChart.physField
                                                  SingularityLab.Geometry.TwoChart.gamma
                                                  (fun r =>
                                                    SingularityLab.Geometry.TwoChart.Bint r •
                                                      SingularityLab.Geometry.StrictC2.ev 1)
                                                  t ∧
                                              SingularityLab.Geometry.TwoChart.S.covDA
                                                  SingularityLab.Geometry.TwoChart.gamma
                                                  (SingularityLab.Geometry.varField fun s =>
                                                    C (SingularityLab.Geometry.TwoChart.zV s))
                                                  t =
                                                SingularityLab.Geometry.TwoChart.physField
                                                  SingularityLab.Geometry.TwoChart.gamma
                                                  (fun r =>
                                                    ((SingularityLab.Geometry.StrictC2.a r ^ 2)⁻¹ +
                                                        SingularityLab.Geometry.StrictC2.da r /
                                                            SingularityLab.Geometry.StrictC2.a r *
                                                          SingularityLab.Geometry.TwoChart.Bint r) •
                                                      SingularityLab.Geometry.StrictC2.ev 1)
                                                  t) ∧
                                          (∀ t ∈ Set.Ioo L R,
                                              t < 1 →
                                                (fderiv ℝ
                                                      (fun q =>
                                                        SingularityLab.Geometry.phaseRead
                                                          SingularityLab.Geometry.TwoChart.eMinus C q t)
                                                      (SingularityLab.Geometry.TwoChart.zV 0))
                                                    (0, SingularityLab.Geometry.StrictC2.ev 1) =
                                                  (SingularityLab.Geometry.TwoChart.Bint t •
                                                      SingularityLab.Geometry.StrictC2.ev 1,
                                                    (SingularityLab.Geometry.StrictC2.a t ^ 2)⁻¹ •
                                                      SingularityLab.Geometry.StrictC2.ev 1)) ∧
                                            (∀ t ∈ Set.Ioo L R,
                                                -1 < t →
                                                  (fderiv ℝ
                                                        (fun q =>
                                                          SingularityLab.Geometry.phaseRead
                                                            SingularityLab.Geometry.TwoChart.ePlus C q t)
                                                        (SingularityLab.Geometry.TwoChart.zV 0))
                                                      (0, SingularityLab.Geometry.StrictC2.ev 1) =
                                                    (SingularityLab.Geometry.TwoChart.Bint t •
                                                        SingularityLab.Geometry.StrictC2.ev 1,
                                                      (SingularityLab.Geometry.StrictC2.a t ^ 2)⁻¹ •
                                                        SingularityLab.Geometry.StrictC2.ev 1)) ∧
                                              (∀ t ∈ Set.Ioo L R,
                                                  ∀ (i : Fin 3),
                                                    (SingularityLab.Geometry.TwoChart.S.jacobiMatA
                                                          SingularityLab.Geometry.TwoChart.gamma
                                                          SingularityLab.Geometry.TwoChart.tFrame
                                                          (fun x =>
                                                            SingularityLab.Geometry.varField fun s =>
                                                              C (SingularityLab.Geometry.TwoChart.zV s))
                                                          t i 0 =
                                                        if i = 0 then
                                                          SingularityLab.Geometry.StrictC2.a t *
                                                            SingularityLab.Geometry.TwoChart.Bint t
                                                        else 0) ∧
                                                      SingularityLab.Geometry.TwoChart.S.jacobiMatA'
                                                          SingularityLab.Geometry.TwoChart.gamma
                                                          SingularityLab.Geometry.TwoChart.tFrame
                                                          (fun x =>
                                                            SingularityLab.Geometry.varField fun s =>
                                                              C (SingularityLab.Geometry.TwoChart.zV s))
                                                          t i 0 =
                                                        if i = 0 then
                                                          SingularityLab.Geometry.StrictC2.da t *
                                                              SingularityLab.Geometry.TwoChart.Bint t +
                                                            (SingularityLab.Geometry.StrictC2.a t)⁻¹
                                                        else 0) ∧
                                                (fderiv ℝ
                                                        (fun z =>
                                                          (↑SingularityLab.Geometry.TwoChart.eMinus (C z (-2)),
                                                            ↑SingularityLab.Geometry.TwoChart.ePlus (C z 2)))
                                                        (SingularityLab.Geometry.TwoChart.zV 0))
                                                      (0, SingularityLab.Geometry.StrictC2.ev 1) =
                                                    (SingularityLab.Geometry.TwoChart.Bint (-2) •
                                                        SingularityLab.Geometry.StrictC2.ev 1,
                                                      SingularityLab.Geometry.TwoChart.Bint 2 •
                                                        SingularityLab.Geometry.StrictC2.ev 1) ∧
                                                  (fderiv ℝ
                                                          (fun z =>
                                                            (SingularityLab.Geometry.phaseRead
                                                                SingularityLab.Geometry.TwoChart.eMinus C z (-2),
                                                              SingularityLab.Geometry.phaseRead
                                                                SingularityLab.Geometry.TwoChart.ePlus C z 2))
                                                          (SingularityLab.Geometry.TwoChart.zV 0))
                                                        (0, SingularityLab.Geometry.StrictC2.ev 1) =
                                                      ((SingularityLab.Geometry.TwoChart.Bint (-2) •
                                                            SingularityLab.Geometry.StrictC2.ev 1,
                                                          (1 / 81) • SingularityLab.Geometry.StrictC2.ev 1),
                                                        SingularityLab.Geometry.TwoChart.Bint 2 •
                                                          SingularityLab.Geometry.StrictC2.ev 1,
                                                        (1 / 81) • SingularityLab.Geometry.StrictC2.ev 1) ∧
                                                    (fderiv ℝ
                                                            (fun z =>
                                                              (SingularityLab.Geometry.phaseRead
                                                                  SingularityLab.Geometry.TwoChart.eMinus C z (-2),
                                                                SingularityLab.Geometry.phaseRead
                                                                  SingularityLab.Geometry.TwoChart.ePlus C z 2))
                                                            (SingularityLab.Geometry.TwoChart.zT 0))
                                                          (SingularityLab.Geometry.StrictC2.ev 1, 0) =
                                                        ((SingularityLab.Geometry.StrictC2.ev 1, 0),
                                                          SingularityLab.Geometry.StrictC2.ev 1, 0) ∧
                                                      ∀ z ∈ V,
                                                        ∀ t ∈ Set.Ioo (-1) 1,
                                                          C z t ∈ SingularityLab.Geometry.TwoChart.eMinus.source →
                                                            C z t ∈ SingularityLab.Geometry.TwoChart.ePlus.source →
                                                              SingularityLab.Geometry.phaseRead
                                                                  SingularityLab.Geometry.TwoChart.ePlus C z t =
                                                                (↑(SingularityLab.Geometry.transition
                                                                        SingularityLab.Geometry.TwoChart.eMinus
                                                                        SingularityLab.Geometry.TwoChart.ePlus)
                                                                    (SingularityLab.Geometry.phaseRead
                                                                        SingularityLab.Geometry.TwoChart.eMinus C z
                                                                        t).1,
                                                                  (fderiv ℝ
                                                                      (↑(SingularityLab.Geometry.transition
                                                                          SingularityLab.Geometry.TwoChart.eMinus
                                                                          SingularityLab.Geometry.TwoChart.ePlus))
                                                                      (SingularityLab.Geometry.phaseRead
                                                                          SingularityLab.Geometry.TwoChart.eMinus C z
                                                                          t).1)
                                                                    (SingularityLab.Geometry.phaseRead
                                                                        SingularityLab.Geometry.TwoChart.eMinus C z
                                                                        t).2)
def SingularityLab.Geometry.SG22Spec.ControlCompactN : Prop :=
SingularityLab.Geometry.TwoChart.gammaN 2 ∉ SingularityLab.Geometry.TwoChart.eMinus.source ∧
  SingularityLab.Geometry.TwoChart.gammaN (-2) ∉ SingularityLab.Geometry.TwoChart.ePlus.source ∧
    chartAt SingularityLab.Geometry.TwoChart.E4 (SingularityLab.Geometry.TwoChart.gammaN 0) =
        SingularityLab.Geometry.TwoChart.ePlus ∧
      SingularityLab.Geometry.SG22Spec.z0 SingularityLab.Geometry.TwoChart.gammaN 0 =
          (0, SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2) ∧
        SingularityLab.Geometry.TwoChart.zN 0 =
            (0, SingularityLab.Geometry.StrictC2.ev 0 + SingularityLab.Geometry.StrictC2.ev 2) ∧
          ∃ L R V C,
            SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.TwoChart.S
                SingularityLab.Geometry.TwoChart.gammaN Set.univ (-2) 2 0 L R V C ∧
              SingularityLab.Geometry.SG22Spec.VariationProps SingularityLab.Geometry.TwoChart.S
                  SingularityLab.Geometry.TwoChart.gammaN Set.univ (-2) 2 0 L R V C ∧
                SingularityLab.Geometry.SG22Spec.RealizationProps SingularityLab.Geometry.TwoChart.S
                    SingularityLab.Geometry.TwoChart.gammaN Set.univ (-2) 2 0 L R V C ∧
                  SingularityLab.Geometry.SG22Spec.EndpointProps SingularityLab.Geometry.TwoChart.S
                      SingularityLab.Geometry.TwoChart.gammaN Set.univ (-2) 2 0 L R V C ∧
                    (∃ δ > 0,
                        ∀ s ∈ Set.Ioo (-δ) δ,
                          SingularityLab.Geometry.TwoChart.zN s ∈ V ∧
                            ∀ t ∈ Set.Ioo L R,
                              C (SingularityLab.Geometry.TwoChart.zN s) t = SingularityLab.Geometry.TwoChart.famN s t) ∧
                      (∀ t ∈ Set.Ioo L R,
                          SingularityLab.Geometry.varField (fun s => C (SingularityLab.Geometry.TwoChart.zN s)) t =
                              SingularityLab.Geometry.TwoChart.nJ t ∧
                            SingularityLab.Geometry.TwoChart.S.covDA SingularityLab.Geometry.TwoChart.gammaN
                                (SingularityLab.Geometry.varField fun s => C (SingularityLab.Geometry.TwoChart.zN s))
                                t =
                              SingularityLab.Geometry.TwoChart.physField SingularityLab.Geometry.TwoChart.gammaN
                                (fun r =>
                                  (SingularityLab.Geometry.StrictC2.da r / SingularityLab.Geometry.StrictC2.a r) •
                                    SingularityLab.Geometry.StrictC2.ev 1)
                                t) ∧
                        (fderiv ℝ
                              (fun z =>
                                (SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.eMinus C z (-2),
                                  SingularityLab.Geometry.phaseRead SingularityLab.Geometry.TwoChart.ePlus C z 2))
                              (SingularityLab.Geometry.TwoChart.zN 0))
                            (SingularityLab.Geometry.StrictC2.ev 1, 0) =
                          ((SingularityLab.Geometry.StrictC2.ev 1, 0), SingularityLab.Geometry.StrictC2.ev 1, 0)
def SingularityLab.Geometry.SG22Spec.NegativeChartBoundary : Prop :=
((SingularityLab.Geometry.TwoChart.S.metric SingularityLab.Geometry.TwoChart.eMinus
          SingularityLab.Geometry.TwoChart.eMinus_mem).IsGeodesic
      SingularityLab.Geometry.StrictC2.gam (Set.Iio 1) ∧
    (∀ (c : ℝ → SingularityLab.Geometry.TwoChart.E4) (J : Set ℝ),
        (SingularityLab.Geometry.TwoChart.S.metric SingularityLab.Geometry.TwoChart.eMinus
                SingularityLab.Geometry.TwoChart.eMinus_mem).IsGeodesic
            c J →
          Set.Iio 1 ⊆ J → Set.EqOn c SingularityLab.Geometry.StrictC2.gam (Set.Iio 1) → J ⊆ Set.Iio 1) ∧
      (∀ s < 1,
          ↑SingularityLab.Geometry.TwoChart.eMinus (SingularityLab.Geometry.TwoChart.gamma s) =
            SingularityLab.Geometry.StrictC2.gam s) ∧
        SingularityLab.Geometry.TwoChart.S.IsSpacetimeGeodesic SingularityLab.Geometry.TwoChart.gamma Set.univ ∧
          ∀ (s : ℝ),
            1 ≤ s → SingularityLab.Geometry.TwoChart.gamma s ∉ SingularityLab.Geometry.TwoChart.eMinus.source) ∧
  (∀ s ≤ -1, SingularityLab.Geometry.TwoChart.gamma s ∉ SingularityLab.Geometry.TwoChart.ePlus.source) ∧
    ¬Set.Icc (-2) 2 ⊆ Set.Iio 1 ∧
      ∃ L R V C,
        SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.TwoChart.S
          SingularityLab.Geometry.TwoChart.gamma Set.univ (-2) 2 0 L R V C
def SingularityLab.Geometry.SG22Spec.NegativeHalfspace : Prop :=
(∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4)
    (he : e ∈ atlas SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.HX),
    e = SingularityLab.Geometry.HalfSpace.chart ∧
      e.source = Set.univ ∧
        e.target = SingularityLab.Geometry.HalfSpace.U ∧
          ((SingularityLab.Geometry.HalfSpace.SH.metric e he).g = fun x => SingularityLab.Geometry.Minkowski.eta) ∧
            ((SingularityLab.Geometry.HalfSpace.SH.metric e he).Γ = fun x => 0) ∧
              SingularityLab.Geometry.HalfSpace.SH.timeField e he = fun x => SingularityLab.Geometry.StrictC2.ev 0) ∧
  SingularityLab.Geometry.HalfSpace.U ≠ Set.univ ∧
    SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic SingularityLab.Geometry.HalfSpace.gammaH Set.univ ∧
      (∀ (t : ℝ),
          SingularityLab.Geometry.HalfSpace.SH.gA SingularityLab.Geometry.HalfSpace.gammaH
              (SingularityLab.Geometry.vel SingularityLab.Geometry.HalfSpace.gammaH)
              (SingularityLab.Geometry.vel SingularityLab.Geometry.HalfSpace.gammaH) t =
            -1) ∧
        (∀ (s : ℝ),
            |s| < 1 →
              (SingularityLab.Geometry.Minkowski.eta
                    (SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1))
                  (SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1) <
                0) ∧
          (∀ (s : ℝ) (σ : ℝ → SingularityLab.Geometry.HalfSpace.HX) (K : Set ℝ),
              SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic σ K →
                0 ∈ K →
                  σ 0 = SingularityLab.Geometry.HalfSpace.gammaH 0 →
                    SingularityLab.Geometry.vel σ 0 =
                        SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1 →
                      ∀ t ∈ K,
                        ↑SingularityLab.Geometry.HalfSpace.chart (σ t) =
                            t • (SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1) ∧
                          s * t < 1) ∧
            (∀ (s : ℝ),
                s ≠ 0 →
                  ¬∃ σ,
                      SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic σ Set.univ ∧
                        σ 0 = SingularityLab.Geometry.HalfSpace.gammaH 0 ∧
                          SingularityLab.Geometry.vel σ 0 =
                            SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1) ∧
              (¬∃ δ > 0,
                    ∃ F,
                      ∀ s ∈ Set.Ioo (-δ) δ,
                        SingularityLab.Geometry.HalfSpace.SH.IsSpacetimeGeodesic (F s) Set.univ ∧
                          F s 0 = SingularityLab.Geometry.HalfSpace.gammaH 0 ∧
                            SingularityLab.Geometry.vel (F s) 0 =
                              SingularityLab.Geometry.StrictC2.ev 0 + s • SingularityLab.Geometry.StrictC2.ev 1) ∧
                ∀ (a b : ℝ),
                  a ≤ 0 →
                    0 ≤ b →
                      ∃ L R V C,
                        SingularityLab.Geometry.SG22Spec.FamilyProps SingularityLab.Geometry.HalfSpace.SH
                          SingularityLab.Geometry.HalfSpace.gammaH Set.univ a b 0 L R V C
@SingularityLab.Geometry.LorentzSpacetimeC2.compact_segment.{u_1,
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
  @SingularityLab.Geometry.SG22Spec.CompactSegment.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
    S
@SingularityLab.Geometry.LorentzSpacetimeC2.exists_compact.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {a b t₀ : Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (hab : @LE.le.{0} Real Real.instLE a b)
  (habI : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b) I)
  (ht₀ :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Icc.{0} Real Real.instPreorder a b)
      t₀),
  @Exists.{1} Real fun (L : Real) =>
    @Exists.{1} Real fun (R : Real) =>
      @Exists.{u_1 + 1} (Set.{u_1} (Prod.{u_1, u_1} E E)) fun (V : Set.{u_1} (Prod.{u_1, u_1} E E)) =>
        And (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Icc.{0} Real Real.instPreorder L R) I)
          (And
            (∀ (t : Real),
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                  (@Set.Ioo.{0} Real Real.instPreorder L R) t →
                ∀ (z : Prod.{u_1, u_1} E E),
                  @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                      (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) V z →
                    @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                      inst_5 inst_6 inst_7 S
                      (@chartAt.{u_1, u_2} E
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        X inst_3 inst_6 (γ t₀))
                      t₀ t z)
            (And
              (@Set.EqOn.{0, u_2} Real X γ
                (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                  inst_6 inst_7 S
                  (@chartAt.{u_1, u_2} E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    X inst_3 inst_6 (γ t₀))
                  t₀ (@SingularityLab.Geometry.SG22Spec.z0.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ t₀))
                I)
              (@SingularityLab.Geometry.SG22Spec.FamilyProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S γ I a b t₀ L R V
                (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                  inst_6 inst_7 S
                  (@chartAt.{u_1, u_2} E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    X inst_3 inst_6 (γ t₀))
                  t₀))))
@SingularityLab.Geometry.LorentzSpacetimeC2.locRep_along.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ : Real}
  (he₀ :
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
      e₀)
  {γ : Real → X} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (ht₀ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t₀)
  (hγ₀ :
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
            e₀)))
      (γ t₀)),
  And
    (And
      (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) I
        (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀
          (@Prod.mk.{u_1, u_1} E E
            (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              e₀ (γ t₀))
            (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (fun (t : Real) =>
                @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  e₀ (γ t))
              t₀))))
      (@Set.EqOn.{0, u_2} Real X γ
        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀
          (@Prod.mk.{u_1, u_1} E E
            (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              e₀ (γ t₀))
            (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (fun (t : Real) =>
                @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  e₀ (γ t))
              t₀)))
        I))
    (∀ (T : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I T →
        @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀ T
          (@Prod.mk.{u_1, u_1} E E
            (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              e₀ (γ t₀))
            (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (fun (t : Real) =>
                @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  e₀ (γ t))
              t₀)))
@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.extend.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ T' : Real} {z₁ : Prod.{u_1, u_1} E E}
  (hL :
    @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e₀ t₀ T' z₁)
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he :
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
  {T ε : Real} {W : Set.{u_1} (Prod.{u_1, u_1} E E)}
  {Φ : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E}
  (hΦ :
    @SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1
      (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e he)
      T ε W Φ)
  (hT :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@Set.Ioo.{0} Real Real.instPreorder (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) T' ε)
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) T' ε))
      T)
  (hsrc :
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
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ z₁ T'))
  (hW :
    @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
      (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) W
      (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀)
        z₁ T')),
  @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S e₀ t₀ T z₁
@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.outFlow.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ t₁ : Real} {z₁ : Prod.{u_1, u_1} E E}
  (hL :
    @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e₀ t₀ t₁ z₁)
  {e' :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he' :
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
      e')
  (hs :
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
            e')))
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ z₁ t₁)),
  @Exists.{1} Real fun (ε' : Real) =>
    @Exists.{u_1 + 1} (Set.{u_1} (Prod.{u_1, u_1} E E)) fun (W' : Set.{u_1} (Prod.{u_1, u_1} E E)) =>
      @Exists.{u_1 + 1} (Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E)
        fun (Φ' : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E) =>
        @Exists.{1} Real fun (κ : Real) =>
          @Exists.{u_1 + 1} (Set.{u_1} (Prod.{u_1, u_1} E E)) fun (U' : Set.{u_1} (Prod.{u_1, u_1} E E)) =>
            And
              (@SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1
                (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                  inst_5 inst_6 inst_7 S e' he')
                t₁ ε' W' Φ')
              (And
                (∀ (z : Prod.{u_1, u_1} E E),
                  @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                      (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) W' z →
                    ∀ (t : Real),
                      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                          (@Set.Ioo.{0} Real Real.instPreorder
                            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₁ ε')
                            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₁ ε'))
                          t →
                        @HasFDerivAt.{0, u_1, u_1} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                          (Prod.{u_1, u_1} E E)
                          (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                          (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                          (@instTopologicalSpaceProd.{u_1, u_1} E E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                          (Prod.{u_1, u_1} E E)
                          (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                          (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                          (@instTopologicalSpaceProd.{u_1, u_1} E E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                          (fun (q : Prod.{u_1, u_1} E E) => Φ' (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E) t q))
                          (@SingularityLab.Geometry.initDeriv.{u_1} E inst inst_1 Φ' t z) z)
                (And
                  (∀ (z : Prod.{u_1, u_1} E E),
                    @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                        (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) W' z →
                      @Eq.{u_1 + 1}
                        (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                          (Prod.{u_1, u_1} E E)
                          (@instTopologicalSpaceProd.{u_1, u_1} E E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                          (@Prod.instAddCommMonoid.{u_1, u_1} E E
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                          (Prod.{u_1, u_1} E E)
                          (@instTopologicalSpaceProd.{u_1, u_1} E E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                          (@Prod.instAddCommMonoid.{u_1, u_1} E E
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                          (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                          (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                        (@SingularityLab.Geometry.initDeriv.{u_1} E inst inst_1 Φ' t₁ z)
                        (@ContinuousLinearMap.id.{0, u_1} Real Real.semiring (Prod.{u_1, u_1} E E)
                          (@instTopologicalSpaceProd.{u_1, u_1} E E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                          (@Prod.instAddCommMonoid.{u_1, u_1} E E
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                          (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))
                  (And
                    (∀ (z : Prod.{u_1, u_1} E E),
                      @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                          (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) W' z →
                        ∀ (t : Real),
                          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                              (@Set.Ioo.{0} Real Real.instPreorder
                                (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₁ ε')
                                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₁ ε'))
                              t →
                            ∀ (h : Prod.{u_1, u_1} E E),
                              @HasDerivAt.{0, u_1} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                                (Prod.{u_1, u_1} E E)
                                (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                (@Prod.instModule.{0, u_1, u_1} Real E E
                                  (@DivisionSemiring.toSemiring.{0} Real
                                    (@Semifield.toDivisionSemiring.{0} Real
                                      (@Field.toSemifield.{0} Real
                                        (@NormedField.toField.{0} Real
                                          (@NontriviallyNormedField.toNormedField.{0} Real
                                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                              Real.denselyNormedField))))))
                                  (@AddCommGroup.toAddCommMonoid.{u_1} E
                                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                  (@AddCommGroup.toAddCommMonoid.{u_1} E
                                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                (@instTopologicalSpaceProd.{u_1, u_1} E E
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                (@Prod.continuousSMul.{0, u_1, u_1} Real E E
                                  (@UniformSpace.toTopologicalSpace.{0} Real
                                    (@PseudoMetricSpace.toUniformSpace.{0} Real
                                      (@SeminormedRing.toPseudoMetricSpace.{0} Real
                                        (@SeminormedCommRing.toSeminormedRing.{0} Real
                                          (@NormedCommRing.toSeminormedCommRing.{0} Real
                                            (@NormedField.toNormedCommRing.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))))
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                  (@UniformSpace.toTopologicalSpace.{u_1} E
                                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                  (@SemigroupAction.toSMul.{0, u_1} Real E
                                    (@Monoid.toSemigroup.{0} Real
                                      (@Semiring.toMonoid.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField))))))))
                                    (@MulAction.toSemigroupAction.{0, u_1} Real E
                                      (@Semiring.toMonoid.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField)))))))
                                      (@DistribMulAction.toMulAction.{0, u_1} Real E
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField)))))))
                                        (@AddCommMonoid.toAddMonoid.{u_1} E
                                          (@AddCommGroup.toAddCommMonoid.{u_1} E
                                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                        (@Module.toDistribMulAction.{0, u_1} Real E
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField))))))
                                          (@AddCommGroup.toAddCommMonoid.{u_1} E
                                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                                  (@SemigroupAction.toSMul.{0, u_1} Real E
                                    (@Monoid.toSemigroup.{0} Real
                                      (@Semiring.toMonoid.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField))))))))
                                    (@MulAction.toSemigroupAction.{0, u_1} Real E
                                      (@Semiring.toMonoid.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField)))))))
                                      (@DistribMulAction.toMulAction.{0, u_1} Real E
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField)))))))
                                        (@AddCommMonoid.toAddMonoid.{u_1} E
                                          (@AddCommGroup.toAddCommMonoid.{u_1} E
                                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                        (@Module.toDistribMulAction.{0, u_1} Real E
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField))))))
                                          (@AddCommGroup.toAddCommMonoid.{u_1} E
                                            (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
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
                                    (@SemigroupAction.toSMul.{0, u_1} Real E
                                      (@Monoid.toSemigroup.{0} Real
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField))))))))
                                      (@MulAction.toSemigroupAction.{0, u_1} Real E
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField)))))))
                                        (@DistribMulAction.toMulAction.{0, u_1} Real E
                                          (@Semiring.toMonoid.{0} Real
                                            (@DivisionSemiring.toSemiring.{0} Real
                                              (@Semifield.toDivisionSemiring.{0} Real
                                                (@Field.toSemifield.{0} Real
                                                  (@NormedField.toField.{0} Real
                                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                        Real.denselyNormedField)))))))
                                          (@AddCommMonoid.toAddMonoid.{u_1} E
                                            (@AddCommGroup.toAddCommMonoid.{u_1} E
                                              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                          (@Module.toDistribMulAction.{0, u_1} Real E
                                            (@DivisionSemiring.toSemiring.{0} Real
                                              (@Semifield.toDivisionSemiring.{0} Real
                                                (@Field.toSemifield.{0} Real
                                                  (@NormedField.toField.{0} Real
                                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                        Real.denselyNormedField))))))
                                            (@AddCommGroup.toAddCommMonoid.{u_1} E
                                              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                                    (@NormedSpace.toIsBoundedSMul.{0, u_1} Real E Real.normedField
                                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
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
                                    (@SemigroupAction.toSMul.{0, u_1} Real E
                                      (@Monoid.toSemigroup.{0} Real
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField))))))))
                                      (@MulAction.toSemigroupAction.{0, u_1} Real E
                                        (@Semiring.toMonoid.{0} Real
                                          (@DivisionSemiring.toSemiring.{0} Real
                                            (@Semifield.toDivisionSemiring.{0} Real
                                              (@Field.toSemifield.{0} Real
                                                (@NormedField.toField.{0} Real
                                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                      Real.denselyNormedField)))))))
                                        (@DistribMulAction.toMulAction.{0, u_1} Real E
                                          (@Semiring.toMonoid.{0} Real
                                            (@DivisionSemiring.toSemiring.{0} Real
                                              (@Semifield.toDivisionSemiring.{0} Real
                                                (@Field.toSemifield.{0} Real
                                                  (@NormedField.toField.{0} Real
                                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                        Real.denselyNormedField)))))))
                                          (@AddCommMonoid.toAddMonoid.{u_1} E
                                            (@AddCommGroup.toAddCommMonoid.{u_1} E
                                              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                          (@Module.toDistribMulAction.{0, u_1} Real E
                                            (@DivisionSemiring.toSemiring.{0} Real
                                              (@Semifield.toDivisionSemiring.{0} Real
                                                (@Field.toSemifield.{0} Real
                                                  (@NormedField.toField.{0} Real
                                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                        Real.denselyNormedField))))))
                                            (@AddCommGroup.toAddCommMonoid.{u_1} E
                                              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                                    (@NormedSpace.toIsBoundedSMul.{0, u_1} Real E Real.normedField
                                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                (fun (τ : Real) =>
                                  @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                                    (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                    (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
                                    (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                    (@SingularityLab.Geometry.initDeriv.{u_1} E inst inst_1 Φ' τ z) h)
                                (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                                  (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real
                                    (@DivisionSemiring.toSemiring.{0} Real
                                      (@Semifield.toDivisionSemiring.{0} Real
                                        (@Field.toSemifield.{0} Real
                                          (@NormedField.toField.{0} Real
                                            (@NontriviallyNormedField.toNormedField.{0} Real
                                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                Real.denselyNormedField))))))
                                    (@DivisionSemiring.toSemiring.{0} Real
                                      (@Semifield.toDivisionSemiring.{0} Real
                                        (@Field.toSemifield.{0} Real
                                          (@NormedField.toField.{0} Real
                                            (@NontriviallyNormedField.toNormedField.{0} Real
                                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                Real.denselyNormedField))))))
                                    (@RingHom.id.{0} Real
                                      (@Semiring.toNonAssocSemiring.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField))))))))
                                    (Prod.{u_1, u_1} E E)
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                                      (@Prod.instAddCommGroup.{u_1, u_1} E E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                    (Prod.{u_1, u_1} E E)
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                                      (@Prod.instAddCommGroup.{u_1, u_1} E E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                  (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
                                  (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real
                                    (@DivisionSemiring.toSemiring.{0} Real
                                      (@Semifield.toDivisionSemiring.{0} Real
                                        (@Field.toSemifield.{0} Real
                                          (@NormedField.toField.{0} Real
                                            (@NontriviallyNormedField.toNormedField.{0} Real
                                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                Real.denselyNormedField))))))
                                    (@DivisionSemiring.toSemiring.{0} Real
                                      (@Semifield.toDivisionSemiring.{0} Real
                                        (@Field.toSemifield.{0} Real
                                          (@NormedField.toField.{0} Real
                                            (@NontriviallyNormedField.toNormedField.{0} Real
                                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                Real.denselyNormedField))))))
                                    (@RingHom.id.{0} Real
                                      (@Semiring.toNonAssocSemiring.{0} Real
                                        (@DivisionSemiring.toSemiring.{0} Real
                                          (@Semifield.toDivisionSemiring.{0} Real
                                            (@Field.toSemifield.{0} Real
                                              (@NormedField.toField.{0} Real
                                                (@NontriviallyNormedField.toNormedField.{0} Real
                                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                    Real.denselyNormedField))))))))
                                    (Prod.{u_1, u_1} E E)
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                                      (@Prod.instAddCommGroup.{u_1, u_1} E E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                    (Prod.{u_1, u_1} E E)
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                                      (@Prod.instAddCommGroup.{u_1, u_1} E E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                  (@fderiv.{0, u_1, u_1} Real
                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                                    (Prod.{u_1, u_1} E E)
                                    (@Prod.instAddCommGroup.{u_1, u_1} E E
                                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (Prod.{u_1, u_1} E E)
                                    (@Prod.instAddCommGroup.{u_1, u_1} E E
                                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                    (@Prod.instModule.{0, u_1, u_1} Real E E
                                      (@DivisionSemiring.toSemiring.{0} Real
                                        (@Semifield.toDivisionSemiring.{0} Real
                                          (@Field.toSemifield.{0} Real
                                            (@NormedField.toField.{0} Real
                                              (@NontriviallyNormedField.toNormedField.{0} Real
                                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                                  Real.denselyNormedField))))))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@AddCommGroup.toAddCommMonoid.{u_1} E
                                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                      (@UniformSpace.toTopologicalSpace.{u_1} E
                                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                    (@SingularityLab.Geometry.LorentzMetricC2.geodesicField.{u_1} E inst inst_1
                                      (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1
                                        inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e' he'))
                                    (Φ' (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E) t z)))
                                  (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                                    (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                    (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
                                    (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                                      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (Prod.{u_1, u_1} E E)
                                      (@instTopologicalSpaceProd.{u_1, u_1} E E
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                        (@UniformSpace.toTopologicalSpace.{u_1} E
                                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                                      (@Prod.instAddCommMonoid.{u_1, u_1} E E
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                                      (@Prod.instModule.{0, u_1, u_1} Real E E Real.semiring
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@AddCommGroup.toAddCommMonoid.{u_1} E
                                          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                                        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                                    (@SingularityLab.Geometry.initDeriv.{u_1} E inst inst_1 Φ' t z) h))
                                t)
                    (And
                      (@LT.lt.{0} Real Real.instLT
                        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
                      (And (@LE.le.{0} Real Real.instLE κ ε')
                        (And
                          (@IsOpen.{u_1} (Prod.{u_1, u_1} E E)
                            (@instTopologicalSpaceProd.{u_1, u_1} E E
                              (@UniformSpace.toTopologicalSpace.{u_1} E
                                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                              (@UniformSpace.toTopologicalSpace.{u_1} E
                                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                            U')
                          (And
                            (@Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                              (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) U' z₁)
                            (And
                              (@ContDiffOn.{0, u_1, u_1} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                                (Prod.{u_1, u_1} E E) (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst)
                                (@Prod.normedSpace.{0, u_1, u_1} Real E E
                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1 inst_1)
                                (Prod.{u_1, u_1} E E) (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst)
                                (@Prod.normedSpace.{0, u_1, u_1} Real E E
                                  (@NontriviallyNormedField.toNormedField.{0} Real
                                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1 inst_1)
                                (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
                                  (@One.toOfNat1.{0} (WithTop.{0} ENat)
                                    (@WithTop.one.{0} ENat
                                      (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
                                (fun (z : Prod.{u_1, u_1} E E) =>
                                  @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3
                                    (Prod.{u_1, u_1} E E) e'
                                    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X
                                      inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                                    z t₁)
                                U')
                              (∀ (z : Prod.{u_1, u_1} E E),
                                @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                                    (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) U' z →
                                  And
                                    (@Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                                      (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) W'
                                      (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3
                                        (Prod.{u_1, u_1} E E) e'
                                        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1
                                          inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                                        z t₁))
                                    (∀ (t : Real),
                                      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                                          (@Set.Ioo.{0} Real Real.instPreorder
                                            (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₁ κ)
                                            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₁
                                              κ))
                                          t →
                                        And
                                          (@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1
                                            inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀ t z)
                                          (And
                                            (@Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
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
                                                    e')))
                                              (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1
                                                inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀ z t))
                                            (And
                                              (@Eq.{u_1 + 1} (Prod.{u_1, u_1} E E)
                                                (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X
                                                  inst_3 (Prod.{u_1, u_1} E E) e'
                                                  (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst
                                                    inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                                                  z t)
                                                (Φ'
                                                  (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E) t
                                                    (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X
                                                      inst_3 (Prod.{u_1, u_1} E E) e'
                                                      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E
                                                        inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                                                      z t₁))))
                                              (@Eq.{u_2 + 1} X
                                                (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst
                                                  inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀ z t)
                                                (@SingularityLab.Geometry.phaseCurve.{u_1, u_2} E inst X inst_3 e' Φ'
                                                  (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X
                                                    inst_3 (Prod.{u_1, u_1} E E) e'
                                                    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst
                                                      inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                                                    z t₁)
                                                  t))))))))))))))
@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.variation.{u_1,
    u_2} : ∀ {E : ⋯} [inst : ⋯] [inst_1 : ⋯] [inst_2 : ⋯] {X : ⋯} [inst_3 : ⋯] [inst_4 : ⋯] [inst_5 : ⋯] [inst_6 : ⋯]
  [inst_7 : ⋯] {S : ⋯} {e₀ : ⋯} {t₀ t₁ : ⋯} {z₁ : ⋯} (hL : ⋯) {e : ⋯} (he : ⋯)
  (hs :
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
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E ⋯))))
            ⋯)))
      ⋯)
  {zc : Real → Prod.{u_1, u_1} E E} {δ : Real}
  (hδ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
  (hzc :
    @ContDiffOn.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (Prod.{u_1, u_1} E E) (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst)
      (@Prod.normedSpace.{0, u_1, u_1} Real E E
        (@NontriviallyNormedField.toNormedField.{0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1 inst_1)
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      zc (@Set.Ioo.{0} Real Real.instPreorder (@Neg.neg.{0} Real Real.instNeg δ) δ))
  (hzc0 :
    @Eq.{u_1 + 1} (Prod.{u_1, u_1} E E) (zc (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      z₁),
  And
    (@SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4 inst_5
      inst_7 S
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ z₁)
      (@SingularityLab.Geometry.varField.{u_1, u_2} E inst inst_1 X inst_3 inst_6 fun (s : Real) =>
        @SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀ (zc s))
      t₁)
    (And
      (@HasDerivAt.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        (Prod.{u_1, u_1} E E)
        (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
        (@Prod.instModule.{0, u_1, u_1} Real E E
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@instTopologicalSpaceProd.{u_1, u_1} E E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
        (@Prod.continuousSMul.{0, u_1, u_1} Real E E
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real
              (@SeminormedRing.toPseudoMetricSpace.{0} Real
                (@SeminormedCommRing.toSeminormedRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real
                    (@NormedField.toNormedCommRing.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          (@SemigroupAction.toSMul.{0, u_1} Real E
            (@Monoid.toSemigroup.{0} Real
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@MulAction.toSemigroupAction.{0, u_1} Real E
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@DistribMulAction.toMulAction.{0, u_1} Real E
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                (@AddCommMonoid.toAddMonoid.{u_1} E
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
          (@SemigroupAction.toSMul.{0, u_1} Real E
            (@Monoid.toSemigroup.{0} Real
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@MulAction.toSemigroupAction.{0, u_1} Real E
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@DistribMulAction.toMulAction.{0, u_1} Real E
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                (@AddCommMonoid.toAddMonoid.{u_1} E
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
            (@SemigroupAction.toSMul.{0, u_1} Real E
              (@Monoid.toSemigroup.{0} Real
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              (@MulAction.toSemigroupAction.{0, u_1} Real E
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                (@DistribMulAction.toMulAction.{0, u_1} Real E
                  (@Semiring.toMonoid.{0} Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                  (@AddCommMonoid.toAddMonoid.{u_1} E
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
            (@SemigroupAction.toSMul.{0, u_1} Real E
              (@Monoid.toSemigroup.{0} Real
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              (@MulAction.toSemigroupAction.{0, u_1} Real E
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                (@DistribMulAction.toMulAction.{0, u_1} Real E
                  (@Semiring.toMonoid.{0} Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                  (@AddCommMonoid.toAddMonoid.{u_1} E
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
        (fun (s : Real) =>
          @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
            (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀)
            (zc s) t₁)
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
            (Prod.{u_1, u_1} E E)
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
              (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
            (Prod.{u_1, u_1} E E)
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
              (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
          (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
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
            (Prod.{u_1, u_1} E E)
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
              (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
            (Prod.{u_1, u_1} E E)
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
              (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
          (@fderiv.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            (Prod.{u_1, u_1} E E)
            (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (Prod.{u_1, u_1} E E)
            (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            (fun (q : Prod.{u_1, u_1} E E) =>
              @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                  inst_6 inst_7 S e₀ t₀)
                q t₁)
            z₁)
          (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
            (Prod.{u_1, u_1} E E)
            (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
            (@Prod.instModule.{0, u_1, u_1} Real E E
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@instTopologicalSpaceProd.{u_1, u_1} E E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
            zc (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (And
        (@Eq.{u_1 + 1} E
          (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e
            (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z₁)
            (@SingularityLab.Geometry.varField.{u_1, u_2} E inst inst_1 X inst_3 inst_6 fun (s : Real) =>
              @SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S e₀ t₀ (zc s))
            t₁)
          (@Prod.fst.{u_1, u_1} E E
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
                (Prod.{u_1, u_1} E E)
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                (Prod.{u_1, u_1} E E)
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
              (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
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
                (Prod.{u_1, u_1} E E)
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                (Prod.{u_1, u_1} E E)
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
              (@fderiv.{0, u_1, u_1} Real
                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) (Prod.{u_1, u_1} E E)
                (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (Prod.{u_1, u_1} E E)
                (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (fun (q : Prod.{u_1, u_1} E E) =>
                  @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                      inst_5 inst_6 inst_7 S e₀ t₀)
                    q t₁)
                z₁)
              (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                (Prod.{u_1, u_1} E E)
                (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                (@Prod.instModule.{0, u_1, u_1} Real E E
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                (@instTopologicalSpaceProd.{u_1, u_1} E E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                zc (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))))
        (@Eq.{u_1 + 1} E
          (@SingularityLab.Geometry.rep.{u_1, u_2} E inst inst_1 X inst_3 inst_6 e
            (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z₁)
            (@SingularityLab.Geometry.LorentzSpacetimeC2.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_4
              inst_5 inst_7 S
              (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S e₀ t₀ z₁)
              (@SingularityLab.Geometry.varField.{u_1, u_2} E inst inst_1 X inst_3 inst_6 fun (s : Real) =>
                @SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                  inst_6 inst_7 S e₀ t₀ (zc s)))
            t₁)
          (@HAdd.hAdd.{u_1, u_1, u_1} E E E
            (@instHAdd.{u_1} E
              (@AddCommMagma.toAdd.{u_1} E
                (@AddCommSemigroup.toAddCommMagma.{u_1} E
                  (@AddCommMonoid.toAddCommSemigroup.{u_1} E
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
            (@Prod.snd.{u_1, u_1} E E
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
                  (Prod.{u_1, u_1} E E)
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                  (Prod.{u_1, u_1} E E)
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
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
                  (Prod.{u_1, u_1} E E)
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                  (Prod.{u_1, u_1} E E)
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                (@fderiv.{0, u_1, u_1} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  (fun (q : Prod.{u_1, u_1} E E) =>
                    @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                        inst_5 inst_6 inst_7 S e₀ t₀)
                      q t₁)
                  z₁)
                (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                  (Prod.{u_1, u_1} E E)
                  (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@Prod.instModule.{0, u_1, u_1} Real E E
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                  (@instTopologicalSpaceProd.{u_1, u_1} E E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                  zc (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))
            (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
              (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
              (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, u_1} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@IsTopologicalAddGroup.toContinuousAdd.{u_1} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, u_1} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@smulCommClass_self.{0, u_1} Real E Real.instCommMonoid
                      (@DistribMulAction.toMulAction.{0, u_1} Real E (@CommMonoid.toMonoid.{0} Real Real.instCommMonoid)
                        (@AddCommMonoid.toAddMonoid.{u_1} E
                          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                        (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))
                    (@UniformContinuousConstSMul.instContinuousConstSMul.{0, u_1} Real E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                      (@SMulZeroClass.toSMul.{0, u_1} Real E
                        (@AddZero.toZero.{u_1} E
                          (@AddZeroClass.toAddZero.{u_1} E
                            (@AddMonoid.toAddZeroClass.{u_1} E
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
                        (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                          (@AddMonoid.toAddZeroClass.{u_1} E
                            (@AddCommMonoid.toAddMonoid.{u_1} E
                              (@AddCommGroup.toAddCommMonoid.{u_1} E
                                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                          (@DistribMulAction.toDistribSMul.{0, u_1} Real E (@Semiring.toMonoid.{0} Real Real.semiring)
                            (@AddCommMonoid.toAddMonoid.{u_1} E
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                            (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                      (@IsBoundedSMul.toUniformContinuousConstSMul.{0, u_1} Real E Real.pseudoMetricSpace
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
                                (@AddCommMonoid.toAddMonoid.{u_1} E
                                  (@AddCommGroup.toAddCommMonoid.{u_1} E
                                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
                          (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                            (@AddMonoid.toAddZeroClass.{u_1} E
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                            (@DistribMulAction.toDistribSMul.{0, u_1} Real E (@Semiring.toMonoid.{0} Real Real.semiring)
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                              (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                        (@NormedSpace.toIsBoundedSMul.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsTopologicalAddGroup.toContinuousAdd.{u_1} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                E
                (fun (x : E) =>
                  @ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                  (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                  (@ContinuousLinearMap.topologicalSpace.{0, 0, u_1, u_1} Real Real Real.normedField Real.normedField
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E E
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                  (@ContinuousLinearMap.addCommMonoid.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@IsTopologicalAddGroup.toContinuousAdd.{u_1} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                  (@ContinuousLinearMap.module.{0, 0, 0, u_1, u_1} Real Real Real Real.semiring Real.semiring
                    Real.semiring E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                    (@smulCommClass_self.{0, u_1} Real E Real.instCommMonoid
                      (@DistribMulAction.toMulAction.{0, u_1} Real E (@CommMonoid.toMonoid.{0} Real Real.instCommMonoid)
                        (@AddCommMonoid.toAddMonoid.{u_1} E
                          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                        (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))))
                    (@UniformContinuousConstSMul.instContinuousConstSMul.{0, u_1} Real E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))
                      (@SMulZeroClass.toSMul.{0, u_1} Real E
                        (@AddZero.toZero.{u_1} E
                          (@AddZeroClass.toAddZero.{u_1} E
                            (@AddMonoid.toAddZeroClass.{u_1} E
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
                        (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                          (@AddMonoid.toAddZeroClass.{u_1} E
                            (@AddCommMonoid.toAddMonoid.{u_1} E
                              (@AddCommGroup.toAddCommMonoid.{u_1} E
                                (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                          (@DistribMulAction.toDistribSMul.{0, u_1} Real E (@Semiring.toMonoid.{0} Real Real.semiring)
                            (@AddCommMonoid.toAddMonoid.{u_1} E
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                            (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                      (@IsBoundedSMul.toUniformContinuousConstSMul.{0, u_1} Real E Real.pseudoMetricSpace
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
                                (@AddCommMonoid.toAddMonoid.{u_1} E
                                  (@AddCommGroup.toAddCommMonoid.{u_1} E
                                    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
                          (@DistribSMul.toSMulZeroClass.{0, u_1} Real E
                            (@AddMonoid.toAddZeroClass.{u_1} E
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))
                            (@DistribMulAction.toDistribSMul.{0, u_1} Real E (@Semiring.toMonoid.{0} Real Real.semiring)
                              (@AddCommMonoid.toAddMonoid.{u_1} E
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                              (@Module.toDistribMulAction.{0, u_1} Real E Real.semiring
                                (@AddCommGroup.toAddCommMonoid.{u_1} E
                                  (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                                (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))))
                        (@NormedSpace.toIsBoundedSMul.{0, u_1} Real E Real.normedField
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                    (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                    (@IsTopologicalAddGroup.toContinuousAdd.{u_1} E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@AddCommGroup.toAddGroup.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                (@SingularityLab.Geometry.LorentzMetricC2.Γ.{u_1} E inst inst_1
                  (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 S e he)
                  (@Prod.fst.{u_1, u_1} E E
                    (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                        inst_5 inst_6 inst_7 S e₀ t₀)
                      z₁ t₁)))
                (@Prod.snd.{u_1, u_1} E E
                  (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                      inst_5 inst_6 inst_7 S e₀ t₀)
                    z₁ t₁)))
              (@Prod.fst.{u_1, u_1} E E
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
                    (Prod.{u_1, u_1} E E)
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                      (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                    (Prod.{u_1, u_1} E E)
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                      (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                  (Prod.{u_1, u_1} E E) (fun (x : Prod.{u_1, u_1} E E) => Prod.{u_1, u_1} E E)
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
                    (Prod.{u_1, u_1} E E)
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                      (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                    (Prod.{u_1, u_1} E E)
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (@AddCommGroup.toAddCommMonoid.{u_1} (Prod.{u_1, u_1} E E)
                      (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
                  (@fderiv.{0, u_1, u_1} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                    (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    (fun (q : Prod.{u_1, u_1} E E) =>
                      @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e
                        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                          inst_4 inst_5 inst_6 inst_7 S e₀ t₀)
                        q t₁)
                    z₁)
                  (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                    (Prod.{u_1, u_1} E E)
                    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                    (@Prod.instModule.{0, u_1, u_1} Real E E
                      (@DivisionSemiring.toSemiring.{0} Real
                        (@Semifield.toDivisionSemiring.{0} Real
                          (@Field.toSemifield.{0} Real
                            (@NormedField.toField.{0} Real
                              (@NontriviallyNormedField.toNormedField.{0} Real
                                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
                      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                    (@instTopologicalSpaceProd.{u_1, u_1} E E
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
                    zc (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))))))))
@SingularityLab.Geometry.LorentzSpacetimeC2.variationProps_of.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {a b t₀ L R : Real} {V : Set.{u_1} (Prod.{u_1, u_1} E E)}
  (hloc :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Ioo.{0} Real Real.instPreorder L R) t →
        ∀ (z : Prod.{u_1, u_1} E E),
          @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
              (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) V z →
            @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S
              (@chartAt.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_3 inst_6 (γ t₀))
              t₀ t z)
  (hF :
    @SingularityLab.Geometry.SG22Spec.FamilyProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      γ I a b t₀ L R V
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t₀))
        t₀)),
  @SingularityLab.Geometry.SG22Spec.VariationProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
    S γ I a b t₀ L R V
    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S
      (@chartAt.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6 (γ t₀))
      t₀)
@SingularityLab.Geometry.LorentzSpacetimeC2.realizationProps_of.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {a b t₀ L R : Real} {V : Set.{u_1} (Prod.{u_1, u_1} E E)}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (hF :
    @SingularityLab.Geometry.SG22Spec.FamilyProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      γ I a b t₀ L R V
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t₀))
        t₀))
  (hVP :
    @SingularityLab.Geometry.SG22Spec.VariationProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ I a b t₀ L R V
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t₀))
        t₀)),
  @SingularityLab.Geometry.SG22Spec.RealizationProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
    inst_7 S γ I a b t₀ L R V
    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S
      (@chartAt.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6 (γ t₀))
      t₀)
@SingularityLab.Geometry.LorentzSpacetimeC2.endpointProps_of.{u_1,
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
  {γ : Real → X} {I : Set.{0} Real} {a b t₀ L R : Real} {V : Set.{u_1} (Prod.{u_1, u_1} E E)}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ I)
  (ht₀I : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t₀)
  (hab : @LE.le.{0} Real Real.instLE a b)
  (hF :
    @SingularityLab.Geometry.SG22Spec.FamilyProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
      γ I a b t₀ L R V
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t₀))
        t₀))
  (hVP :
    @SingularityLab.Geometry.SG22Spec.VariationProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S γ I a b t₀ L R V
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t₀))
        t₀)),
  @SingularityLab.Geometry.SG22Spec.EndpointProps.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7 S
    γ I a b t₀ L R V
    (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S
      (@chartAt.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_3 inst_6 (γ t₀))
      t₀)
@SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo_ext.{u_1,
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
  {p : X} {v : E} {t₀ : Real} {σ : Real → X} {K : Set.{0} Real}
  (hσ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S σ K)
  {T : Real} (hTK : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K T)
  (hTD :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetimeC2.maxDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S p v t₀)
      T)
  (hx :
    @Eq.{u_2 + 1} X (σ T)
      (@SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S p v t₀ T))
  (hv :
    @Eq.{u_1 + 1} E (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 σ T)
      (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
        (@SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 S p v t₀)
        T)),
  And
    (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) K
      (@SingularityLab.Geometry.LorentzSpacetimeC2.maxDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S p v t₀))
    (@Set.EqOn.{0, u_2} Real X σ
      (@SingularityLab.Geometry.LorentzSpacetimeC2.maxGeo.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S p v t₀)
      K)
@SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.piecewise_union.{u_1,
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
  {γ₁ γ₂ : Real → X} {I₁ I₂ : Set.{0} Real}
  (h₁ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ₁ I₁)
  (h₂ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S γ₂ I₂)
  {t : Real} (ht₁ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I₁ t)
  (ht₂ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I₂ t)
  (heq : @Set.EqOn.{0, u_2} Real X γ₁ γ₂ (@Inter.inter.{0} (Set.{0} Real) (@Set.instInter.{0} Real) I₁ I₂))
  [inst_8 : (r : Real) → Decidable (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I₁ r)],
  @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 S (@Set.piecewise.{0, u_2 + 1} Real (fun (a : Real) => X) I₁ γ₁ γ₂ inst_8)
    (@Union.union.{0} (Set.{0} Real) (@Set.instUnion.{0} Real) I₁ I₂)
@SingularityLab.Geometry.LorentzSpacetimeC2.rep_of_flow.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ : Real}
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he :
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
  {T' ε : Real} {W : Set.{u_1} (Prod.{u_1, u_1} E E)}
  {Ψ : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E}
  (hΨ :
    @SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1
      (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e he)
      T' ε W Ψ)
  {U : Set.{u_1} (Prod.{u_1, u_1} E E)} {w : Prod.{u_1, u_1} E E → Prod.{u_1, u_1} E E}
  (hwW : @Set.MapsTo.{u_1, u_1} (Prod.{u_1, u_1} E E) (Prod.{u_1, u_1} E E) w U W)
  (hdat :
    ∀ (z : Prod.{u_1, u_1} E E),
      @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
          (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) U z →
        And
          (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
            (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z)
            T')
          (And
            (@Eq.{u_2 + 1} X
              (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 S e₀ t₀ z T')
              (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                inst_3
                (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  e)
                (@Prod.fst.{u_1, u_1} E E (w z))))
            (@Eq.{u_1 + 1} E
              (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
                (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                  inst_6 inst_7 S e₀ t₀ z)
                T')
              (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                (@SingularityLab.Geometry.trD.{u_1, u_2} E inst inst_1 X inst_3 e
                  (@chartAt.{u_1, u_2} E
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    X inst_3 inst_6
                    (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      inst_3
                      (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        e)
                      (@Prod.fst.{u_1, u_1} E E (w z))))
                  (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    inst_3
                    (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      e)
                    (@Prod.fst.{u_1, u_1} E E (w z))))
                (@Prod.snd.{u_1, u_1} E E (w z))))))
  (z : Prod.{u_1, u_1} E E),
  @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
      (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) U z →
    And
      (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real)
        (@Set.Ioo.{0} Real Real.instPreorder
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) T' ε)
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) T' ε))
        (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀ z))
      (@Set.EqOn.{0, u_2} Real X
        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀ z)
        (@SingularityLab.Geometry.phaseCurve.{u_1, u_2} E inst X inst_3 e Ψ (w z))
        (@Set.Ioo.{0} Real Real.instPreorder
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) T' ε)
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) T' ε)))
@SingularityLab.Geometry.LorentzSpacetimeC2.locRep_base.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ : Real}
  (he₀ :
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
      e₀)
  {z₀ : Prod.{u_1, u_1} E E}
  (hz₀ :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@PartialEquiv.target.{u_2, u_1} X E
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
            e₀)))
      (@Prod.fst.{u_1, u_1} E E z₀)),
  @Exists.{1} Real fun (ε : Real) =>
    @Exists.{u_1 + 1} (Set.{u_1} (Prod.{u_1, u_1} E E)) fun (V₀ : Set.{u_1} (Prod.{u_1, u_1} E E)) =>
      @Exists.{u_1 + 1} (Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E)
        fun (Φ₀ : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E) =>
        And
          (@SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1
            (@SingularityLab.Geometry.LorentzSpacetimeC2.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ he₀)
            t₀ ε V₀ Φ₀)
          (And
            (@Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
              (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) V₀ z₀)
            (∀ (z : Prod.{u_1, u_1} E E),
              @Membership.mem.{u_1, u_1} (Prod.{u_1, u_1} E E) (Set.{u_1} (Prod.{u_1, u_1} E E))
                  (@Set.instMembership.{u_1} (Prod.{u_1, u_1} E E)) V₀ z →
                ∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                      (@Set.Ioo.{0} Real Real.instPreorder
                        (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₀ ε)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₀ ε))
                      t →
                    And
                      (@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                        inst_4 inst_5 inst_6 inst_7 S e₀ t₀ t z)
                      (@Eq.{u_2 + 1} X
                        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                          inst_4 inst_5 inst_6 inst_7 S e₀ t₀ z t)
                        (@SingularityLab.Geometry.phaseCurve.{u_1, u_2} E inst X inst_3 e₀ Φ₀ z t))))
@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.read.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ t₁ : Real} {z₁ : Prod.{u_1, u_1} E E}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e₀ t₀ t₁ z₁)
  {e' :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he' :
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
      e')
  (hs :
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
            e')))
      (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ z₁ t₁)),
  @ContDiffAt.{0, u_1, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
    (Prod.{0, u_1} Real (Prod.{u_1, u_1} E E))
    (@Prod.normedAddCommGroup.{0, u_1} Real (Prod.{u_1, u_1} E E) Real.normedAddCommGroup
      (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst))
    (@Prod.normedSpace.{0, 0, u_1} Real Real (Prod.{u_1, u_1} E E)
      (@NontriviallyNormedField.toNormedField.{0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} (Prod.{u_1, u_1} E E)
        (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst))
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (@Prod.normedSpace.{0, u_1, u_1} Real E E
        (@NontriviallyNormedField.toNormedField.{0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1 inst_1))
    (Prod.{u_1, u_1} E E) (@Prod.normedAddCommGroup.{u_1, u_1} E E inst inst)
    (@Prod.normedSpace.{0, u_1, u_1} Real E E
      (@NontriviallyNormedField.toNormedField.{0} Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1 inst_1)
    (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
      (@One.toOfNat1.{0} (WithTop.{0} ENat)
        (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
    (fun (q : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E)) =>
      @SingularityLab.Geometry.phaseRead.{u_1, u_2, u_1} E inst inst_1 X inst_3 (Prod.{u_1, u_1} E E) e'
        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀)
        (@Prod.snd.{0, u_1} Real (Prod.{u_1, u_1} E E) q) (@Prod.fst.{0, u_1} Real (Prod.{u_1, u_1} E E) q))
    (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E) t₁ z₁)
@SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.continuousAt.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ t₁ : Real} {z₁ : Prod.{u_1, u_1} E E}
  (h :
    @SingularityLab.Geometry.LorentzSpacetimeC2.LocRep.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 S e₀ t₀ t₁ z₁),
  @ContinuousAt.{u_1, u_2} (Prod.{0, u_1} Real (Prod.{u_1, u_1} E E)) X
    (@instTopologicalSpaceProd.{0, u_1} Real (Prod.{u_1, u_1} E E)
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@instTopologicalSpaceProd.{u_1, u_1} E E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))))
    inst_3
    (fun (q : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E)) =>
      @SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ (@Prod.snd.{0, u_1} Real (Prod.{u_1, u_1} E E) q)
        (@Prod.fst.{0, u_1} Real (Prod.{u_1, u_1} E E) q))
    (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E) t₁ z₁)
@SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_transition.{u_1, u_2,
    u_3} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
  {P : Type u_3} {C : P → Real → X} {q : P} {t : Real} {I : Set.{0} Real}
  (hγ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 S (C q) I)
  (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t)
  {e e' :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he :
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
  (he' :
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
      e')
  (hte :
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
      (C q t))
  (hte' :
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
            e')))
      (C q t)),
  @Eq.{u_1 + 1} (Prod.{u_1, u_1} E E)
    (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_3} E inst inst_1 X inst_3 P e' C q t)
    (@Prod.mk.{u_1, u_1} E E
      (@OpenPartialHomeomorph.toFun'.{u_1, u_1} E E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@SingularityLab.Geometry.transition.{u_1, u_2} E inst X inst_3 e e')
        (@Prod.fst.{u_1, u_1} E E
          (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_3} E inst inst_1 X inst_3 P e C q t)))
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
          (@OpenPartialHomeomorph.toFun'.{u_1, u_1} E E
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            (@SingularityLab.Geometry.transition.{u_1, u_2} E inst X inst_3 e e'))
          (@Prod.fst.{u_1, u_1} E E
            (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_3} E inst inst_1 X inst_3 P e C q t)))
        (@Prod.snd.{u_1, u_1} E E
          (@SingularityLab.Geometry.phaseRead.{u_1, u_2, u_3} E inst inst_1 X inst_3 P e C q t))))
@SingularityLab.Geometry.LorentzSpacetimeC2.vel_eq_trD_deriv.{u_1,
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
  {t : Real} (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I t)
  {e :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  (he :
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
  (hte :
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
      (γ t)),
  @Eq.{u_1 + 1} E (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ t)
    (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
      (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
      (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
      (@SingularityLab.Geometry.trD.{u_1, u_2} E inst inst_1 X inst_3 e
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_3 inst_6 (γ t))
        (γ t))
      (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
        (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (fun (s : Real) =>
          @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            e (γ s))
        t))
@SingularityLab.Geometry.LorentzSpacetimeC2.famC_spec.{u_1,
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
  {e₀ :
    @OpenPartialHomeomorph.{u_2, u_1} X E inst_3
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))}
  {t₀ : Real} (z : Prod.{u_1, u_1} E E),
  And
    (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 S e₀ t₀ z)
      t₀)
    (And
      (@Eq.{u_2 + 1} X
        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 S e₀ t₀ z t₀)
        (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          inst_3
          (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
            (@UniformSpace.toTopologicalSpace.{u_1} E
              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
            e₀)
          (@Prod.fst.{u_1, u_1} E E z)))
      (And
        (@Eq.{u_1 + 1} E
          (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6
            (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z)
            t₀)
          (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
            (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
            (@SingularityLab.Geometry.trD.{u_1, u_2} E inst inst_1 X inst_3 e₀
              (@chartAt.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_3 inst_6
                (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  inst_3
                  (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                    (@UniformSpace.toTopologicalSpace.{u_1} E
                      (@PseudoMetricSpace.toUniformSpace.{u_1} E
                        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                    e₀)
                  (@Prod.fst.{u_1, u_1} E E z)))
              (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                inst_3
                (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  e₀)
                (@Prod.fst.{u_1, u_1} E E z)))
            (@Prod.snd.{u_1, u_1} E E z)))
        (And
          (@SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3
            inst_4 inst_5 inst_6 inst_7 S
            (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z)
            (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 S e₀ t₀ z))
          (∀ (γ' : Real → X) (J : Set.{0} Real),
            @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 S γ' J →
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) J t₀ →
                @Eq.{u_2 + 1} X (γ' t₀)
                    (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                      (@UniformSpace.toTopologicalSpace.{u_1} E
                        (@PseudoMetricSpace.toUniformSpace.{u_1} E
                          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                      inst_3
                      (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                        (@UniformSpace.toTopologicalSpace.{u_1} E
                          (@PseudoMetricSpace.toUniformSpace.{u_1} E
                            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                        e₀)
                      (@Prod.fst.{u_1, u_1} E E z)) →
                  @Eq.{u_1 + 1} E (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_6 γ' t₀)
                      (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (@ContinuousLinearMap.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                        (@ContinuousLinearMap.funLike.{0, 0, u_1, u_1} Real Real Real.semiring Real.semiring
                          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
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
                        (@SingularityLab.Geometry.trD.{u_1, u_2} E inst inst_1 X inst_3 e₀
                          (@chartAt.{u_1, u_2} E
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            X inst_3 inst_6
                            (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                              (@UniformSpace.toTopologicalSpace.{u_1} E
                                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                              inst_3
                              (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                                (@UniformSpace.toTopologicalSpace.{u_1} E
                                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                                e₀)
                              (@Prod.fst.{u_1, u_1} E E z)))
                          (@OpenPartialHomeomorph.toFun'.{u_1, u_2} E X
                            (@UniformSpace.toTopologicalSpace.{u_1} E
                              (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                            inst_3
                            (@OpenPartialHomeomorph.symm.{u_2, u_1} X E inst_3
                              (@UniformSpace.toTopologicalSpace.{u_1} E
                                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                              e₀)
                            (@Prod.fst.{u_1, u_1} E E z)))
                        (@Prod.snd.{u_1, u_1} E E z)) →
                    And
                      (@LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) J
                        (@SingularityLab.Geometry.LorentzSpacetimeC2.domC.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                          inst_4 inst_5 inst_6 inst_7 S e₀ t₀ z))
                      (@Set.EqOn.{0, u_2} Real X γ'
                        (@SingularityLab.Geometry.LorentzSpacetimeC2.famC.{u_1, u_2} E inst inst_1 inst_2 X inst_3
                          inst_4 inst_5 inst_6 inst_7 S e₀ t₀ z)
                        J)))))
@SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.shift.{u_1} : ∀ {E : Type u_1}
  [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {M : @SingularityLab.Geometry.LorentzMetricC2.{u_1} E inst inst_1} {t₀ ε : Real} {V : Set.{u_1} (Prod.{u_1, u_1} E E)}
  {Φ : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E) → Prod.{u_1, u_1} E E}
  (hΦ : @SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1 M t₀ ε V Φ) (t₁ : Real),
  @SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow.{u_1} E inst inst_1 M t₁ ε V
    fun (p : Prod.{0, u_1} Real (Prod.{u_1, u_1} E E)) =>
    Φ
      (@Prod.mk.{0, u_1} Real (Prod.{u_1, u_1} E E)
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@Prod.fst.{0, u_1} Real (Prod.{u_1, u_1} E E) p)
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₀ t₁))
        (@Prod.snd.{0, u_1} Real (Prod.{u_1, u_1} E E) p))
@SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.hasDerivAt_phase.{u_1} : ∀ {E : Type u_1}
  [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [@FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {M : @SingularityLab.Geometry.LorentzMetricC2.{u_1} E inst inst_1} {c : Real → E} {K : Set.{0} Real}
  (h : @SingularityLab.Geometry.LorentzMetricC2.IsGeodesic.{u_1} E inst inst_1 M c K) {t : Real}
  (ht : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K t),
  @HasDerivAt.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
    (Prod.{u_1, u_1} E E)
    (@Prod.instAddCommGroup.{u_1, u_1} E E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
    (@Prod.instModule.{0, u_1, u_1} Real E E
      (@DivisionSemiring.toSemiring.{0} Real
        (@Semifield.toDivisionSemiring.{0} Real
          (@Field.toSemifield.{0} Real
            (@NormedField.toField.{0} Real
              (@NontriviallyNormedField.toNormedField.{0} Real
                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
    (@instTopologicalSpaceProd.{u_1, u_1} E E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)))))
    (@Prod.continuousSMul.{0, u_1, u_1} Real E E
      (@UniformSpace.toTopologicalSpace.{0} Real
        (@PseudoMetricSpace.toUniformSpace.{0} Real
          (@SeminormedRing.toPseudoMetricSpace.{0} Real
            (@SeminormedCommRing.toSeminormedRing.{0} Real
              (@NormedCommRing.toSeminormedCommRing.{0} Real
                (@NormedField.toNormedCommRing.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      (@SemigroupAction.toSMul.{0, u_1} Real E
        (@Monoid.toSemigroup.{0} Real
          (@Semiring.toMonoid.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        (@MulAction.toSemigroupAction.{0, u_1} Real E
          (@Semiring.toMonoid.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
          (@DistribMulAction.toMulAction.{0, u_1} Real E
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@AddCommMonoid.toAddMonoid.{u_1} E
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
      (@SemigroupAction.toSMul.{0, u_1} Real E
        (@Monoid.toSemigroup.{0} Real
          (@Semiring.toMonoid.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        (@MulAction.toSemigroupAction.{0, u_1} Real E
          (@Semiring.toMonoid.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
          (@DistribMulAction.toMulAction.{0, u_1} Real E
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@AddCommMonoid.toAddMonoid.{u_1} E
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
      (@IsBoundedSMul.continuousSMul.{0, u_1} Real E Real.pseudoMetricSpace
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        Real.instZero
        (@NegZeroClass.toZero.{u_1} E
          (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
            (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
              (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
        (@SemigroupAction.toSMul.{0, u_1} Real E
          (@Monoid.toSemigroup.{0} Real
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@MulAction.toSemigroupAction.{0, u_1} Real E
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@DistribMulAction.toMulAction.{0, u_1} Real E
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@AddCommMonoid.toAddMonoid.{u_1} E
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
      (@IsBoundedSMul.continuousSMul.{0, u_1} Real E Real.pseudoMetricSpace
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))
        Real.instZero
        (@NegZeroClass.toZero.{u_1} E
          (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
            (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
              (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))))))
        (@SemigroupAction.toSMul.{0, u_1} Real E
          (@Monoid.toSemigroup.{0} Real
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@MulAction.toSemigroupAction.{0, u_1} Real E
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@DistribMulAction.toMulAction.{0, u_1} Real E
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@AddCommMonoid.toAddMonoid.{u_1} E
                (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))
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
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)))
    (fun (τ : Real) =>
      @Prod.mk.{u_1, u_1} E E (c τ)
        (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          c τ))
    (@SingularityLab.Geometry.LorentzMetricC2.geodesicField.{u_1} E inst inst_1 M
      (@Prod.mk.{u_1, u_1} E E (c t)
        (@deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
          (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          c t)))
    t
SingularityLab.Geometry.TwoChart.control_compactT : SingularityLab.Geometry.SG22Spec.ControlCompactT
SingularityLab.Geometry.TwoChart.control_compactN : SingularityLab.Geometry.SG22Spec.ControlCompactN
SingularityLab.Geometry.TwoChart.negative_chartBoundary : SingularityLab.Geometry.SG22Spec.NegativeChartBoundary
SingularityLab.Geometry.HalfSpace.negative_halfspace : SingularityLab.Geometry.SG22Spec.NegativeHalfspace
@SingularityLab.Geometry.TwoChart.family_ident : ∀ {γ : Real → SingularityLab.Geometry.TwoChart.Carrier} {L R : Real}
  {V : Set.{0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)}
  {C :
    Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4 →
      Real → SingularityLab.Geometry.TwoChart.Carrier}
  (hF :
    @SingularityLab.Geometry.SG22Spec.FamilyProps.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instT2SpaceCarrier
      SingularityLab.Geometry.TwoChart.instSecondCountableTopologyCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      SingularityLab.Geometry.TwoChart.instHasGroupoidE4CarrierContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.TwoChart.S γ (@Set.univ.{0} Real)
      (@Neg.neg.{0} Real Real.instNeg
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
      (@OfNat.ofNat.{0} Real (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L R V C)
  {fam : Real → Real → SingularityLab.Geometry.TwoChart.Carrier}
  (hfam :
    ∀ (s : Real),
      @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
        SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        SingularityLab.Geometry.TwoChart.instT2SpaceCarrier
        SingularityLab.Geometry.TwoChart.instSecondCountableTopologyCarrier
        SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
        SingularityLab.Geometry.TwoChart.instHasGroupoidE4CarrierContDiffGroupoidSomeENatTopRealModelWithCornersSelf
        SingularityLab.Geometry.TwoChart.S (fam s) (@Set.univ.{0} Real))
  {zf : Real → Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4}
  (hzf :
    @Continuous.{0, 0} Real (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      zf)
  (hzf0 :
    @Eq.{1} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (zf (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
        SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier γ
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
  (hsrc :
    ∀ (s : Real),
      @Membership.mem.{0, 0} SingularityLab.Geometry.TwoChart.Carrier (Set.{0} SingularityLab.Geometry.TwoChart.Carrier)
        (@Set.instMembership.{0} SingularityLab.Geometry.TwoChart.Carrier)
        (@PartialEquiv.source.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          (@PartialHomeomorph.toPartialEquiv.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
            SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
              SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@chartAt.{0, 0} SingularityLab.Geometry.TwoChart.E4
                (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  @UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
                SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
                (γ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))))
        (fam s (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
  (hrd :
    ∀ (s : Real),
      @Eq.{1} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
          SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier Real
          (@chartAt.{0, 0} SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
            SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
            (γ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
          fam s (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (zf s)),
  @Exists.{1} Real fun (δ : Real) =>
    And (@GT.gt.{0} Real Real.instLT δ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (∀ (s : Real),
        @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
            (@Set.Ioo.{0} Real Real.instPreorder (@Neg.neg.{0} Real Real.instNeg δ) δ) s →
          And
            (@Membership.mem.{0, 0}
              (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
              (Set.{0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
              (@Set.instMembership.{0}
                (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
              V (zf s))
            (∀ (t : Real),
              @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                  (@Set.Ioo.{0} Real Real.instPreorder L R) t →
                @Eq.{1} SingularityLab.Geometry.TwoChart.Carrier (C (zf s) t) (fam s t)))
@SingularityLab.Geometry.TwoChart.read_deriv : ∀ {γ : Real → SingularityLab.Geometry.TwoChart.Carrier} {L R : Real}
  {V : Set.{0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)}
  {C :
    Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4 →
      Real → SingularityLab.Geometry.TwoChart.Carrier}
  (hVP :
    @SingularityLab.Geometry.SG22Spec.VariationProps.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instT2SpaceCarrier
      SingularityLab.Geometry.TwoChart.instSecondCountableTopologyCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      SingularityLab.Geometry.TwoChart.instHasGroupoidE4CarrierContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.TwoChart.S γ (@Set.univ.{0} Real)
      (@Neg.neg.{0} Real Real.instNeg
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
            (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
              (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
      (@OfNat.ofNat.{0} Real (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) L R V C)
  {fam : Real → Real → SingularityLab.Geometry.TwoChart.Carrier}
  {zf : Real → Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4}
  (hzfC :
    @ContDiff.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
      Real.normedAddCommGroup
      (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@Prod.normedAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)
        (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
      (@Prod.normedSpace.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@NontriviallyNormedField.toNormedField.{0} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.TwoChart.E4
          (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.TwoChart.E4
          (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
        (@Pi.normedSpace.{0, 0, 0} Real
          (@NontriviallyNormedField.toNormedField.{0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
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
        (@Pi.normedSpace.{0, 0, 0} Real
          (@NontriviallyNormedField.toNormedField.{0} Real
            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))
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
      (@OfNat.ofNat.{0} (WithTop.{0} ENat) (nat_lit 1)
        (@One.toOfNat1.{0} (WithTop.{0} ENat)
          (@WithTop.one.{0} ENat (@AddMonoidWithOne.toOne.{0} ENat instAddMonoidWithOneENat))))
      zf)
  (hzf0 :
    @Eq.{1} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (zf (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
        SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier γ
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
  {δ : Real}
  (hδ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) δ)
  (hfamC :
    ∀ (s : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
          (@Set.Ioo.{0} Real Real.instPreorder (@Neg.neg.{0} Real Real.instNeg δ) δ) s →
        And
          (@Membership.mem.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Set.{0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
            (@Set.instMembership.{0}
              (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
            V (zf s))
          (∀ (t : Real),
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@Set.Ioo.{0} Real Real.instPreorder L R) t →
              @Eq.{1} SingularityLab.Geometry.TwoChart.Carrier (C (zf s) t) (fam s t)))
  {e :
    @OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))}
  (he :
    @Membership.mem.{0, 0}
      (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (Set.{0}
        (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      (@Set.instMembership.{0}
        (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      (@atlas.{0, 0} SingularityLab.Geometry.TwoChart.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier)
      e)
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Ioo.{0} Real Real.instPreorder L R)
      t)
  (hte :
    @Membership.mem.{0, 0} SingularityLab.Geometry.TwoChart.Carrier (Set.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@Set.instMembership.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@PartialEquiv.source.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        (@PartialHomeomorph.toPartialEquiv.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
            SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            e)))
      (γ t))
  {D : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4}
  (hD :
    @HasDerivAt.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
        (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
      (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@DivisionSemiring.toSemiring.{0} Real
          (@Semifield.toDivisionSemiring.{0} Real
            (@Field.toSemifield.{0} Real
              (@NormedField.toField.{0} Real
                (@NontriviallyNormedField.toNormedField.{0} Real
                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
        (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
        (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
        (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          Real.instAddCommMonoid
          (@Semiring.toModule.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          Real.instAddCommMonoid
          (@Semiring.toModule.{0} Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
      (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (@Prod.continuousSMul.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@UniformSpace.toTopologicalSpace.{0} Real
          (@PseudoMetricSpace.toUniformSpace.{0} Real
            (@SeminormedRing.toPseudoMetricSpace.{0} Real
              (@SeminormedCommRing.toSeminormedRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real
                  (@NormedField.toNormedCommRing.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@SemigroupAction.toSMul.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
          (@Monoid.toSemigroup.{0} Real
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@MulAction.toSemigroupAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@DistribMulAction.toMulAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.TwoChart.E4
                (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.instAddCommMonoid))
              (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
                (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real
                  Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  Real.instAddCommMonoid
                  (@Semiring.toModule.{0} Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                Real.denselyNormedField))))))))))))
        (@SemigroupAction.toSMul.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
          (@Monoid.toSemigroup.{0} Real
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@MulAction.toSemigroupAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
            (@Semiring.toMonoid.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
            (@DistribMulAction.toMulAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
              (@Semiring.toMonoid.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
              (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.TwoChart.E4
                (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.instAddCommMonoid))
              (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.TwoChart.E4
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
                (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real
                  Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                  Real.instAddCommMonoid
                  (@Semiring.toModule.{0} Real
                    (@DivisionSemiring.toSemiring.{0} Real
                      (@Semifield.toDivisionSemiring.{0} Real
                        (@Field.toSemifield.{0} Real
                          (@NormedField.toField.{0} Real
                            (@NontriviallyNormedField.toNormedField.{0} Real
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                Real.denselyNormedField))))))))))))
        (@instContinuousSMulForall.{0, 0, 0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real
              (@SeminormedRing.toPseudoMetricSpace.{0} Real
                (@SeminormedCommRing.toSeminormedRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real
                    (@NormedField.toNormedCommRing.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @SemigroupAction.toSMul.{0, 0} Real
              ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Monoid.toSemigroup.{0} Real
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              (@MulAction.toSemigroupAction.{0, 0} Real
                ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    @DistribMulAction.toMulAction.{0, 0} Real
                      ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                      (@Semiring.toMonoid.{0} Real
                        (@DivisionSemiring.toSemiring.{0} Real
                          (@Semifield.toDivisionSemiring.{0} Real
                            (@Field.toSemifield.{0} Real
                              (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0} Real
                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                      ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          @AddCommMonoid.toAddMonoid.{0}
                            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                Real.instAddCommMonoid)
                              i))
                        i)
                      ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          @Module.toDistribMulAction.{0, 0} Real
                            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                            (@DivisionSemiring.toSemiring.{0} Real
                              (@Semifield.toDivisionSemiring.{0} Real
                                (@Field.toSemifield.{0} Real
                                  (@NormedField.toField.{0} Real
                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                        Real.denselyNormedField))))))
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                Real.instAddCommMonoid)
                              i)
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                @Semiring.toModule.{0} Real
                                  (@DivisionSemiring.toSemiring.{0} Real
                                    (@Semifield.toDivisionSemiring.{0} Real
                                      (@Field.toSemifield.{0} Real
                                        (@NormedField.toField.{0} Real
                                          (@NontriviallyNormedField.toNormedField.{0} Real
                                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                              Real.denselyNormedField)))))))
                              i))
                        i))
                  i)))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @IsModuleTopology.toContinuousSMul.{0, 0} Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real Real.instAdd (@instSMulOfMul.{0} Real Real.instMul)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@IsTopologicalSemiring.toIsModuleTopology.{0} Real Real.semiring
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@IsTopologicalRing.toIsTopologicalSemiring.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                    (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                instIsTopologicalRingReal)))
        (@instContinuousSMulForall.{0, 0, 0} Real
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real
              (@SeminormedRing.toPseudoMetricSpace.{0} Real
                (@SeminormedCommRing.toSeminormedRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real
                    (@NormedField.toNormedCommRing.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @SemigroupAction.toSMul.{0, 0} Real
              ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
              (@Monoid.toSemigroup.{0} Real
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
              (@MulAction.toSemigroupAction.{0, 0} Real
                ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                (@Semiring.toMonoid.{0} Real
                  (@DivisionSemiring.toSemiring.{0} Real
                    (@Semifield.toDivisionSemiring.{0} Real
                      (@Field.toSemifield.{0} Real
                        (@NormedField.toField.{0} Real
                          (@NontriviallyNormedField.toNormedField.{0} Real
                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    @DistribMulAction.toMulAction.{0, 0} Real
                      ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                      (@Semiring.toMonoid.{0} Real
                        (@DivisionSemiring.toSemiring.{0} Real
                          (@Semifield.toDivisionSemiring.{0} Real
                            (@Field.toSemifield.{0} Real
                              (@NormedField.toField.{0} Real
                                (@NontriviallyNormedField.toNormedField.{0} Real
                                  (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))
                      ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          @AddCommMonoid.toAddMonoid.{0}
                            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                Real.instAddCommMonoid)
                              i))
                        i)
                      ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          @Module.toDistribMulAction.{0, 0} Real
                            ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                            (@DivisionSemiring.toSemiring.{0} Real
                              (@Semifield.toDivisionSemiring.{0} Real
                                (@Field.toSemifield.{0} Real
                                  (@NormedField.toField.{0} Real
                                    (@NontriviallyNormedField.toNormedField.{0} Real
                                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                        Real.denselyNormedField))))))
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                Real.instAddCommMonoid)
                              i)
                            ((fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                                @Semiring.toModule.{0} Real
                                  (@DivisionSemiring.toSemiring.{0} Real
                                    (@Semifield.toDivisionSemiring.{0} Real
                                      (@Field.toSemifield.{0} Real
                                        (@NormedField.toField.{0} Real
                                          (@NontriviallyNormedField.toNormedField.{0} Real
                                            (@DenselyNormedField.toNontriviallyNormedField.{0} Real
                                              Real.denselyNormedField)))))))
                              i))
                        i))
                  i)))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @IsModuleTopology.toContinuousSMul.{0, 0} Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            Real Real.instAdd (@instSMulOfMul.{0} Real Real.instMul)
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@IsTopologicalSemiring.toIsModuleTopology.{0} Real Real.semiring
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@IsTopologicalRing.toIsTopologicalSemiring.{0} Real
                (@UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real
                  (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
                    (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))
                instIsTopologicalRingReal))))
      (fun (s : Real) =>
        @SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
          SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier Real e
          fam s t)
      D (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Eq.{1} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
    (@DFunLike.coe.{1, 1, 1}
      (@ContinuousLinearMap.{0, 0, 0, 0} Real Real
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
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (fun (x : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
        Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real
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
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))
      (@fderiv.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (fun (q : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
          @SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) e C q t)
        (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
          SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier γ
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
      (@deriv.{0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        zf (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
    D
@SingularityLab.Geometry.TwoChart.eqOn_of_phaseRead : ∀ {σ₁ σ₂ : Real → SingularityLab.Geometry.TwoChart.Carrier}
  {K₁ K₂ : Set.{0} Real}
  (h₁ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instT2SpaceCarrier
      SingularityLab.Geometry.TwoChart.instSecondCountableTopologyCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      SingularityLab.Geometry.TwoChart.instHasGroupoidE4CarrierContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.TwoChart.S σ₁ K₁)
  (h₂ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
      SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      SingularityLab.Geometry.TwoChart.instT2SpaceCarrier
      SingularityLab.Geometry.TwoChart.instSecondCountableTopologyCarrier
      SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier
      SingularityLab.Geometry.TwoChart.instHasGroupoidE4CarrierContDiffGroupoidSomeENatTopRealModelWithCornersSelf
      SingularityLab.Geometry.TwoChart.S σ₂ K₂)
  {t : Real} (ht₁ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K₁ t)
  (ht₂ : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K₂ t)
  {e :
    @OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
      SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
      (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
        @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))}
  (he :
    @Membership.mem.{0, 0}
      (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
      (Set.{0}
        (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      (@Set.instMembership.{0}
        (@OpenPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
          SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
      (@atlas.{0, 0} SingularityLab.Geometry.TwoChart.E4
        (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
          @UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
        SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier)
      e)
  (hs₁ :
    @Membership.mem.{0, 0} SingularityLab.Geometry.TwoChart.Carrier (Set.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@Set.instMembership.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@PartialEquiv.source.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        (@PartialHomeomorph.toPartialEquiv.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
            SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            e)))
      (σ₁ t))
  (hs₂ :
    @Membership.mem.{0, 0} SingularityLab.Geometry.TwoChart.Carrier (Set.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@Set.instMembership.{0} SingularityLab.Geometry.TwoChart.Carrier)
      (@PartialEquiv.source.{0, 0} SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.E4
        (@PartialHomeomorph.toPartialEquiv.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@OpenPartialHomeomorph.toPartialHomeomorph.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
            SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            e)))
      (σ₂ t))
  (hr :
    @Eq.{1} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@Prod.mk.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          e (σ₁ t))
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
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (fun (τ : Real) =>
            @OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
              SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              e (σ₁ τ))
          t))
      (@Prod.mk.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
        (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
          SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          e (σ₂ t))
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
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (fun (τ : Real) =>
            @OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.TwoChart.Carrier
              SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
              (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              e (σ₂ τ))
          t))),
  @Set.EqOn.{0, 0} Real SingularityLab.Geometry.TwoChart.Carrier σ₁ σ₂
    (@Inter.inter.{0} (Set.{0} Real) (@Set.instInter.{0} Real) K₁ K₂)
@SingularityLab.Geometry.TwoChart.fderiv_endPhase : ∀ {γ : ⋯} {L R : ⋯} {V : ⋯} {C : ⋯} (hF : ⋯) {ea eb : ⋯} (hea : ⋯)
  (heb : ⋯) {a' b' : ⋯} (ha : ⋯) (hb : ⋯) (hsa : ⋯) (hsb : ⋯) (h : ⋯),
  @Eq.{1}
    (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
    (@DFunLike.coe.{1, 1, 1}
      (@ContinuousLinearMap.{0, 0, 0, 0} Real Real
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
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
        (@instTopologicalSpaceProd.{0, 0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
          (@Prod.instAddCommGroup.{0, 0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@Prod.instModule.{0, 0, 0} Real
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))))
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (fun (x : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
        Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
      (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real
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
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
        (@instTopologicalSpaceProd.{0, 0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
        (@AddCommGroup.toAddCommMonoid.{0}
          (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
          (@Prod.instAddCommGroup.{0, 0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@Prod.instModule.{0, 0, 0} Real
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))))
      (@fderiv.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
          (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
        (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
          (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            Real.instAddCommMonoid
            (@Semiring.toModule.{0} Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
        (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
        (Prod.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4))
        (@Prod.instAddCommGroup.{0, 0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
        (@Prod.instModule.{0, 0, 0} Real
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@DivisionSemiring.toSemiring.{0} Real
            (@Semifield.toDivisionSemiring.{0} Real
              (@Field.toSemifield.{0} Real
                (@NormedField.toField.{0} Real
                  (@NontriviallyNormedField.toNormedField.{0} Real
                    (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instAddCommMonoid.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))
        (@instTopologicalSpaceProd.{0, 0}
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))))
        (fun (z : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
          @Prod.mk.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
              (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) ea C z a')
            (@SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
              (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) eb C z b'))
        (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
          SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier γ
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
      h)
    (@Prod.mk.{0, 0} (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
      (@DFunLike.coe.{1, 1, 1}
        (@ContinuousLinearMap.{0, 0, 0, 0} Real Real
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
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@AddCommGroup.toAddCommMonoid.{0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@AddCommGroup.toAddCommMonoid.{0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))
        (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (fun (x : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
          Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
        (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real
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
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@AddCommGroup.toAddCommMonoid.{0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (@AddCommGroup.toAddCommMonoid.{0}
            (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
            (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
              (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))))
        (@fderiv.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@Prod.instAddCommGroup.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup)
            (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommGroup))
          (@Prod.instModule.{0, 0, 0} Real SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@DivisionSemiring.toSemiring.{0} Real
              (@Semifield.toDivisionSemiring.{0} Real
                (@Field.toSemifield.{0} Real
                  (@NormedField.toField.{0} Real
                    (@NontriviallyNormedField.toNormedField.{0} Real
                      (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.addCommMonoid.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instAddCommMonoid)
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))))
            (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@DivisionSemiring.toSemiring.{0} Real
                (@Semifield.toDivisionSemiring.{0} Real
                  (@Field.toSemifield.{0} Real
                    (@NormedField.toField.{0} Real
                      (@NontriviallyNormedField.toNormedField.{0} Real
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
              Real.instAddCommMonoid
              (@Semiring.toModule.{0} Real
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
              @UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          (fun (q : Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) =>
            @SingularityLab.Geometry.phaseRead.{0, 0, 0} SingularityLab.Geometry.TwoChart.E4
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
              (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4) ea C q a')
          (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
            SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier γ
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
        h)
      (@DFunLike.coe.{1, 1, 1}
        (@ContinuousLinearMap.{0, 0, 0, 0} Real Real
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
          (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
          (@instTopologicalSpaceProd.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4
            (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) ⋯ ⋯) ⋯)
          ⋯ ⋯ ⋯ ⋯ ⋯ ⋯)
        ⋯ ⋯ ⋯ ⋯ ⋯))
SingularityLab.Geometry.TwoChart.Bint_neg_two : @LT.lt.{0} Real Real.instLT
  (SingularityLab.Geometry.TwoChart.Bint
    (@Neg.neg.{0} Real Real.instNeg
      (@OfNat.ofNat.{0} Real (nat_lit 2)
        (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
  (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
SingularityLab.Geometry.TwoChart.z0_gamma : @Eq.{1}
  (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
  (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
    SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
    SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier SingularityLab.Geometry.TwoChart.gamma
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (@Prod.mk.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.StrictC2.E4
    (@OfNat.ofNat.{0} SingularityLab.Geometry.TwoChart.E4 (nat_lit 0)
      (@Zero.toOfNat0.{0} SingularityLab.Geometry.TwoChart.E4
        (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero)))
    (SingularityLab.Geometry.StrictC2.ev
      (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 0)
        (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0)))))
SingularityLab.Geometry.TwoChart.z0_gammaN : @Eq.{1}
  (Prod.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.TwoChart.E4)
  (@SingularityLab.Geometry.SG22Spec.z0.{0, 0} SingularityLab.Geometry.TwoChart.E4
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
    SingularityLab.Geometry.TwoChart.Carrier SingularityLab.Geometry.TwoChart.instTopologicalSpaceCarrier
    SingularityLab.Geometry.TwoChart.instChartedSpaceE4Carrier SingularityLab.Geometry.TwoChart.gammaN
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (@Prod.mk.{0, 0} SingularityLab.Geometry.TwoChart.E4 SingularityLab.Geometry.StrictC2.E4
    (@OfNat.ofNat.{0} SingularityLab.Geometry.TwoChart.E4 (nat_lit 0)
      (@Zero.toOfNat0.{0} SingularityLab.Geometry.TwoChart.E4
        (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero)))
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
            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2))))))
@SingularityLab.Geometry.HalfSpace.chart_of_geodesic : ∀ {s : Real} {σ : Real → SingularityLab.Geometry.HalfSpace.HX}
  {K : Set.{0} Real}
  (hσ :
    @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{0, 0} SingularityLab.Geometry.HalfSpace.E4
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
      SingularityLab.Geometry.HalfSpace.SH σ K)
  (h0 :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hσ0 :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.HX
      (σ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (SingularityLab.Geometry.HalfSpace.gammaH
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))
  (hv :
    @Eq.{1} SingularityLab.Geometry.HalfSpace.E4
      (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.HalfSpace.E4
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
        SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX σ
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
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
          s
          (SingularityLab.Geometry.StrictC2.ev
            (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
              (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1)))))))
  (t : Real),
  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) K t →
    And
      (@Eq.{1} SingularityLab.Geometry.HalfSpace.E4
        (@OpenPartialHomeomorph.toFun'.{0, 0} SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.E4
          SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
          (@Pi.topologicalSpace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
            @UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          SingularityLab.Geometry.HalfSpace.chart (σ t))
        (@HSMul.hSMul.{0, 0, 0} Real SingularityLab.Geometry.StrictC2.E4 SingularityLab.Geometry.StrictC2.E4
          (@instHSMul.{0, 0} Real SingularityLab.Geometry.StrictC2.E4
            (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real Real
              (@instSMulOfMul.{0} Real Real.instMul)))
          t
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
                (@Function.hasSMul.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) Real
                  Real (@instSMulOfMul.{0} Real Real.instMul)))
              s
              (SingularityLab.Geometry.StrictC2.ev
                (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (nat_lit 1)
                  (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                    (nat_lit 1))))))))
      (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) s t)
        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))
SingularityLab.Geometry.HalfSpace.flat_Γ : ∀ (e : ⋯),
  @Eq.{1}
    ((x : SingularityLab.Geometry.HalfSpace.E4) →
      @ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
        SingularityLab.Geometry.HalfSpace.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)))
        (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))))
        (@ContinuousLinearMap.topologicalSpace.{0, 0, 0, 0} Real Real Real.normedField Real.normedField
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.E4
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup))))
        (@ContinuousLinearMap.addCommMonoid.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@IsTopologicalAddGroup.toContinuousAdd.{0} SingularityLab.Geometry.HalfSpace.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (@AddCommGroup.toAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))
            (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
        (@ContinuousLinearMap.module.{0, 0, 0, 0, 0} Real Real Real Real.semiring Real.semiring Real.semiring
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@smulCommClass_self.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.instCommMonoid
            (@DistribMulAction.toMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
              (@CommMonoid.toMonoid.{0} Real Real.instCommMonoid)
              (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))
              (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.semiring
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))
                (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))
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
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))))))
          (@UniformContinuousConstSMul.instContinuousConstSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup))))
            (@SMulZeroClass.toSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
              (@AddZero.toZero.{0} SingularityLab.Geometry.HalfSpace.E4
                (@AddZeroClass.toAddZero.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup)))))))
              (@DistribSMul.toSMulZeroClass.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup)))))
                (@DistribMulAction.toDistribSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                  (@Semiring.toMonoid.{0} Real Real.semiring)
                  (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))))
                  (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.semiring
                    (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup)))
                    (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                          Real.normedAddCommGroup))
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
                          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))))))
            (@IsBoundedSMul.toUniformContinuousConstSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
              Real.pseudoMetricSpace
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))
              Real.instZero
              (@NegZeroClass.toZero.{0} SingularityLab.Geometry.HalfSpace.E4
                (@SubNegZeroMonoid.toNegZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@SubtractionMonoid.toSubNegZeroMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@SubtractionCommMonoid.toSubtractionMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommGroup.toDivisionAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup)))))))
              (@SMulZeroClass.toSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                (@AddZero.toZero.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@AddZeroClass.toAddZero.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                            (@Pi.normedAddCommGroup.{0, 0}
                              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                              Real.normedAddCommGroup)))))))
                (@DistribSMul.toSMulZeroClass.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                  (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup)))))
                  (@DistribMulAction.toDistribSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                    (@Semiring.toMonoid.{0} Real Real.semiring)
                    (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup))))
                    (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.semiring
                      (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup)))
                      (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup))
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
                            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))))))
              (@NormedSpace.toIsBoundedSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup))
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
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))))
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          (@IsTopologicalAddGroup.toContinuousAdd.{0} SingularityLab.Geometry.HalfSpace.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (@AddCommGroup.toAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))
            (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup))))))
    (@SingularityLab.Geometry.LorentzMetricC2.Γ.{0} SingularityLab.Geometry.HalfSpace.E4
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
      (SingularityLab.Geometry.HalfSpace.flat e))
    fun (x : ⋯) =>
    @OfNat.ofNat.{0}
      (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
        (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
        SingularityLab.Geometry.HalfSpace.E4
        (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
          (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup)))
        (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
                (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))))
        (@ContinuousLinearMap.topologicalSpace.{0, 0, 0, 0} Real Real Real.normedField Real.normedField
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4 SingularityLab.Geometry.HalfSpace.E4
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup))))
        (@ContinuousLinearMap.addCommMonoid.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
          (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@IsTopologicalAddGroup.toContinuousAdd.{0} SingularityLab.Geometry.HalfSpace.E4
            (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))))
            (@AddCommGroup.toAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))
            (@SeminormedAddCommGroup.toIsTopologicalAddGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)))))
        (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
            (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
              (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
              fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
        (@ContinuousLinearMap.module.{0, 0, 0, 0, 0} Real Real Real Real.semiring Real.semiring Real.semiring
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          SingularityLab.Geometry.HalfSpace.E4
          (@UniformSpace.toTopologicalSpace.{0} SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))))
          (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
            (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                Real.normedAddCommGroup)))
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
              (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.normedAddCommGroup))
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
          (@smulCommClass_self.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.instCommMonoid
            (@DistribMulAction.toMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
              (@CommMonoid.toMonoid.{0} Real Real.instCommMonoid)
              (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))))
              (@Module.toDistribMulAction.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.semiring
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))
                (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4 Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))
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
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))))))
          (@UniformContinuousConstSMul.instContinuousConstSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
            (@PseudoMetricSpace.toUniformSpace.{0} SingularityLab.Geometry.HalfSpace.E4
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{0} SingularityLab.Geometry.HalfSpace.E4
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup))))
            (@SMulZeroClass.toSMul.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
              (@AddZero.toZero.{0} SingularityLab.Geometry.HalfSpace.E4
                (@AddZeroClass.toAddZero.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                            fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                            Real.normedAddCommGroup)))))))
              (@DistribSMul.toSMulZeroClass.{0, 0} Real SingularityLab.Geometry.HalfSpace.E4
                (@AddMonoid.toAddZeroClass.{0} SingularityLab.Geometry.HalfSpace.E4
                  (@AddCommMonoid.toAddMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                    (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.HalfSpace.E4
                      (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.HalfSpace.E4
                        (@Pi.normedAddCommGroup.{0, 0}
                          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                          fun (i : Fin (@OfNat.ofNat.{0} Nat ⋯ ⋯)) => Real.normedAddCommGroup)))))
                ⋯))
            ⋯)
          ⋯ ⋯))
      ⋯ ⋯
SingularityLab.Geometry.HalfSpace.gammaH_isSpacetimeGeodesic : @SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic.{0,
      0}
  SingularityLab.Geometry.HalfSpace.E4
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
  SingularityLab.Geometry.HalfSpace.HX SingularityLab.Geometry.HalfSpace.instTopologicalSpaceHX
  SingularityLab.Geometry.HalfSpace.instT2SpaceHX SingularityLab.Geometry.HalfSpace.instSecondCountableTopologyHX
  SingularityLab.Geometry.HalfSpace.instChartedSpaceE4HX
  SingularityLab.Geometry.HalfSpace.instHasGroupoidE4HXContDiffGroupoidSomeENatTopRealModelWithCornersSelf
  SingularityLab.Geometry.HalfSpace.SH SingularityLab.Geometry.HalfSpace.gammaH (@Set.univ.{0} Real)
```

