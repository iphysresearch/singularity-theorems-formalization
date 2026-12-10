# SG-12 完整类型附录（自动生成自 `logs/sg12_run2/audit.log`）

审计结论行：

- `SG-ELISIONS: 127 public constants with ⋯ in the default print: 121 proof arguments only, 6 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 130 SingularityLab modules in the import closure, 4121 constants checked (3170 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace; prefix traversal visits 6`
- `SG-DEP PASS: SG-12 modules 174 constants across 4 modules; 12 core definitions free of the old trigger/conjugate predicates, HP conclusions and physics/causality/global hypotheses; 14 bridge results free of physics/causality/global hypotheses and HP conclusions; 50 positive controls (actual family, Jacobi realisation/uniqueness, area/θ identities, first caustic, general bridge in both controls)`
- `SG-AUDIT-LOCAL PASS: 23 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-12 新增 4 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.PointConeVariation`（50 项）

#### `SingularityLab.Geometry.LorentzSpacetime.coneSlice`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Fin 2 → ℝ × ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneArea`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataV_slice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  (SingularityLab.Geometry.LorentzSpacetime.dataV (chartAt E p) fun s =>
      (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s))) =
    fun s => SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_coneDir_single`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  HasDerivAt (fun s => SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s)) (f₀ j) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.null_l`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.perp_k`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0
```

#### `SingularityLab.Geometry.trD_coneDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {e : OpenPartialHomeomorph X E} {p : X} (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ),
  (SingularityLab.Geometry.trD (chartAt E p) e p) (SingularityLab.Geometry.coneDir k l₀ f₀ w) =
    SingularityLab.Geometry.coneDir ((SingularityLab.Geometry.trD (chartAt E p) e p) k)
      ((SingularityLab.Geometry.trD (chartAt E p) e p) l₀)
      (fun j => (SingularityLab.Geometry.trD (chartAt E p) e p) (f₀ j)) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataV.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (e₀ : OpenPartialHomeomorph X E) (z : ℝ → E × E) (s : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s =
    (SingularityLab.Geometry.trD e₀ (chartAt E (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s))
        (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s))
      (z s).2
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiff_slice_data`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  ContDiffOn ℝ (↑⊤) (fun s => (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s))) Set.univ
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_coneFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E},
  (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → k ≠ 0 → ∃ l₀ f₀, S.IsConeFrame p k l₀ f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneFamily.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (q : (Fin 2 → ℝ) × ℝ),
  S.coneFamily p k l₀ f₀ q = S.geodAt p (SingularityLab.Geometry.coneDir k l₀ f₀ q.1) q.2
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneFamily_chart_data`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {p : X},
      p ∈ e.source →
        ∀ (k l₀ : E) (f₀ : Fin 2 → E),
          (fun q =>
              S.geodAt
                (SingularityLab.Geometry.LorentzSpacetime.dataPP e
                  (fun w =>
                    (↑e p, (SingularityLab.Geometry.trD (chartAt E p) e p) (SingularityLab.Geometry.coneDir k l₀ f₀ w)))
                  q.1)
                (SingularityLab.Geometry.LorentzSpacetime.dataVP e
                  (fun w =>
                    (↑e p, (SingularityLab.Geometry.trD (chartAt E p) e p) (SingularityLab.Geometry.coneDir k l₀ f₀ w)))
                  q.1)
                q.2) =
            S.coneFamily p k l₀ f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.rec`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                        {p : X} →
                          {k l₀ : E} →
                            {f₀ : Fin 2 → E} →
                              {motive : S.IsConeFrame p k l₀ f₀ → Sort u} →
                                ((null_k : (((S.met p).g (↑(chartAt E p) p)) k) k = 0) →
                                    (null_l : (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0) →
                                      (cross : (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1) →
                                        (perp_k : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0) →
                                          (perp_l : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0) →
                                            (orthonormal :
                                                ∀ (i j : Fin 2),
                                                  (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) =
                                                    if i = j then 1 else 0) →
                                              motive ⋯) →
                                  (t : S.IsConeFrame p k l₀ f₀) → motive t
```

#### `SingularityLab.Geometry.coneDir.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (k l₀ : E) (f₀ : Fin 2 → E) (w : Fin 2 → ℝ),
  SingularityLab.Geometry.coneDir k l₀ f₀ w = k + ∑ j, w j • f₀ j + ((∑ j, w j ^ 2) / 2) • l₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.recOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                        {p : X} →
                          {k l₀ : E} →
                            {f₀ : Fin 2 → E} →
                              {motive : S.IsConeFrame p k l₀ f₀ → Sort u} →
                                (t : S.IsConeFrame p k l₀ f₀) →
                                  ((null_k : (((S.met p).g (↑(chartAt E p) p)) k) k = 0) →
                                      (null_l : (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0) →
                                        (cross : (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1) →
                                          (perp_k : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0) →
                                            (perp_l : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0) →
                                              (orthonormal :
                                                  ∀ (i j : Fin 2),
                                                    (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) =
                                                      if i = j then 1 else 0) →
                                                motive ⋯) →
                                    motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneJ_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  S.IsJacobiAlong (S.geodAt p k) (S.coneJ p k l₀ f₀ j) (S.geodDom p k) ∧
    S.coneJ p k l₀ f₀ j 0 = 0 ∧ S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j) 0 = f₀ j
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneJ.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  S.coneJ p k l₀ f₀ j = SingularityLab.Geometry.LorentzSpacetime.varField (S.coneSlice p k l₀ f₀ j)
```

#### `SingularityLab.Geometry.coneDir_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (k l₀ : E) (f₀ : Fin 2 → E), SingularityLab.Geometry.coneDir k l₀ f₀ 0 = k
```

#### `SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → Prop
```

#### `SingularityLab.Geometry.contDiff_coneDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (k l₀ : E) (f₀ : Fin 2 → E), ContDiff ℝ (↑⊤) (SingularityLab.Geometry.coneDir k l₀ f₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneSlice_goodPt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  ∀ t ∈ S.geodDom p k, S.GoodPt (fun x => p) (fun s => SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s)) (0, t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneFamily_goodPt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E),
  ∀ t ∈ S.geodDom p k, S.GoodPtP (fun x => p) (SingularityLab.Geometry.coneDir k l₀ f₀) (0, t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.slice_family_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  (fun q =>
      S.geodAt
        (SingularityLab.Geometry.LorentzSpacetime.dataP (chartAt E p)
          (fun s => (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s))) q.1)
        (SingularityLab.Geometry.LorentzSpacetime.dataV (chartAt E p)
          (fun s => (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s))) q.1)
        q.2) =
    S.coneSlice p k l₀ f₀ j
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.null_k`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → (((S.met p).g (↑(chartAt E p) p)) k) k = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataVP.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {P : Type u_3} (e₀ : OpenPartialHomeomorph X E) (z : P → E × E) (s : P),
  SingularityLab.Geometry.LorentzSpacetime.dataVP e₀ z s =
    (SingularityLab.Geometry.trD e₀ (chartAt E (SingularityLab.Geometry.LorentzSpacetime.dataPP e₀ z s))
        (SingularityLab.Geometry.LorentzSpacetime.dataPP e₀ z s))
      (z s).2
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataP_slice`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2),
  (SingularityLab.Geometry.LorentzSpacetime.dataP (chartAt E p) fun s =>
      (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s))) =
    fun x => p
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneSlice.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) (q : ℝ × ℝ),
  S.coneSlice p k l₀ f₀ j q = S.coneFamily p k l₀ f₀ (Pi.single j q.1, q.2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneSlice_curveDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} (j : Fin 2) {t : ℝ},
  t ∈ S.geodDom p k → SingularityLab.Geometry.CurveDiffAt (fun s => S.coneSlice p k l₀ f₀ j (s, t)) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.orthonormal`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → ∀ (i j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneTheta`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneGram`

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
                        X → E → E → (Fin 2 → E) → ℝ → Matrix (Fin 2) (Fin 2) ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingWith`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.varField.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (c : ℝ × ℝ → X) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.varField c t = SingularityLab.Geometry.vel (fun s => c (s, t)) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                        {p : X} →
                          {k l₀ : E} →
                            {f₀ : Fin 2 → E} →
                              {motive : S.IsConeFrame p k l₀ f₀ → Sort u} →
                                (t : S.IsConeFrame p k l₀ f₀) →
                                  ((null_k : (((S.met p).g (↑(chartAt E p) p)) k) k = 0) →
                                      (null_l : (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0) →
                                        (cross : (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1) →
                                          (perp_k : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0) →
                                            (perp_l : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0) →
                                              (orthonormal :
                                                  ∀ (i j : Fin 2),
                                                    (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) =
                                                      if i = j then 1 else 0) →
                                                motive ⋯) →
                                    motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneJ`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Fin 2 → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.mk`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
    (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0 →
      (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1 →
        (∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0) →
          (∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0) →
            (∀ (i j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) = if i = j then 1 else 0) →
              S.IsConeFrame p k l₀ f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneDir_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ (w : Fin 2 → ℝ),
      (((S.met p).g (↑(chartAt E p) p)) (SingularityLab.Geometry.coneDir k l₀ f₀ w))
          (SingularityLab.Geometry.coneDir k l₀ f₀ w) =
        0
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataPP_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (p : X) (k l₀ : E) (f₀ : Fin 2 → E),
  (SingularityLab.Geometry.LorentzSpacetime.dataPP (chartAt E p) fun w =>
      (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ w)) =
    fun x => p
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.perp_l`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataVP_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (p : X) (k l₀ : E) (f₀ : Fin 2 → E),
  (SingularityLab.Geometry.LorentzSpacetime.dataVP (chartAt E p) fun w =>
      (↑(chartAt E p) p, SingularityLab.Geometry.coneDir k l₀ f₀ w)) =
    SingularityLab.Geometry.coneDir k l₀ f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.eventually_cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.CCone p k → ∀ᶠ (w : Fin 2 → ℝ) in nhds 0, S.CCone p (SingularityLab.Geometry.coneDir k l₀ f₀ w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rep_coneJ_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E}
  {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {t : ℝ},
      t ∈ S.geodDom p k →
        S.geodAt p k t ∈ e.source →
          ∀ (j : Fin 2),
            SingularityLab.Geometry.rep e (S.geodAt p k) (S.coneJ p k l₀ f₀ j) t =
              deriv (fun s => ↑e (S.coneSlice p k l₀ f₀ j (s, t))) 0
```

#### `SingularityLab.Geometry.coneDir`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → E → E → (Fin 2 → E) → (Fin 2 → ℝ) → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneSlice_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) (t : ℝ),
  S.coneSlice p k l₀ f₀ j (0, t) = S.geodAt p k t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Prop
```

#### `SingularityLab.Geometry.coneDir_single`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (k l₀ : E) (f₀ : Fin 2 → E) (j : Fin 2) (s : ℝ),
  SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j s) = k + s • f₀ j + (s ^ 2 / 2) • l₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.cross`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneFamily`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → (Fin 2 → ℝ) × ℝ → X
```

### 模块 `SingularityLab.Geometry.PointConeArea`（39 项）

#### `SingularityLab.MatrixODE.HasMDerivAt.matrixContinuousAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {n : Type u_3} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → ContinuousAt A t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneGram_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k →
            S.coneGram p k l₀ f₀ t =
              (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t).transpose *
                S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_decomp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k →
            ∀ (j : Fin 2),
              S.coneJ p k l₀ f₀ j t =
                -S.gA (S.geodAt p k) l (S.coneJ p k l₀ f₀ j) t • SingularityLab.Geometry.vel (S.geodAt p k) t +
                  ∑ i, S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t i j • f i t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {c : ℝ},
      0 < c →
        ∀ {t : ℝ},
          t ∈ S.geodDom p (c • k) →
            0 < S.coneArea p k l₀ f₀ (c * t) → S.coneTheta p (c • k) (c⁻¹ • l₀) f₀ t = c * S.coneTheta p k l₀ f₀ (c * t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneGram_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X) {t : ℝ},
  t ∈ S.geodDom p k →
    S.geodAt p k t ∈ e.source →
      ∀ (i j : Fin 2),
        S.coneGram p k l₀ f₀ t i j =
          (((S.metric e he).g (↑e (S.geodAt p k t))) (deriv (fun s => ↑e (S.coneSlice p k l₀ f₀ i (s, t))) 0))
            (deriv (fun s => ↑e (S.coneSlice p k l₀ f₀ j (s, t))) 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k : E} {c : ℝ},
  0 < c → (S.AreaReconvergingDir p (c • k) ↔ S.AreaReconvergingDir p k)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ (j : Fin 2),
      S.gA (S.geodAt p k) (SingularityLab.Geometry.vel (S.geodAt p k)) (S.coneJ p k l₀ f₀ j) 0 = 0 ∧
        S.gA (S.geodAt p k) (SingularityLab.Geometry.vel (S.geodAt p k)) (S.covDA (S.geodAt p k) (S.coneJ p k l₀ f₀ j))
            0 =
          0
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA_geodAt_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E} (V W : ℝ → E),
  S.gA (S.geodAt p k) V W 0 = (((S.met p).g (↑(chartAt E p) p)) (V 0)) (W 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → ∀ {c : ℝ}, 0 < c → S.IsConeFrame p (c • k) (c⁻¹ • l₀) f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {c : ℝ}, 0 < c → (S.AreaReconvergingWith p (c • k) (c⁻¹ • l₀) f₀ ↔ S.AreaReconvergingWith p k l₀ f₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea_theta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {t : ℝ},
      t ∈ S.geodDom p k →
        0 < S.coneArea p k l₀ f₀ t → HasDerivAt (fun s => Real.log (S.coneArea p k l₀ f₀ s)) (S.coneTheta p k l₀ f₀ t) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.frameMatrix_orth`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {l₀' : E} {f₀' : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.IsConeFrame p k l₀' f₀' →
      ((Matrix.of fun i j => (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀' j)).transpose *
          Matrix.of fun i j => (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀' j)) =
        1
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneGram.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ) (i j : Fin 2),
  S.coneGram p k l₀ f₀ t i j = S.gA (S.geodAt p k) (S.coneJ p k l₀ f₀ i) (S.coneJ p k l₀ f₀ j) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_vertex_divergence`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∃ ε > 0, ∀ (t : ℝ), 0 < t → t < ε → t ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ t ∧ 0 < S.coneTheta p k l₀ f₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_frame_change`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {l₀' : E} {f₀' : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.IsConeFrame p k l₀' f₀' →
      ∀ {t : ℝ},
        t ∈ S.geodDom p k →
          ∀ (j : Fin 2),
            S.coneJ p k l₀' f₀' j t =
              ∑ i, (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀' j) • S.coneJ p k l₀ f₀ i t +
                (-(((S.met p).g (↑(chartAt E p) p)) l₀) (f₀' j) * t) • SingularityLab.Geometry.vel (S.geodAt p k) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.add_tangent`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∀ (c : ℝ),
          S.IsJacobiAlong γ (fun τ => J τ + (c * τ) • SingularityLab.Geometry.vel γ τ) I ∧
            ∀ t ∈ I,
              S.covDA γ (fun τ => J τ + (c * τ) • SingularityLab.Geometry.vel γ τ) t =
                S.covDA γ J t + c • SingularityLab.Geometry.vel γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff_forall`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k : E},
  (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
    k ≠ 0 →
      (S.AreaReconvergingDir p k ↔
        ∀ (l₀ : E) (f₀ : Fin 2 → E), S.IsConeFrame p k l₀ f₀ → S.AreaReconvergingWith p k l₀ f₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_frame_indep`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {l₀' : E} {f₀' : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.IsConeFrame p k l₀' f₀' → ∀ {t : ℝ}, t ∈ S.geodDom p k → S.coneTheta p k l₀' f₀' t = S.coneTheta p k l₀ f₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k →
            S.coneArea p k l₀ f₀ =ᶠ[nhds t] fun s => |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) s).det|
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneJ_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ},
  0 < c →
    ∀ {t : ℝ},
      t ∈ S.geodDom p (c • k) → ∀ (j : Fin 2), S.coneJ p (c • k) (c⁻¹ • l₀) f₀ j t = c⁻¹ • S.coneJ p k l₀ f₀ j (c * t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneMatA_div`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        (∀ (j : Fin 2), f j 0 = f₀ j) →
          Filter.Tendsto (fun t => t⁻¹ • S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) (nhdsWithin 0 (Set.Ioi 0))
            (nhds 1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_geodDom_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k : E) {c : ℝ},
  c ≠ 0 → ∀ (t : ℝ), t ∈ S.geodDom p (c • k) ↔ c * t ∈ S.geodDom p k
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneDir_single_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (k l₀ : E) (f₀ : Fin 2 → E) {c : ℝ},
  c ≠ 0 →
    ∀ (j : Fin 2) (s : ℝ),
      SingularityLab.Geometry.coneDir (c • k) (c⁻¹ • l₀) f₀ (Pi.single j s) =
        c • SingularityLab.Geometry.coneDir k l₀ f₀ (Pi.single j (c⁻¹ * s))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {l₀' : E} {f₀' : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.IsConeFrame p k l₀' f₀' → (S.AreaReconvergingWith p k l₀ f₀ ↔ S.AreaReconvergingWith p k l₀' f₀')
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.matrix_data`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ t ∈ S.geodDom p k,
          SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀))
            (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneArea.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ),
  S.coneArea p k l₀ f₀ t = √(S.coneGram p k l₀ f₀ t).det
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.continuousAt_coneArea`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → ∀ {t : ℝ}, t ∈ S.geodDom p k → ContinuousAt (S.coneArea p k l₀ f₀) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_eq_theta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k →
            0 < S.coneArea p k l₀ f₀ t →
              S.coneTheta p k l₀ f₀ t =
                SingularityLab.MatrixODE.theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
                  (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ (j : Fin 2) {t : ℝ},
      t ∈ S.geodDom p k → S.gA (S.geodAt p k) (SingularityLab.Geometry.vel (S.geodAt p k)) (S.coneJ p k l₀ f₀ j) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.point_source`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        (∀ (j : Fin 2), f j 0 = f₀ j) →
          S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) 0 = 0 ∧
            S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) 0 = 1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_abs_det`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k → S.coneArea p k l₀ f₀ t = |(S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t).det|
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        ∀ {t : ℝ},
          t ∈ S.geodDom p k →
            0 < S.coneArea p k l₀ f₀ t →
              HasDerivAt (fun s => Real.log (S.coneArea p k l₀ f₀ s))
                (SingularityLab.MatrixODE.theta (S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) t)
                  (S.jacobiMatA' (S.geodAt p k) f (S.coneJ p k l₀ f₀) t))
                t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_coneArea`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {t : ℝ},
      t ∈ S.geodDom p k →
        0 < S.coneArea p k l₀ f₀ t →
          HasDerivAt (S.coneArea p k l₀ f₀) (S.coneArea p k l₀ f₀ t * S.coneTheta p k l₀ f₀ t) t ∧
            S.coneTheta p k l₀ f₀ t = deriv (S.coneArea p k l₀ f₀) t / S.coneArea p k l₀ f₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_frameAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∃ l f, S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) ∧ l 0 = l₀ ∧ ∀ (j : Fin 2), f j 0 = f₀ j
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_mul_coneTheta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → Filter.Tendsto (fun t => t * S.coneTheta p k l₀ f₀ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_frame_indep`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {l₀' : E} {f₀' : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    S.IsConeFrame p k l₀' f₀' → ∀ {t : ℝ}, t ∈ S.geodDom p k → S.coneArea p k l₀' f₀' t = S.coneArea p k l₀ f₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneArea_div_sq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → Filter.Tendsto (fun t => S.coneArea p k l₀ f₀ t / t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneArea_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k l₀ : E} {f₀ : Fin 2 → E} {c : ℝ},
  0 < c →
    ∀ {t : ℝ}, t ∈ S.geodDom p (c • k) → S.coneArea p (c • k) (c⁻¹ • l₀) f₀ t = (c ^ 2)⁻¹ * S.coneArea p k l₀ f₀ (c * t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneTheta.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E) (f₀ : Fin 2 → E) (t : ℝ),
  S.coneTheta p k l₀ f₀ t = deriv (fun s => Real.log (S.coneArea p k l₀ f₀ s)) t
```

### 模块 `SingularityLab.Geometry.PointConeTrigger`（20 项）

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.IsChronological →
    S.RicciConvergence →
      S.CausalGeneric →
        S.HPTrappingConditionArea →
          ∃ G D,
            S.IsMaximalSpacetimeGeodesic G D ∧
              (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                ∃ T, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ IsGLB D T ∧ ∀ t ∈ D, T < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E},
  S.CCone p k → (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → S.IsReconvergingDir p k → S.AreaReconvergingDir p k
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {b : ℝ},
      b ∈ S.geodDom p k → 0 < b → (S.coneArea p k l₀ f₀ b = 0 ↔ S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
        (∀ (j : Fin 2), f j 0 = f₀ j) →
          ∀ {b : ℝ},
            b ∈ S.geodDom p k →
              0 < b →
                ((S.jacobiMatA (S.geodAt p k) f (S.coneJ p k l₀ f₀) b).det = 0 ↔
                  S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {k : E},
  S.CCone p k → (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → (S.AreaReconvergingDir p k ↔ S.IsReconvergingDir p k)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastAreaReconvergingCone_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X),
  S.IsPastAreaReconvergingCone p ↔ S.IsPastReconvergingCone p
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.IsChronological → S.RicciConvergence → S.CausalGeneric → S.HPTrappingConditionArea → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.isConeFrame_of_frameAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) → S.IsConeFrame p k (l 0) fun j => f j 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ →
    ∀ {t₀ : ℝ}, t₀ ∈ S.geodDom p k → 0 < t₀ → S.coneArea p k l₀ f₀ t₀ = 0 → S.AreaReconvergingWith p k l₀ f₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureAreaReconvergingCone_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X),
  S.IsFutureAreaReconvergingCone p ↔ S.IsFutureReconvergingCone p
```

#### `SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionAreaDual_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.HPTrappingConditionAreaDual ↔ S.HPTrappingConditionDual
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.gA_vel_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∀ {t₀ t : ℝ},
          t₀ ∈ I →
            t ∈ I →
              S.gA γ (SingularityLab.Geometry.vel γ) J t =
                S.gA γ (SingularityLab.Geometry.vel γ) J t₀ +
                  (t - t₀) * S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E},
  S.AreaReconvergingDir p k → S.IsReconvergingDir p k
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.IsChronological →
    S.RicciConvergence →
      S.CausalGeneric →
        S.HPTrappingConditionAreaDual →
          ∃ G D,
            S.IsMaximalSpacetimeGeodesic G D ∧
              (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                ∃ T, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ IsGLB D T ∧ ∀ t ∈ D, T < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E},
  S.IsConeFrame p k l₀ f₀ → k ≠ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionArea_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.HPTrappingConditionArea ↔ S.HPTrappingCondition
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneArea_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E} {f₀ : Fin 2 → E} (t : ℝ),
  0 ≤ S.coneArea p k l₀ f₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionAreaDual`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.IsChronological → S.RicciConvergence → S.CausalGeneric → S.HPTrappingConditionAreaDual → ¬S.IsCausallyComplete
```

### 模块 `SingularityLab.Geometry.ConeAreaControls`（39 项）

#### `SingularityLab.Geometry.PlaneWave.pw_geodAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.geodAt (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) =
  SingularityLab.Geometry.PlaneWave.gamN
```

#### `SingularityLab.Geometry.PlaneWave.pw_areaReconvergingDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.AreaReconvergingDir (SingularityLab.Geometry.PlaneWave.gamN 0)
  (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0)
```

#### `SingularityLab.Geometry.Minkowski.mink_mem_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), t ∈ SingularityLab.Geometry.minkowskiSpacetime.geodDom 0 (2 • SingularityLab.Geometry.Minkowski.kN)
```

#### `SingularityLab.Geometry.Minkowski.mink_isConeFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.IsConeFrame 0 SingularityLab.Geometry.Minkowski.kN
  (SingularityLab.Geometry.Minkowski.lN 0) fun i => SingularityLab.Geometry.Minkowski.frameN i 0
```

#### `SingularityLab.Geometry.Minkowski.mink_coneArea_reflect`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.IsConeFrame 0 SingularityLab.Geometry.Minkowski.kN
    (SingularityLab.Geometry.Minkowski.lN 0)
    ![SingularityLab.Geometry.Minkowski.frameN 1 0, SingularityLab.Geometry.Minkowski.frameN 0 0] ∧
  ∀ (t : ℝ),
    SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 SingularityLab.Geometry.Minkowski.kN
        (SingularityLab.Geometry.Minkowski.lN 0)
        ![SingularityLab.Geometry.Minkowski.frameN 1 0, SingularityLab.Geometry.Minkowski.frameN 0 0] t =
      t ^ 2
```

#### `SingularityLab.Geometry.Minkowski.mink_coneGram`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.coneGram 0 SingularityLab.Geometry.Minkowski.kN
      (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
    t ^ 2 • 1
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneJ_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.coneJ (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
    SingularityLab.Geometry.PlaneWave.scr =
  SingularityLab.Geometry.PlaneWave.sinJ
```

#### `SingularityLab.Geometry.Minkowski.mink_cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.CCone 0 SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.PlaneWave.pw_geodAt_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) =
    Set.univ ∧
  SingularityLab.Geometry.PlaneWave.pw.geodAt (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) =
    SingularityLab.Geometry.PlaneWave.gamN
```

#### `SingularityLab.Geometry.PlaneWave.pw_isConeFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsConeFrame (SingularityLab.Geometry.PlaneWave.gamN 0)
  (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
  SingularityLab.Geometry.PlaneWave.scr
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneArea`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.PlaneWave.pw.coneArea (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
      SingularityLab.Geometry.PlaneWave.scr t =
    Real.sin t ^ 2
```

#### `SingularityLab.Geometry.Minkowski.mink_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), t ∈ SingularityLab.Geometry.minkowskiSpacetime.geodDom 0 SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneArea_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {s : ℝ},
  0 < s →
    s ≤ 3 * Real.pi / 4 →
      0 <
        SingularityLab.Geometry.PlaneWave.pw.coneArea (SingularityLab.Geometry.PlaneWave.gamN 0)
          (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0)
          (SingularityLab.Geometry.Minkowski.ev 1) SingularityLab.Geometry.PlaneWave.scr s
```

#### `SingularityLab.Geometry.Minkowski.mink_rep`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.Minkowski.E4) (γ V : ℝ → SingularityLab.Geometry.Minkowski.E4) (s : ℝ),
  SingularityLab.Geometry.rep (chartAt SingularityLab.Geometry.Minkowski.E4 x) γ V s = V s
```

#### `SingularityLab.Geometry.Minkowski.mink_coneArea`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 SingularityLab.Geometry.Minkowski.kN
      (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
    t ^ 2
```

#### `SingularityLab.Geometry.Minkowski.mink_coneJ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (j : Fin 2) (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.coneJ 0 SingularityLab.Geometry.Minkowski.kN
      (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) j t =
    t • SingularityLab.Geometry.Minkowski.frameN j 0
```

#### `SingularityLab.Geometry.Minkowski.mink_coneArea_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 (2 • SingularityLab.Geometry.Minkowski.kN)
        (2⁻¹ • SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
      (2 ^ 2)⁻¹ *
        SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 SingularityLab.Geometry.Minkowski.kN
          (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) (2 * t) ∧
    SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 (2 • SingularityLab.Geometry.Minkowski.kN)
        (2⁻¹ • SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
      t ^ 2
```

#### `SingularityLab.Geometry.PlaneWave.pw_caustic_pi`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.coneArea (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
      SingularityLab.Geometry.PlaneWave.scr Real.pi =
    0 ∧
  SingularityLab.Geometry.PlaneWave.pw.IsConjugateAlong
    (SingularityLab.Geometry.PlaneWave.pw.geodAt (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0))
    (SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0))
    0 Real.pi
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneJ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (j : Fin 2),
  SingularityLab.Geometry.PlaneWave.pw.coneJ (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
      SingularityLab.Geometry.PlaneWave.scr j =
    SingularityLab.Geometry.PlaneWave.sinJ j
```

#### `SingularityLab.Geometry.Minkowski.mink_not_areaReconvergingDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬SingularityLab.Geometry.minkowskiSpacetime.AreaReconvergingDir 0 SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.Minkowski.mink_riemA`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (γ U V W : ℝ → SingularityLab.Geometry.Minkowski.E4) (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.riemA γ U V W t = 0
```

#### `SingularityLab.Geometry.PlaneWave.pw_frameAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsNullFrameAlong
  (SingularityLab.Geometry.PlaneWave.pw.geodAt (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0))
  SingularityLab.Geometry.PlaneWave.nL SingularityLab.Geometry.PlaneWave.nE
  (SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0))
```

#### `SingularityLab.Geometry.Minkowski.mink_geodAt_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.geodDom 0 SingularityLab.Geometry.Minkowski.kN = Set.univ ∧
  SingularityLab.Geometry.minkowskiSpacetime.geodAt 0 SingularityLab.Geometry.Minkowski.kN =
    SingularityLab.Geometry.Minkowski.nullline
```

#### `SingularityLab.Geometry.Minkowski.mink_coneTheta_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  0 < t →
    SingularityLab.Geometry.minkowskiSpacetime.coneTheta 0 (2 • SingularityLab.Geometry.Minkowski.kN)
          (2⁻¹ • SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
        2 *
          SingularityLab.Geometry.minkowskiSpacetime.coneTheta 0 SingularityLab.Geometry.Minkowski.kN
            (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) (2 * t) ∧
      SingularityLab.Geometry.minkowskiSpacetime.coneTheta 0 (2 • SingularityLab.Geometry.Minkowski.kN)
          (2⁻¹ • SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
        2 / t
```

#### `SingularityLab.Geometry.Minkowski.mink_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.vel SingularityLab.Geometry.Minkowski.nullline t = SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneTheta_three_pi_div_four`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.coneTheta (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
    SingularityLab.Geometry.PlaneWave.scr (3 * Real.pi / 4) <
  0
```

#### `SingularityLab.Geometry.Minkowski.mink_covDA`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (γ V : ℝ → SingularityLab.Geometry.Minkowski.E4) (t : ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.covDA γ V t = deriv V t
```

#### `SingularityLab.Geometry.Minkowski.mink_coneTheta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  0 < t →
    SingularityLab.Geometry.minkowskiSpacetime.coneTheta 0 SingularityLab.Geometry.Minkowski.kN
        (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) t =
      2 / t
```

#### `SingularityLab.Geometry.Minkowski.mink_not_isReconvergingDir`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬SingularityLab.Geometry.minkowskiSpacetime.IsReconvergingDir 0 SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.PlaneWave.pw_cone_scope`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsMaximalSpacetimeGeodesic
    (SingularityLab.Geometry.PlaneWave.pw.geodAt (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0))
    Set.univ ∧
  SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
        (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) =
      Set.univ ∧
    ¬SingularityLab.Geometry.PlaneWave.pw.CausalGeneric
```

#### `SingularityLab.Geometry.Minkowski.mink_g`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x y V W : SingularityLab.Geometry.Minkowski.E4),
  (((SingularityLab.Geometry.minkowskiSpacetime.met x).g y) V) W = (SingularityLab.Geometry.Minkowski.eta V) W
```

#### `SingularityLab.Geometry.Minkowski.mink_isGeodesic_nullline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.IsSpacetimeGeodesic SingularityLab.Geometry.Minkowski.nullline Set.univ
```

#### `SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsReconvergingDir (SingularityLab.Geometry.PlaneWave.gamN 0)
  (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0)
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneTheta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ},
  Real.sin t ≠ 0 →
    SingularityLab.Geometry.PlaneWave.pw.coneTheta (SingularityLab.Geometry.PlaneWave.gamN 0)
        (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
        SingularityLab.Geometry.PlaneWave.scr t =
      2 * Real.cos t / Real.sin t
```

#### `SingularityLab.Geometry.Minkowski.mink_isJacobi_lin`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (γ : ℝ → SingularityLab.Geometry.Minkowski.E4) (w : SingularityLab.Geometry.Minkowski.E4) (I : Set ℝ),
  SingularityLab.Geometry.minkowskiSpacetime.IsJacobiAlong γ (fun t => t • w) I
```

#### `SingularityLab.Geometry.Minkowski.mink_vertex_not_conjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.coneArea 0 SingularityLab.Geometry.Minkowski.kN
      (SingularityLab.Geometry.Minkowski.lN 0) (fun i => SingularityLab.Geometry.Minkowski.frameN i 0) 0 =
    0 ∧
  ∀ (b : ℝ),
    0 < b →
      ¬SingularityLab.Geometry.minkowskiSpacetime.IsConjugateAlong
          (SingularityLab.Geometry.minkowskiSpacetime.geodAt 0 SingularityLab.Geometry.Minkowski.kN)
          (SingularityLab.Geometry.minkowskiSpacetime.geodDom 0 SingularityLab.Geometry.Minkowski.kN) 0 b
```

#### `SingularityLab.Geometry.PlaneWave.pw_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  t ∈
    SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
      (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0)
```

#### `SingularityLab.Geometry.PlaneWave.pw_coneTheta_pi_div_four`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  0 <
  SingularityLab.Geometry.PlaneWave.pw.coneTheta (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) (SingularityLab.Geometry.Minkowski.ev 1)
    SingularityLab.Geometry.PlaneWave.scr (Real.pi / 4)
```

#### `SingularityLab.Geometry.PlaneWave.pw_geodDom`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.geodDom (SingularityLab.Geometry.PlaneWave.gamN 0)
    (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN 0) =
  Set.univ
```

## 2. 全库默认打印中的 `⋯` 逐项分类（127 个公开常量）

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

## 3. 审计日志尾段原文（`[dep-mod]`/`SG-DEP`/`SG-DEP-PRIVATE`；SG-12 全部 128 个声明的 `#print axioms`；SG-12 新定义的完整 `#print`；主桥、两方向、cone iff、area trigger、HP 根/见证、焦散 iff 与控制的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep-mod] SingularityLab.Geometry.PointConeVariation declares 55 constants
[dep-mod] SingularityLab.Geometry.PointConeArea declares 60 constants
[dep-mod] SingularityLab.Geometry.PointConeTrigger declares 20 constants
[dep-mod] SingularityLab.Geometry.ConeAreaControls declares 39 constants
SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace; prefix traversal visits 6
SG-DEP PASS: SG-12 modules 174 constants across 4 modules; 12 core definitions free of the old trigger/conjugate predicates, HP conclusions and physics/causality/global hypotheses; 14 bridge results free of physics/causality/global hypotheses and HP conclusions; 50 positive controls (actual family, Jacobi realisation/uniqueness, area/θ identities, first caustic, general bridge in both controls)
'SingularityLab.Geometry.coneDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.coneDir_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.coneDir_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.contDiff_coneDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.trD_coneDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.exists_coneFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneDir_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.eventually_cCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.dataPP_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.dataVP_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneFamily_goodPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.dataP_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.dataV_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.contDiff_slice_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.slice_family_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneSlice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneSlice_goodPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_coneDir_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneJ_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneSlice_curveDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.rep_coneJ_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneFamily_chart_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.HasMDerivAt.matrixContinuousAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.gA_geodAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_frameAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneGram_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_abs_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.matrix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.continuousAt_coneArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_eq_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_coneArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.point_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneMatA_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_coneArea_div_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.tendsto_mul_coneTheta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_vertex_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.add_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneJ_frame_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.frameMatrix_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_frame_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_frame_indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneGram_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.mem_geodDom_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneDir_single_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneJ_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneArea_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionAreaDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.coneArea_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.gA_vel_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.areaReconvergingWith_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isConeFrame_of_frameAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isFutureAreaReconvergingCone_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isPastAreaReconvergingCone_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionArea_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionAreaDual_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_geodAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_geodDom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_geodAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_frameAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_isConeFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneTheta_pi_div_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneTheta_three_pi_div_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_coneArea_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_caustic_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_areaReconvergingDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.PlaneWave.pw_cone_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_g' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_covDA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_riemA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_isJacobi_lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_isGeodesic_nullline' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_geodAt_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_isConeFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneTheta' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_cCone' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_not_areaReconvergingDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_not_isReconvergingDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_vertex_not_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_mem_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneArea_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneTheta_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.Minkowski.mink_coneArea_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.Geometry.coneDir.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → E → E → (Fin 2 → E) → (Fin 2 → ℝ) → E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] k l₀ f₀ w => k + ∑ j, w j • f₀ j + ((∑ j, w j ^ 2) / 2) • l₀
structure SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (k l₀ : E)
  (f₀ : Fin 2 → E) : Prop
number of parameters: 16
fields:
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.null_k : (((S.met p).g (↑(chartAt E p) p)) k) k = 0
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.null_l : (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.cross : (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.perp_k : ∀ (j : Fin 2),
      (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.perp_l : ∀ (j : Fin 2),
      (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.orthonormal : ∀ (i j : Fin 2),
      (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) = if i = j then 1 else 0
constructor:
  SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.mk.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k l₀ : E}
    {f₀ : Fin 2 → E} (null_k : (((S.met p).g (↑(chartAt E p) p)) k) k = 0)
    (null_l : (((S.met p).g (↑(chartAt E p) p)) l₀) l₀ = 0) (cross : (((S.met p).g (↑(chartAt E p) p)) k) l₀ = -1)
    (perp_k : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) k) (f₀ j) = 0)
    (perp_l : ∀ (j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) l₀) (f₀ j) = 0)
    (orthonormal : ∀ (i j : Fin 2), (((S.met p).g (↑(chartAt E p) p)) (f₀ i)) (f₀ j) = if i = j then 1 else 0) :
    S.IsConeFrame p k l₀ f₀
def SingularityLab.Geometry.LorentzSpacetime.coneFamily.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → (Fin 2 → ℝ) × ℝ → X :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ q =>
  S.geodAt p (SingularityLab.Geometry.coneDir k l₀ f₀ q.1) q.2
def SingularityLab.Geometry.LorentzSpacetime.coneSlice.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Fin 2 → ℝ × ℝ → X :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ j q =>
  S.coneFamily p k l₀ f₀ (Pi.single j q.1, q.2)
def SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Fin 2 → ℝ → E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ j =>
  SingularityLab.Geometry.LorentzSpacetime.varField (S.coneSlice p k l₀ f₀ j)
def SingularityLab.Geometry.LorentzSpacetime.coneGram.{u_1, u_2} : {E : Type u_1} →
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
                        X → E → E → (Fin 2 → E) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ t i j =>
  S.gA (S.geodAt p k) (S.coneJ p k l₀ f₀ i) (S.coneJ p k l₀ f₀ j) t
def SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ t =>
  √(S.coneGram p k l₀ f₀ t).det
def SingularityLab.Geometry.LorentzSpacetime.coneTheta.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ t =>
  deriv (fun s => Real.log (S.coneArea p k l₀ f₀ s)) t
def SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingWith.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → E → (Fin 2 → E) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k l₀ f₀ =>
  ∃ a b,
    0 < a ∧
      a < b ∧
        b ∈ S.geodDom p k ∧
          (∀ (s : ℝ), 0 < s → s ≤ b → s ∈ S.geodDom p k ∧ 0 < S.coneArea p k l₀ f₀ s) ∧
            0 < S.coneTheta p k l₀ f₀ a ∧ S.coneTheta p k l₀ f₀ b < 0
def SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p k =>
  ∃ l₀ f₀, S.IsConeFrame p k l₀ f₀ ∧ S.AreaReconvergingWith p k l₀ f₀
def SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p =>
  ∀ (k : E), S.CCone p k → (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → S.AreaReconvergingDir p k
def SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S p =>
  S.rev.IsFutureAreaReconvergingCone p
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S =>
  (∃ Sg, S.IsClosedTrappedSurface Sg) ∨
    (∃ p, S.IsPastAreaReconvergingCone p) ∨ ∃ Sg, S.IsCompactSpacelikeHypersurface Sg
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionAreaDual.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S =>
  (∃ Sg, S.IsClosedPastTrappedSurface Sg) ∨ ∃ p, S.IsFutureAreaReconvergingCone p
@SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  {p : X} {k : E}
  (hk :
    @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      inst_8 S p k)
  (hnull :
    @Eq.{1} Real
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
          (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1
            (@SingularityLab.Geometry.LorentzSpacetime.met.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
              inst_7 inst_8 S p)
            (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@chartAt.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_3 inst_4 p)
              p))
          k)
        k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S p k)
    (@SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S p k)
@SingularityLab.Geometry.LorentzSpacetime.isReconvergingDir_of_areaReconvergingDir.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k : E}
  (h :
    @SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S p k),
  @SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 inst_8 S p k
@SingularityLab.Geometry.LorentzSpacetime.areaReconvergingDir_of_isReconvergingDir.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k : E}
  (hk :
    @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      inst_8 S p k)
  (hnull :
    @Eq.{1} Real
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
          (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1
            (@SingularityLab.Geometry.LorentzSpacetime.met.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
              inst_7 inst_8 S p)
            (@OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_3
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@chartAt.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_3 inst_4 p)
              p))
          k)
        k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (h :
    @SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S p k),
  @SingularityLab.Geometry.LorentzSpacetime.AreaReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
    inst_6 inst_7 inst_8 S p k
@SingularityLab.Geometry.LorentzSpacetime.isFutureAreaReconvergingCone_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  (p : X),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.IsFutureAreaReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S p)
    (@SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S p)
@SingularityLab.Geometry.LorentzSpacetime.isPastAreaReconvergingCone_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  (p : X),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.IsPastAreaReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S p)
    (@SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S p)
@SingularityLab.Geometry.LorentzSpacetime.hpTrappingConditionArea_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
    (@SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hric :
    @SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_area_witness.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hric :
    @SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S),
  @Exists.{u_2 + 1} (Real → X) fun (G : Real → X) =>
    @Exists.{1} (Set.{0} Real) fun (D : Set.{0} Real) =>
      And
        (@SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3
          inst_4 inst_5 inst_6 inst_7 inst_8 S G D)
        (And
          (∀ (t : Real),
            @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
              @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 inst_8 S (G t)
                (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t))
          (@Exists.{1} Real fun (T : Real) =>
            Or
              (And (@IsLUB.{0} Real Real.instLE D T)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT t T))
              (And (@IsGLB.{0} Real Real.instLE D T)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT T t))))
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_eq_zero_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  {b : Real}
  (hb :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      b)
  (hb0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b),
  Iff
    (@Eq.{1} Real
      (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ b)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
    (@SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b)
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneMatA_det_eq_zero_iff.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  {l : Real → E} {f : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real → E}
  (hL :
    @SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      l f
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k))
  (h0 :
    ∀ (j : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))),
      @Eq.{u_1 + 1} E (f j (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (f₀ j))
  {b : Real}
  (hb :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      b)
  (hb0 : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b),
  Iff
    (@Eq.{1} Real
      (@Matrix.det.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real Real.commRing
        (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 inst_8 S p k)
          f
          (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S p k l₀ f₀)
          b))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
    (@SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b)
@SingularityLab.Geometry.LorentzSpacetime.coneJ_jacobi.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  (p : X) (k l₀ : E) (f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E)
  (j : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))),
  And
    (@SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ j)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k))
    (And
      (@Eq.{u_1 + 1} E
        (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k l₀ f₀ j (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (@OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
      (@Eq.{u_1 + 1} E
        (@SingularityLab.Geometry.LorentzSpacetime.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S
          (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 inst_8 S p k)
          (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S p k l₀ f₀ j)
          (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (f₀ j)))
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneGram_eq.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  {l : Real → E} {f : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real → E}
  (hL :
    @SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      l f
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k))
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      t),
  @Eq.{1}
    (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
    (@SingularityLab.Geometry.LorentzSpacetime.coneGram.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀ t)
    (@HMul.hMul.{0, 0, 0}
      (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
      (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
      (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
      (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid.{0, 0, 0, 0}
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.instMul Real.instAddCommMonoid)
      (@Matrix.transpose.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
        (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 inst_8 S p k)
          f
          (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S p k l₀ f₀)
          t))
      (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k)
        f
        (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k l₀ f₀)
        t))
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.hasDerivAt_log_coneArea.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  {l : Real → E} {f : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real → E}
  (hL :
    @SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
      (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      l f
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k))
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      t)
  (hpos :
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ t)),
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
    (fun (s : Real) =>
      Real.log
        (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 inst_8 S p k l₀ f₀ s))
    (@SingularityLab.MatrixODE.theta (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
      (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k)
        f
        (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k l₀ f₀)
        t)
      (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
        (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k)
        f
        (@SingularityLab.Geometry.LorentzSpacetime.coneJ.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k l₀ f₀)
        t))
    t
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.exists_vertex_divergence.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀),
  @Exists.{1} Real fun (ε : Real) =>
    And (@GT.gt.{0} Real Real.instLT ε (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
      (∀ (t : Real),
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) t →
          @LT.lt.{0} Real Real.instLT t ε →
            And
              (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
                (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                  inst_5 inst_6 inst_7 inst_8 S p k)
                t)
              (And
                (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 inst_8 S p k l₀ f₀ t))
                (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@SingularityLab.Geometry.LorentzSpacetime.coneTheta.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
                    inst_5 inst_6 inst_7 inst_8 S p k l₀ f₀ t))))
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneArea_frame_indep.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E} {l₀' : E}
  {f₀' : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  (hF' :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀' f₀')
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k)
      t),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀' f₀' t)
    (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀ t)
@SingularityLab.Geometry.LorentzSpacetime.coneArea_smul.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  (S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8)
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E} {c : Real}
  (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p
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
          c k))
      t),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p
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
        c k)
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
        (@Inv.inv.{0} Real Real.instInv c) l₀)
      f₀ t)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
      (@Inv.inv.{0} Real Real.instInv
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) c
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
      (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c t)))
@SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.coneTheta_smul.{u_1,
    u_2} : ∀ {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  {X : Type u_2} [inst_3 : TopologicalSpace.{u_2} X]
  [inst_4 :
    @ChartedSpace.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3]
  [inst_5 :
    @HasGroupoid.{u_1, u_2} E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      X inst_3 inst_4
      (@contDiffGroupoid.{0, u_1, u_1} (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) Real
        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1 E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@modelWithCornersSelf.{0, u_1} Real
          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst inst_1))]
  [inst_6 : @T2Space.{u_2} X inst_3] [inst_7 : @SecondCountableTopology.{u_2} X inst_3]
  [inst_8 :
    Fact
      (@Eq.{1} Nat
        (@Module.finrank.{0, u_1} Real E Real.semiring
          (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
          (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
        (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))]
  {S :
    @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7 inst_4 inst_5
      inst_8}
  {p : X} {k l₀ : E} {f₀ : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → E}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsConeFrame.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p k l₀ f₀)
  {c : Real}
  (hc : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) c)
  {t : Real}
  (ht :
    @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real)
      (@SingularityLab.Geometry.LorentzSpacetime.geodDom.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p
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
          c k))
      t)
  (hpos :
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@SingularityLab.Geometry.LorentzSpacetime.coneArea.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c t))),
  @Eq.{1} Real
    (@SingularityLab.Geometry.LorentzSpacetime.coneTheta.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
      inst_7 inst_8 S p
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
        c k)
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
        (@Inv.inv.{0} Real Real.instInv c) l₀)
      f₀ t)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c
      (@SingularityLab.Geometry.LorentzSpacetime.coneTheta.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S p k l₀ f₀ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c t)))
SingularityLab.Geometry.PlaneWave.pw_isReconvergingDir_via_area : @SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{0,
      0}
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
  SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.PlaneWave.pw
  (SingularityLab.Geometry.PlaneWave.gamN (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (@SingularityLab.Geometry.vel.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
    SingularityLab.Geometry.PlaneWave.gamN (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
SingularityLab.Geometry.Minkowski.mink_not_isReconvergingDir : Not
  (@SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
    SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.minkowskiSpacetime
    (@OfNat.ofNat.{0} SingularityLab.Geometry.Minkowski.E4 (nat_lit 0)
      (@Zero.toOfNat0.{0} SingularityLab.Geometry.Minkowski.E4
        (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
          (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real.instZero)))
    SingularityLab.Geometry.Minkowski.kN)
```

