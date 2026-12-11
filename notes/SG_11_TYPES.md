# SG-11 完整类型附录（自动生成自 `logs/sg11_run6/audit.log`）

审计结论行：

- `SG-ELISIONS: 124 public constants with ⋯ in the default print: 118 proof arguments only, 6 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 122 SingularityLab modules in the import closure, 3888 constants checked (2969 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: private-constant traversal 7 vs prefix 6`
- `SG-DEP PASS: tier A 80, tier H 35, tier C 63 SG-11 constants; 8 forbidden constants avoided by A and H; dφ→fderiv; stress→metric inverse; scalar average and dφ free of Ricci data; minimal root free of Klein–Gordon; 39 positive controls; 0 off-namespace project constants traversed`
- `SG-AUDIT-LOCAL PASS: 22 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-11 新增 6 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.ScalarDifferential`（27 项）

#### `SingularityLab.Geometry.ScalarField.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {X : Type u_3} →
          {inst_2 : TopologicalSpace X} →
            {inst_3 : ChartedSpace E X} →
              {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                {t : SingularityLab.Geometry.ScalarField X} →
                  {E' : Type u_1} →
                    {inst' : NormedAddCommGroup E'} →
                      {inst'_1 : NormedSpace ℝ E'} →
                        {X' : Type u_3} →
                          {inst'_2 : TopologicalSpace X'} →
                            {inst'_3 : ChartedSpace E' X'} →
                              {inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                {t' : SingularityLab.Geometry.ScalarField X'} →
                                  E = E' →
                                    inst ≍ inst' →
                                      inst_1 ≍ inst'_1 →
                                        X = X' →
                                          inst_2 ≍ inst'_2 →
                                            inst_3 ≍ inst'_3 →
                                              inst_4 ≍ inst'_4 →
                                                t ≍ t' → SingularityLab.Geometry.ScalarField.noConfusionType P t t'
```

#### `SingularityLab.Geometry.ScalarField.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.ScalarField X → Sort u} →
                (t : SingularityLab.Geometry.ScalarField X) →
                  ((toFun : X → ℝ) →
                      (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target) →
                        motive { toFun := toFun, smooth := smooth }) →
                    motive t
```

#### `SingularityLab.Geometry.ScalarField.toFun`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.ScalarField X → X → ℝ
```

#### `SingularityLab.Geometry.ScalarField.dform`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.ScalarField X → OpenPartialHomeomorph X E → E → E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.ScalarField.dform_compat`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ∀ {y : E},
        y ∈ (SingularityLab.Geometry.transition e e').source →
          φ.dform e y =
            φ.dform e' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
              fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y
```

#### `SingularityLab.Geometry.ScalarField.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {X : Type u_3} →
        {inst_2 : TopologicalSpace X} →
          {inst_3 : ChartedSpace E X} →
            {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
              {P : Sort u} →
                {toFun : X → ℝ} →
                  {smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target} →
                    {toFun' : X → ℝ} →
                      {smooth' : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun' (↑e.symm y)) e.target} →
                        { toFun := toFun, smooth := smooth } = { toFun := toFun', smooth := smooth' } →
                          (toFun ≍ toFun' → P) → P
```

#### `SingularityLab.Geometry.ScalarField.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {X : Type u_3} →
        {inst_2 : TopologicalSpace X} →
          {inst_3 : ChartedSpace E X} →
            {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
              SingularityLab.Geometry.ScalarField X → ℕ
```

#### `SingularityLab.Geometry.ScalarField.chartRep_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {e e' : OpenPartialHomeomorph X E} {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    (fun z => φ.toFun (↑e.symm z)) =ᶠ[nhds y] fun z => φ.toFun (↑e'.symm (↑e' (↑e.symm z)))
```

#### `SingularityLab.Geometry.ScalarField`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (X : Type u_3) →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] → [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Type u_3
```

#### `SingularityLab.Geometry.ScalarField.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Sort u →
  {E : Type u_1} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        {X : Type u_3} →
          [inst_2 : TopologicalSpace X] →
            [inst_3 : ChartedSpace E X] →
              [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                SingularityLab.Geometry.ScalarField X →
                  {E' : Type u_1} →
                    [inst' : NormedAddCommGroup E'] →
                      [inst'_1 : NormedSpace ℝ E'] →
                        {X' : Type u_3} →
                          [inst'_2 : TopologicalSpace X'] →
                            [inst'_3 : ChartedSpace E' X'] →
                              [inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                SingularityLab.Geometry.ScalarField X' → Sort u
```

#### `SingularityLab.Geometry.ScalarField.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_5 : SizeOf E] [inst_6 : SizeOf X] (toFun : X → ℝ)
  (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target),
  sizeOf { toFun := toFun, smooth := smooth } = 1
```

#### `SingularityLab.Geometry.ScalarField.mk`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              (toFun : X → ℝ) →
                (∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target) →
                  SingularityLab.Geometry.ScalarField X
```

#### `SingularityLab.Geometry.ScalarField.rec`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.ScalarField X → Sort u} →
                ((toFun : X → ℝ) →
                    (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target) →
                      motive { toFun := toFun, smooth := smooth }) →
                  (t : SingularityLab.Geometry.ScalarField X) → motive t
```

#### `SingularityLab.Geometry.ScalarField.smooth`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (self : SingularityLab.Geometry.ScalarField X),
  ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => self.toFun (↑e.symm y)) e.target
```

#### `SingularityLab.Geometry.ScalarField.chartRep_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) (e : OpenPartialHomeomorph X E) (y : E),
  φ.chartRep e y = φ.toFun (↑e.symm y)
```

#### `SingularityLab.Geometry.ScalarField.chartRep`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.ScalarField X → OpenPartialHomeomorph X E → E → ℝ
```

#### `SingularityLab.Geometry.ScalarField.differentiableAt_chartRep`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X → ∀ {y : E}, y ∈ e.target → DifferentiableAt ℝ (φ.chartRep e) y
```

#### `SingularityLab.Geometry.ScalarField.value_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {e e' : OpenPartialHomeomorph X E} {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    φ.toFun (↑e.symm y) = φ.toFun (↑e'.symm (↑(SingularityLab.Geometry.transition e e') y))
```

#### `SingularityLab.Geometry.ScalarField.deriv_comp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {γ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        γ t ∈ e.source → deriv (fun s => φ.toFun (γ s)) t = (φ.dform e (↑e (γ t))) (deriv (fun s => ↑e (γ s)) t)
```

#### `SingularityLab.Geometry.ScalarField.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {X : Type u_3} {inst_2 : TopologicalSpace X}
  {inst_3 : ChartedSpace E X} {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))}
  {toFun : X → ℝ} {smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target} {toFun_1 : X → ℝ}
  {smooth_1 : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun_1 (↑e.symm y)) e.target},
  { toFun := toFun, smooth := smooth } = { toFun := toFun_1, smooth := smooth_1 } → toFun = toFun_1
```

#### `SingularityLab.Geometry.ScalarField.covector`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                SingularityLab.Geometry.ScalarField X → SingularityLab.Geometry.CovectorField X
```

#### `SingularityLab.Geometry.ScalarField.recOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.ScalarField X → Sort u} →
                (t : SingularityLab.Geometry.ScalarField X) →
                  ((toFun : X → ℝ) →
                      (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target) →
                        motive { toFun := toFun, smooth := smooth }) →
                    motive t
```

#### `SingularityLab.Geometry.ScalarField.covector_form`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  φ.covector.form e he y = φ.dform e y
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarDeriv_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X) {G : ℝ → X},
  S.IsSpacetimeGeodesic G Set.univ →
    ∀ (t : ℝ),
      deriv (fun s => φ.toFun (G s)) t =
        (φ.dform (chartAt E (G t)) (↑(chartAt E (G t)) (G t))) (SingularityLab.Geometry.vel G t)
```

#### `SingularityLab.Geometry.ScalarField.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (toFun : X → ℝ) (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target) (toFun_1 : X → ℝ)
  (smooth_1 : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun_1 (↑e.symm y)) e.target),
  ({ toFun := toFun, smooth := smooth } = { toFun := toFun_1, smooth := smooth_1 }) = (toFun = toFun_1)
```

#### `SingularityLab.Geometry.ScalarField.contDiffAt_chartRep`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X → ∀ {y : E}, y ∈ e.target → ContDiffAt ℝ (↑⊤) (φ.chartRep e) y
```

#### `SingularityLab.Geometry.ScalarField.chartRep.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) (e : OpenPartialHomeomorph X E) (y : E),
  φ.chartRep e y = φ.toFun (↑e.symm y)
```

### 模块 `SingularityLab.Geometry.ScalarStress`（22 项）

#### `SingularityLab.Geometry.LorentzMetric.potentialStressOf_pullForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ),
  G.IsInvertible →
    ∀ {L : E →L[ℝ] E},
      L.IsInvertible →
        ∀ (ω : E →L[ℝ] ℝ) (u : ℝ),
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
              (SingularityLab.Geometry.LorentzMetric.potentialStressOf G ω u) L =
            SingularityLab.Geometry.LorentzMetric.potentialStressOf
              (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L) (ω ∘SL L) u
```

#### `SingularityLab.Geometry.LorentzMetric.traceReversed_potentialStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    Module.finrank ℝ E = 4 →
      ∀ (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E),
        ((M.potentialStress x ω u) v) w - M.traceG x (M.potentialStress x ω u) / 2 * ((M.g x) v) w =
          ω v * ω w + u * ((M.g x) v) w
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStress_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E),
  ((M.potentialStress x ω u) v) w = ω v * ω w - (M.nGCovect x ω / 2 + u) * ((M.g x) v) w
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStressOf.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ)
  (u : ℝ),
  SingularityLab.Geometry.LorentzMetric.potentialStressOf G ω u =
    SingularityLab.Geometry.LorentzMetric.rankOne ω - (SingularityLab.Geometry.LorentzMetric.covectNorm G ω / 2 + u) • G
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStressOf`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) → ℝ → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressChart`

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
                        SingularityLab.Geometry.ScalarField X →
                          (ℝ → ℝ) → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressT.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.scalarStressT φ U e he y = if h : y ∈ (S.metric e he).U then S.scalarStressChart φ U e he y else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressT`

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
                        SingularityLab.Geometry.ScalarField X →
                          (ℝ → ℝ) → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_potentialStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    Module.finrank ℝ E = 4 → ∀ (ω : E →L[ℝ] ℝ) (u : ℝ), M.traceG x (M.potentialStress x ω u) = -M.nGCovect x ω - 4 * u
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStress`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → (E →L[ℝ] ℝ) → ℝ → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.rankOne`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] ℝ) → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.covectNorm_pullForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ),
  G.IsInvertible →
    ∀ {L : E →L[ℝ] E},
      L.IsInvertible →
        ∀ (ω : E →L[ℝ] ℝ),
          SingularityLab.Geometry.LorentzMetric.covectNorm (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L)
              (ω ∘SL L) =
            SingularityLab.Geometry.LorentzMetric.covectNorm G ω
```

#### `SingularityLab.Geometry.LorentzMetric.covectNorm`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] ℝ) → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStress_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (ω : E →L[ℝ] ℝ) (u : ℝ),
  M.potentialStress x ω u = SingularityLab.Geometry.LorentzMetric.potentialStressOf (M.g x) ω u
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressChart.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (φ φ_1 : SingularityLab.Geometry.ScalarField X),
      φ = φ_1 →
        ∀ (U U_1 : ℝ → ℝ),
          U = U_1 →
            ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
              y = y_1 → S.scalarStressChart φ U e he y = S_1.scalarStressChart φ_1 U_1 e_1 ⋯ y_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStress`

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
                        SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → SingularityLab.Geometry.StressTensorField X
```

#### `SingularityLab.Geometry.LorentzMetric.covectNorm_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ), SingularityLab.Geometry.LorentzMetric.covectNorm G ω = ω (G.inverse ω)
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressChart.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.scalarStressChart φ U e he y =
    SingularityLab.Geometry.LorentzMetric.potentialStressOf ((S.metric e he).g y) (φ.dform e y)
      (U (φ.toFun (↑e.symm y)))
```

#### `SingularityLab.Geometry.LorentzMetric.pullForm_rankOne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] (ω : E →L[ℝ] ℝ)
  (L : E →L[ℝ] E),
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.LorentzMetric.rankOne ω) L =
    SingularityLab.Geometry.LorentzMetric.rankOne (ω ∘SL L)
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStressOf_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E),
  ((SingularityLab.Geometry.LorentzMetric.potentialStressOf G ω u) v) w =
    ω v * ω w - (SingularityLab.Geometry.LorentzMetric.covectNorm G ω / 2 + u) * (G v) w
```

#### `SingularityLab.Geometry.LorentzMetric.rankOne_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] (ω : E →L[ℝ] ℝ)
  (v w : E), ((SingularityLab.Geometry.LorentzMetric.rankOne ω) v) w = ω v * ω w
```

#### `SingularityLab.Geometry.LorentzMetric.potentialStress_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (ω : E →L[ℝ] ℝ) (u : ℝ) (v w : E), ((M.potentialStress x ω u) v) w = ((M.potentialStress x ω u) w) v
```

### 模块 `SingularityLab.Geometry.ScalarConvergence`（16 项）

#### `SingularityLab.Geometry.LorentzSpacetime.scalarTimelike_iff_timelikePlateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    (SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ ↔ S.TimelikePlateauAverage)
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceT_scalarStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
  y ∈ (S.metric e he).U →
    S.traceT (S.scalarStress φ U) e he y = -(S.metric e he).nGCovect y (φ.dform e y) - 4 * U (φ.toFun (↑e.symm y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
      y ∈ (S.metric e he).U →
        ∀ {k : E}, (((S.metric e he).g y) k) k = 0 → (S.metric e he).ricci y k k = κ * (φ.dform e y) k ^ 2
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScalarEinsteinEquation`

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
                        SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricci_eq_scalar`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
      y ∈ (S.metric e he).U →
        ∀ (v w : E),
          (S.metric e he).ricci y v w =
            κ * ((φ.dform e y) v * (φ.dform e y) w + U (φ.toFun (↑e.symm y)) * (((S.metric e he).g y) v) w) +
              Λ * (((S.metric e he).g y) v) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricA_eq_scalarTimelikeIntegrand`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    ∀ {G : ℝ → X},
      S.IsSpacetimeGeodesic G Set.univ →
        (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = -1) →
          ∀ (t : ℝ), S.ricA G t = SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand φ U κ Λ G t
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStressT.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (φ φ_1 : SingularityLab.Geometry.ScalarField X),
      φ = φ_1 →
        ∀ (U U_1 : ℝ → ℝ),
          U = U_1 →
            ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (a a_1 : E),
              a = a_1 → S.scalarStressT φ U e he a = S_1.scalarStressT φ_1 U_1 e_1 ⋯ a_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalar_null_ricci_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      ∀ (x : X) (v : E), (((S.met x).g (↑(chartAt E x) x)) v) v = 0 → 0 ≤ (S.met x).ricci (↑(chartAt E x) x) v v
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalar_nullRicciConvergence`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ → S.ScalarEinsteinEquation φ U κ Λ → S.NullRicciConvergence
```

#### `SingularityLab.Geometry.StressTensorField.mk.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (T T_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ) (e_T : T = T_1)
  (symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T e he y) u) v = ((T e he y) v) u)
  (compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)),
  { T := T, symm := symm, compat := compat } = { T := T_1, symm := ⋯, compat := ⋯ }
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStress.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ),
  S.scalarStress φ U = { T := fun e he => S.scalarStressT φ U e he, symm := ⋯, compat := ⋯ }
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → ℝ → ℝ → (ℝ → X) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage`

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                        SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStress_traceReversed`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
  y ∈ (S.metric e he).U →
    ∀ (v w : E),
      (((S.scalarStress φ U).T e he y) v) w - S.traceT (S.scalarStress φ U) e he y / 2 * (((S.metric e he).g y) v) w =
        (φ.dform e y) v * (φ.dform e y) w + U (φ.toFun (↑e.symm y)) * (((S.metric e he).g y) v) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarStress_chart_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
  y ∈ (S.metric e he).U → (S.scalarStress φ U).T e he y = S.scalarStressChart φ U e he y
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ) (κ Λ : ℝ) (G : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand φ U κ Λ G t =
    κ * (deriv (fun s => φ.toFun (G s)) t ^ 2 - U (φ.toFun (G t))) - Λ
```

### 模块 `SingularityLab.Geometry.ScalarHP`（13 项）

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter`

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
          S.CausalGeneric → S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_dual_witness`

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
            S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand_scalarStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    ∀ {G : ℝ → X},
      S.IsSpacetimeGeodesic G Set.univ →
        (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = -1) →
          S.timelikeMatterIntegrand (S.scalarStress φ U) κ Λ G =
            SingularityLab.Geometry.LorentzSpacetime.scalarTimelikeIntegrand φ U κ Λ G
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT_scalarStress_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ)
  {G : ℝ → X},
  (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) →
    ∀ (t : ℝ),
      SingularityLab.Geometry.LorentzSpacetime.fluxT (S.scalarStress φ U) G t =
        (φ.dform (chartAt E (G t)) (↑(chartAt E (G t)) (G t))) (SingularityLab.Geometry.vel G t) ^ 2
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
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

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_dual`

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
          S.CausalGeneric → S.HPMatterBudgetTrappingConditionDual (S.scalarStress φ U) κ → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.nullMatterPlateauAverage_scalarStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (φ : SingularityLab.Geometry.ScalarField X) (U : ℝ → ℝ),
  S.NullMatterPlateauAverage (S.scalarStress φ U)
```

#### `SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage_scalarStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.ScalarEinsteinEquation φ U κ Λ →
    SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
      S.TimelikeMatterPlateauAverage (S.scalarStress φ U) κ Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalar_ricci_nonneg_of_potential_bound`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      (∀ (x : X), κ * U (φ.toFun x) + Λ ≤ 0) →
        ∀ (x : X) (v : E), S.CCone x v → 0 ≤ (S.met x).ricci (↑(chartAt E x) x) v v
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
    S.ScalarEinsteinEquation φ U κ Λ →
      S.IsChronological →
        SingularityLab.Geometry.LorentzSpacetime.ScalarTimelikePlateauAverage φ U κ Λ →
          S.CausalGeneric → S.HPTrappingConditionDual → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  0 ≤ κ →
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

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_scalar_matter_witness`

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
            S.HPMatterBudgetTrappingCondition (S.scalarStress φ U) κ →
              ∃ G D,
                S.IsMaximalSpacetimeGeodesic G D ∧
                  (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                    ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

### 模块 `SingularityLab.Geometry.ScalarHessian`（17 项）

#### `SingularityLab.Geometry.LorentzSpacetime.boxChart`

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
                        SingularityLab.Geometry.ScalarField X → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.hessChart`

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
                        SingularityLab.Geometry.ScalarField X →
                          (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.hessForm_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (F : E → ℝ) (y v w : E),
  ((M.hessForm F y) v) w = ((fderiv ℝ (fderiv ℝ F) y) v) w - (fderiv ℝ F y) (((M.Γ y) v) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem`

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
                        SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.EinsteinKGSystem.scalarEinstein`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {φ : SingularityLab.Geometry.ScalarField X} {U : ℝ → ℝ} {κ Λ : ℝ},
  S.EinsteinKGSystem φ U κ Λ → S.ScalarEinsteinEquation φ U κ Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.KleinGordon`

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
                        SingularityLab.Geometry.ScalarField X → (ℝ → ℝ) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.box`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → SingularityLab.Geometry.ScalarField X → X → ℝ
```

#### `SingularityLab.Geometry.ScalarField.dform.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (φ : SingularityLab.Geometry.ScalarField X) (e : OpenPartialHomeomorph X E) (y : E),
  φ.dform e y = fderiv ℝ (φ.chartRep e) y
```

#### `SingularityLab.Geometry.LorentzMetric.hessForm`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (E → ℝ) → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.hessChart_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y v w : E),
  ((S.hessChart φ e he y) v) w =
    ((fderiv ℝ (fderiv ℝ (φ.chartRep e)) y) v) w - (φ.dform e y) ((((S.metric e he).Γ y) v) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.box_chartAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X) (x : X),
  S.box φ x = S.boxChart φ (chartAt E x) ⋯ (↑(chartAt E x) x)
```

#### `SingularityLab.Geometry.LorentzMetric.hessForm.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (F : E → ℝ) (y : E),
  M.hessForm F y = fderiv ℝ (fderiv ℝ F) y - (ContinuousLinearMap.compL ℝ E E ℝ) (fderiv ℝ F y) ∘SL M.Γ y
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_fderiv_comp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ}
  {τ : E → E} {y : E},
  ContDiffAt ℝ (↑⊤) F (τ y) →
    ContDiffAt ℝ (↑⊤) τ y →
      ∀ (v w : E),
        ((fderiv ℝ (fderiv ℝ (F ∘ τ)) y) v) w =
          ((fderiv ℝ (fderiv ℝ F) (τ y)) ((fderiv ℝ τ y) v)) ((fderiv ℝ τ y) w) +
            (fderiv ℝ F (τ y)) (((fderiv ℝ (fderiv ℝ τ) y) v) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.hessChart_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
  y ∈ (S.metric e he).U → ∀ (v w : E), ((S.hessChart φ e he y) v) w = ((S.hessChart φ e he y) w) v
```

#### `SingularityLab.Geometry.LorentzSpacetime.hessChart_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    ∀ (v w : E),
      ((S.hessChart φ e he y) v) w =
        ((S.hessChart φ e' he' (↑(SingularityLab.Geometry.transition e e') y))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) v))
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.boxChart_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    S.boxChart φ e he y = S.boxChart φ e' he' (↑(SingularityLab.Geometry.transition e e') y)
```

#### `SingularityLab.Geometry.LorentzMetric.hessForm_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {F : E → ℝ} {x : E},
  x ∈ M.U → ContDiffAt ℝ (↑⊤) F x → ∀ (v w : E), ((M.hessForm F x) v) w = ((M.hessForm F x) w) v
```

### 模块 `SingularityLab.Geometry.ScalarControls`（46 项）

#### `SingularityLab.Geometry.UMinusOne_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), SingularityLab.Geometry.UMinusOne u = -1
```

#### `SingularityLab.Geometry.phiU_ricA_eq_two`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.PlaneWave.pw.ricA SingularityLab.Geometry.PlaneWave.gamN t = 2
```

#### `SingularityLab.Geometry.phiZero_scalarStress_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.scalarStressChart SingularityLab.Geometry.phiZero
      SingularityLab.Geometry.UMinusOne e he y =
    SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.covectNorm_proj0_qTwo`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.LorentzMetric.covectNorm
      ((SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
            SingularityLab.Geometry.PlaneWave.contDiff_qTwo).g
        y)
      (ContinuousLinearMap.proj 0) =
    0
```

#### `SingularityLab.Geometry.phiZero_UPlusOne_residual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  0 - 0 / 2 * -1 + 1 * -1 ≠ 1 * (1 * 1)
```

#### `SingularityLab.Geometry.phiU_hessChart_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.PlaneWave.pw.hessChart SingularityLab.Geometry.phiU e he y = 0
```

#### `SingularityLab.Geometry.phiU_scalarStress_eq_qTwoT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.pw.scalarStress SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero).T e he
      y =
    SingularityLab.Geometry.qTwoT.T e he y
```

#### `SingularityLab.Geometry.phiZero_scalarEFE`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.ScalarEinsteinEquation SingularityLab.Geometry.phiZero
  SingularityLab.Geometry.UMinusOne 1 1
```

#### `SingularityLab.Geometry.phiU_flux_eq_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.fluxT
      (SingularityLab.Geometry.PlaneWave.pw.scalarStress SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero)
      SingularityLab.Geometry.PlaneWave.gamN t =
    1
```

#### `SingularityLab.Geometry.deriv_UPlusOne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.UPlusOne u = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.boxChart.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (φ : SingularityLab.Geometry.ScalarField X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.boxChart φ e he y = (S.metric e he).traceG y (S.hessChart φ e he y)
```

#### `SingularityLab.Geometry.phiZero_scalarStress_eq_minkowskiT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.minkowskiSpacetime.scalarStress SingularityLab.Geometry.phiZero
          SingularityLab.Geometry.UMinusOne).T
      e he y =
    SingularityLab.Geometry.minkowskiT.T e he y
```

#### `SingularityLab.Geometry.phiU_box_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.PlaneWave.pw.boxChart SingularityLab.Geometry.phiU e he y = 0
```

#### `SingularityLab.Geometry.mink_chart_metric`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.minkowskiSpacetime.metric e he).g y = SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.phiZero`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.ScalarField SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.UPlusOne_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), SingularityLab.Geometry.UPlusOne u = 1
```

#### `SingularityLab.Geometry.LorentzMetric.covectNorm.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ),
  SingularityLab.Geometry.LorentzMetric.covectNorm G ω =
    SingularityLab.Geometry.LorentzMetric.formTrace G (SingularityLab.Geometry.LorentzMetric.rankOne ω)
```

#### `SingularityLab.Geometry.UZero`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.Geometry.phiU_dform`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4,
  ∀ (y : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.phiU.dform e y = ContinuousLinearMap.proj 0
```

#### `SingularityLab.Geometry.phiU`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.ScalarField SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.UZero_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), SingularityLab.Geometry.UZero u = 0
```

#### `SingularityLab.Geometry.phiZero_scalarStress_chart_UPlusOne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.scalarStressChart SingularityLab.Geometry.phiZero
      SingularityLab.Geometry.UPlusOne e he y =
    -SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.phiZero_box_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.boxChart SingularityLab.Geometry.phiZero e he y = 0
```

#### `SingularityLab.Geometry.phiZero_timelike_kernel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : SingularityLab.Geometry.Minkowski.E4),
  1 *
        ((SingularityLab.Geometry.phiZero.dform (chartAt SingularityLab.Geometry.Minkowski.E4 0)
                (↑(chartAt SingularityLab.Geometry.Minkowski.E4 0) 0))
              u ^
            2 -
          SingularityLab.Geometry.UMinusOne (SingularityLab.Geometry.phiZero.toFun 0)) -
      1 =
    0
```

#### `SingularityLab.Geometry.phiU_EinsteinKG`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.EinsteinKGSystem SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero 2 0
```

#### `SingularityLab.Geometry.phiZero_hessChart_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.hessChart SingularityLab.Geometry.phiZero e he y = 0
```

#### `SingularityLab.Geometry.covectNorm_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (G : SingularityLab.Geometry.Minkowski.E4 →L[ℝ] SingularityLab.Geometry.Minkowski.E4 →L[ℝ] ℝ),
  SingularityLab.Geometry.LorentzMetric.covectNorm G 0 = 0
```

#### `SingularityLab.Geometry.phiU_KG`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.KleinGordon SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero
```

#### `ContinuousLinearMap.proj.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {R : Type u_1} [inst : Semiring R] {ι : Type u_4} {φ : ι → Type u_5} [inst_1 : (i : ι) → TopologicalSpace (φ i)]
  [inst_2 : (i : ι) → AddCommMonoid (φ i)] [inst_3 : (i : ι) → _root_.Module R (φ i)] (i : ι),
  ContinuousLinearMap.proj i = { toLinearMap := LinearMap.proj i, cont := ⋯ }
```

#### `SingularityLab.Geometry.phiZero_fderiv_fderiv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4), fderiv ℝ (fderiv ℝ (SingularityLab.Geometry.phiZero.chartRep e)) y = 0
```

#### `SingularityLab.Geometry.phiZero.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.phiZero = { toFun := fun x => 0, smooth := SingularityLab.Geometry.phiZero._proof_1 }
```

#### `SingularityLab.Geometry.UPlusOne`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.Geometry.phiZero_UPlusOne_EFE_fails`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬SingularityLab.Geometry.minkowskiSpacetime.ScalarEinsteinEquation SingularityLab.Geometry.phiZero
    SingularityLab.Geometry.UPlusOne 1 1
```

#### `SingularityLab.Geometry.deriv_UZero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.UZero u = 0
```

#### `SingularityLab.Geometry.phiU_scalarStress_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.PlaneWave.pw.scalarStressChart SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero e he
      y =
    SingularityLab.Geometry.PlaneWave.cf 0 0
```

#### `SingularityLab.Geometry.phiU_deriv_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), deriv (fun s => SingularityLab.Geometry.phiU.toFun (SingularityLab.Geometry.PlaneWave.gamN s)) t = 1
```

#### `SingularityLab.Geometry.UMinusOne`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.Geometry.phiU_scalarEFE`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.ScalarEinsteinEquation SingularityLab.Geometry.phiU SingularityLab.Geometry.UZero
  2 0
```

#### `SingularityLab.Geometry.phiU_control_scope`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamN Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.PlaneWave.pw.CCone (SingularityLab.Geometry.PlaneWave.gamN t)
        (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN t)) ∧
    ¬SingularityLab.Geometry.PlaneWave.pw.CausalGeneric
```

#### `SingularityLab.Geometry.phiZero_EinsteinKG`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.EinsteinKGSystem SingularityLab.Geometry.phiZero
  SingularityLab.Geometry.UMinusOne 1 1
```

#### `SingularityLab.Geometry.deriv_UMinusOne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), deriv SingularityLab.Geometry.UMinusOne u = 0
```

#### `SingularityLab.Geometry.phiZero_KG`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.KleinGordon SingularityLab.Geometry.phiZero
  SingularityLab.Geometry.UMinusOne
```

#### `SingularityLab.Geometry.LorentzSpacetime.hessChart.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (φ φ_1 : SingularityLab.Geometry.ScalarField X),
      φ = φ_1 →
        ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
          y = y_1 → S.hessChart φ e he y = S_1.hessChart φ_1 e_1 ⋯ y_1
```

#### `SingularityLab.Geometry.phiZero_dform`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4,
  ∀ (y : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.phiZero.dform e y = 0
```

#### `SingularityLab.Geometry.LorentzMetric.rankOne.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (ω : E →L[ℝ] ℝ),
  SingularityLab.Geometry.LorentzMetric.rankOne ω = (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω
```

#### `SingularityLab.Geometry.ScalarField.mk.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (toFun toFun_1 : X → ℝ) (e_toFun : toFun = toFun_1)
  (smooth : ∀ e ∈ atlas E X, ContDiffOn ℝ (↑⊤) (fun y => toFun (↑e.symm y)) e.target),
  { toFun := toFun, smooth := smooth } = { toFun := toFun_1, smooth := ⋯ }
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

## 3. 审计日志尾段原文（按模块归属的依赖检查 `[dep]`/`[dep-cmp]`/`SG-DEP`/`SG-DEP-PRIVATE`；SG-11 结果的 `#print axioms`；SG-11 六个新模块的谓词与其绑定定义的完整 `#print`；主根、曲面退出与矩阵层主引理的 `pp.all` 类型）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text

```

