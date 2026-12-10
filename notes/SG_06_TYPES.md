# SG-06 完整类型附录（自动生成自 `logs/sg06_run2/audit.log`）

审计结论行：

- `SG-ELISIONS: 105 public constants with ⋯ in the default print: 99 proof arguments only, 6 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 97 SingularityLab modules in the import closure, 2952 constants checked (2225 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace (private: [_private.SingularityLab.Scalar.Example.0.SingularityLab.Scalar.Example.hasDerivAt_one_sub]); namespace-prefix traversal visits 6`
- `SG-DEP PASS: 119 checked constants (all constants of the 4 SG-06 modules except 4 comparison results, plus the 2 split lemmas) have no dependency on 23 forbidden constants [SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,`
- `SG-AUDIT-LOCAL PASS: 22 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-06 新增 5 个模块与有代码改动的 4 个既有模块的全部公开声明

### 模块 `SingularityLab.MatrixODE.HalfLineAverage`（21 项）

#### `SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_neg_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {c : ℝ},
  c < 0 →
    ∀ (b : ℝ),
      (SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun s => c ^ 2 * r (c * s + b)) ↔
        SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun t => r (-t)
```

#### `SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {c : ℝ},
  c ≠ 0 →
    ∀ (b : ℝ),
      (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun s => c ^ 2 * r (c * s + b)) ↔
        SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.forwardHalfPlateauAverage_of_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ}, (∀ (t : ℝ), 0 ≤ r t) → SingularityLab.MatrixODE.ForwardHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.halfQ_comp_affine_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {c : ℝ},
  c < 0 →
    ∀ (b s₀ R : ℝ),
      SingularityLab.MatrixODE.halfQ (fun s => c ^ 2 * r (c * s + b)) s₀ R =
        |c| * SingularityLab.MatrixODE.halfQ (fun t => r (-t)) (-(c * s₀ + b)) (|c| * R)
```

#### `SingularityLab.MatrixODE.halfQ.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) (a R : ℝ),
  SingularityLab.MatrixODE.halfQ r a R = ∫ (t : ℝ) in a..a + 2 * R, SingularityLab.MatrixODE.bumpAt a R t ^ 2 * r t
```

#### `SingularityLab.MatrixODE.exists_det_zero_of_forwardHalf`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      ∀ {a : ℝ},
        Set.Ici a ⊆ S →
          (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
            (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
              (∀ t ∈ S, (K t).transpose = K t) →
                (∀ t ∈ Set.Ici a, ContinuousAt K t) →
                  (A a).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (A a) (P a) = 0 →
                      SingularityLab.MatrixODE.theta (A a) (P a) < 0 →
                        (SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun t => (K t).trace) →
                          ∃ b, a < b ∧ (A b).det = 0
```

#### `SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_of_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ}, (∀ (t : ℝ), 0 ≤ r t) → SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_neg_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ),
  (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun t => r (-t)) ↔
    SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ},
  (∀ (s t : ℝ), IntervalIntegrable r MeasureTheory.volume s t) →
    SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r → SingularityLab.MatrixODE.PlateauAverageNonneg r
```

#### `SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → ℝ) → Prop
```

#### `SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_pos_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {c : ℝ},
  0 < c →
    ∀ (b : ℝ),
      (SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun s => c ^ 2 * r (c * s + b)) ↔
        SingularityLab.MatrixODE.ForwardHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.exists_det_zero_of_halfAvg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      ∀ {a : ℝ},
        Set.Ici a ⊆ S →
          (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
            (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
              (∀ t ∈ S, (K t).transpose = K t) →
                (∀ t ∈ Set.Ici a, ContinuousAt K t) →
                  (A a).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (A a) (P a) = 0 →
                      SingularityLab.MatrixODE.theta (A a) (P a) < 0 →
                        (∀ (ε : ℝ),
                            0 < ε →
                              ∃ R₀,
                                1 ≤ R₀ ∧
                                  ∀ (R : ℝ), R₀ ≤ R → -ε ≤ SingularityLab.MatrixODE.halfQ (fun t => (K t).trace) a R) →
                          ∃ b, a < b ∧ (A b).det = 0
```

#### `SingularityLab.MatrixODE.plateauQ_eq_halfQ_add`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ},
  (∀ (s t : ℝ), IntervalIntegrable r MeasureTheory.volume s t) →
    ∀ (a R : ℝ),
      SingularityLab.MatrixODE.plateauQ r a R =
        SingularityLab.MatrixODE.halfQ r a R + SingularityLab.MatrixODE.halfQ (fun t => r (-t)) (-a) R
```

#### `SingularityLab.MatrixODE.ForwardHalfPlateauAverage`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → ℝ) → Prop
```

#### `SingularityLab.MatrixODE.sum_indexForm_half_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {a R M : ℝ},
  0 < R →
    ContinuousOn K (Set.Icc a (a + 2 * R)) →
      (∀ (u : ℝ), |deriv SingularityLab.MatrixODE.plateau u| ≤ M) →
        ∑ k,
            SingularityLab.MatrixODE.indexForm K (fun t => SingularityLab.MatrixODE.bumpAt a R t • Pi.single k 1)
              (fun t => SingularityLab.MatrixODE.bumpAt' a R t • Pi.single k 1) a (a + 2 * R) ≤
          2 * ↑d * M ^ 2 / R - SingularityLab.MatrixODE.halfQ (fun t => (K t).trace) a R
```

#### `SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ},
  Continuous r → SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r → SingularityLab.MatrixODE.PlateauAverageNonneg r
```

#### `SingularityLab.MatrixODE.halfQ_comp_affine_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {c : ℝ},
  0 < c →
    ∀ (b s₀ R : ℝ),
      SingularityLab.MatrixODE.halfQ (fun s => c ^ 2 * r (c * s + b)) s₀ R =
        c * SingularityLab.MatrixODE.halfQ r (c * s₀ + b) (c * R)
```

#### `SingularityLab.MatrixODE.halfQ`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → ℝ) → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.bumpAt_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (a R x : ℝ), SingularityLab.MatrixODE.bumpAt a R (-x) = SingularityLab.MatrixODE.bumpAt (-a) R x
```

#### `SingularityLab.MatrixODE.tidal_eq_zero_of_index_twoSided`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    (∀ (t : ℝ), (K t).transpose = K t) →
      (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun t => (K t).trace) →
        (∀ (a b : ℝ),
            a ≤ b →
              ∀ (V V' : ℝ → Fin d → ℝ),
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b) →
          ∀ (t₀ : ℝ), K t₀ = 0
```

#### `SingularityLab.MatrixODE.ForwardHalfPlateauAverage.comp_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ},
  SingularityLab.MatrixODE.ForwardHalfPlateauAverage r →
    ∀ {c : ℝ}, 0 < c → ∀ (b : ℝ), SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun s => c ^ 2 * r (c * s + b)
```

### 模块 `SingularityLab.MatrixODE.HalfLineControls`（28 项）

#### `SingularityLab.MatrixODE.controlKP.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.MatrixODE.controlKP t = Matrix.diagonal (Pi.single 0 (SingularityLab.MatrixODE.controlP t))
```

#### `SingularityLab.MatrixODE.controlKP_zero_ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.MatrixODE.controlKP 0 ≠ 0
```

#### `SingularityLab.MatrixODE.twoSidedHalf_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage SingularityLab.MatrixODE.controlP
```

#### `SingularityLab.MatrixODE.halfline_matrix_strictness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Continuous SingularityLab.MatrixODE.controlKP ∧
  (∀ (t : ℝ), (SingularityLab.MatrixODE.controlKP t).transpose = SingularityLab.MatrixODE.controlKP t) ∧
    SingularityLab.MatrixODE.controlKP 0 ≠ 0 ∧
      (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun t => (SingularityLab.MatrixODE.controlKP t).trace) ∧
        ¬∀ (t : ℝ), 0 ≤ (SingularityLab.MatrixODE.controlKP t).trace
```

#### `SingularityLab.MatrixODE.controlQ.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.MatrixODE.controlQ t =
    2 * SingularityLab.MatrixODE.plateau t - SingularityLab.MatrixODE.plateau (t - 5)
```

#### `SingularityLab.MatrixODE.not_forall_fullLine_imp_forwardHalf`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬∀ (r : ℝ → ℝ),
    Continuous r →
      SingularityLab.MatrixODE.PlateauAverageNonneg r → SingularityLab.MatrixODE.ForwardHalfPlateauAverage r
```

#### `SingularityLab.MatrixODE.hasCompactSupport_plateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  HasCompactSupport SingularityLab.MatrixODE.plateau
```

#### `SingularityLab.MatrixODE.halfQ_controlP_ge`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a R : ℝ}, 0 < R → R - 8 ≤ SingularityLab.MatrixODE.halfQ SingularityLab.MatrixODE.controlP a R
```

#### `SingularityLab.MatrixODE.controlP_eq_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t : ℝ}, 2 ≤ |t| → SingularityLab.MatrixODE.controlP t = 1
```

#### `SingularityLab.MatrixODE.controlKP_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), (SingularityLab.MatrixODE.controlKP t).transpose = SingularityLab.MatrixODE.controlKP t
```

#### `SingularityLab.MatrixODE.halfQ_controlQ_three`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {R : ℝ},
  4 ≤ R →
    SingularityLab.MatrixODE.halfQ SingularityLab.MatrixODE.controlQ 3 R =
      -∫ (t : ℝ) in -2..2, SingularityLab.MatrixODE.plateau t
```

#### `SingularityLab.MatrixODE.integral_plateau_le_four`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {a b : ℝ}, a ≤ b → ∫ (t : ℝ) in a..b, SingularityLab.MatrixODE.plateau t ≤ 4
```

#### `SingularityLab.MatrixODE.controlP`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.MatrixODE.continuous_controlKP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Continuous SingularityLab.MatrixODE.controlKP
```

#### `SingularityLab.MatrixODE.controlKP_exists_neg_index`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∃ a b,
  a ≤ b ∧
    ∃ V V',
      (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) ∧
        (∀ t ∈ Set.Icc a b, ContinuousAt V' t) ∧
          V a = 0 ∧ V b = 0 ∧ SingularityLab.MatrixODE.indexForm SingularityLab.MatrixODE.controlKP V V' a b < 0
```

#### `SingularityLab.MatrixODE.controlP_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.MatrixODE.controlP (-t) = SingularityLab.MatrixODE.controlP t
```

#### `SingularityLab.MatrixODE.contDiff_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ (↑⊤) SingularityLab.MatrixODE.controlP
```

#### `SingularityLab.MatrixODE.controlKP`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → Matrix (Fin 2) (Fin 2) ℝ
```

#### `SingularityLab.MatrixODE.not_forwardHalf_controlQ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬SingularityLab.MatrixODE.ForwardHalfPlateauAverage SingularityLab.MatrixODE.controlQ
```

#### `SingularityLab.MatrixODE.fullLine_not_forwardHalf`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.MatrixODE.PlateauAverageNonneg SingularityLab.MatrixODE.controlQ ∧
  ¬SingularityLab.MatrixODE.ForwardHalfPlateauAverage SingularityLab.MatrixODE.controlQ
```

#### `SingularityLab.MatrixODE.continuous_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Continuous SingularityLab.MatrixODE.controlP
```

#### `SingularityLab.MatrixODE.not_hasCompactSupport_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬HasCompactSupport SingularityLab.MatrixODE.controlP
```

#### `SingularityLab.MatrixODE.controlP.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), SingularityLab.MatrixODE.controlP t = 1 - 2 * SingularityLab.MatrixODE.plateau t
```

#### `SingularityLab.MatrixODE.controlP_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.MatrixODE.controlP 0 = -1
```

#### `SingularityLab.MatrixODE.halfline_scalar_strictness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ (↑⊤) SingularityLab.MatrixODE.controlP ∧
  ¬HasCompactSupport SingularityLab.MatrixODE.controlP ∧
    SingularityLab.MatrixODE.controlP 0 = -1 ∧
      SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage SingularityLab.MatrixODE.controlP ∧
        ¬∀ (t : ℝ), 0 ≤ SingularityLab.MatrixODE.controlP t
```

#### `SingularityLab.MatrixODE.not_nonneg_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ¬∀ (t : ℝ), 0 ≤ SingularityLab.MatrixODE.controlP t
```

#### `SingularityLab.MatrixODE.controlKP_trace`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ), (SingularityLab.MatrixODE.controlKP t).trace = SingularityLab.MatrixODE.controlP t
```

#### `SingularityLab.MatrixODE.forwardHalf_controlP`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.MatrixODE.ForwardHalfPlateauAverage SingularityLab.MatrixODE.controlP
```

### 模块 `SingularityLab.Geometry.NullHalfAverage`（18 项）

#### `SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.nullPlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.NullHalfLinePlateauAverage → S.NullPlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_halfavg_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
      ∀ {a t₁ : ℝ},
        a ∈ I →
          a < t₁ →
            Set.Ici t₁ ⊆ I →
              (∀ (j : Fin 2), J j a = 0) →
                (∀ (j : Fin 2), S.covDA γ (J j) a = e j a) →
                  (S.jacobiMatA γ e J t₁).det ≠ 0 →
                    SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) < 0 →
                      (∀ (ε : ℝ),
                          0 < ε →
                            ∃ R₀, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R → -ε ≤ SingularityLab.MatrixODE.halfQ (S.ricA γ) t₁ R) →
                        ∃ b, t₁ < b ∧ S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X},
  S.IsSpacetimeGeodesic G Set.univ →
    ∀ (c : ℝ → OpenPartialHomeomorph X E) (hc : ∀ (t : ℝ), c t ∈ atlas E X),
      (∀ (t : ℝ), G t ∈ (c t).source) →
        (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage (S.ricA G) ↔
          SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun t =>
            (S.metric (c t) ⋯).ricci (↑(c t) (G t)) (deriv (fun s => ↑(c t) (G s)) t) (deriv (fun s => ↑(c t) (G s)) t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_comp_affine_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (G : ℝ → X) {c : ℝ},
  c ≠ 0 →
    ∀ (b : ℝ),
      SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
        SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage (S.ricA G)
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage`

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

#### `SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.NullRicciConvergence → S.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.TimelikePlateauAverage → S.NullHalfLinePlateauAverage → S.CausalGeneric → S.AllCausalGeodesicsConjugate
```

#### `SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_fullavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.TimelikePlateauAverage → S.NullPlateauAverage → S.CausalGeneric → ∀ (p : X), S.StronglyCausalAt p
```

#### `SingularityLab.Geometry.LorentzSpacetime.null_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X},
  S.IsSpacetimeGeodesic G Set.univ →
    (∀ (t : ℝ), S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
      (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) →
        ∀ {c : ℝ},
          0 < c →
            ∀ (b : ℝ),
              S.IsSpacetimeGeodesic (fun s => G (c * s + b)) Set.univ ∧
                (∀ (s : ℝ), S.CCone (G (c * s + b)) (SingularityLab.Geometry.vel (fun u => G (c * u + b)) s)) ∧
                  ∀ (s : ℝ),
                    S.gA (fun u => G (c * u + b)) (SingularityLab.Geometry.vel fun u => G (c * u + b))
                        (SingularityLab.Geometry.vel fun u => G (c * u + b)) s =
                      0
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage`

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

#### `SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.TimelikePlateauAverage → S.NullHalfLinePlateauAverage → S.CausalGeneric → ∀ (p : X), S.StronglyCausalAt p
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null_avg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {l : ℝ → E} {e : Fin 2 → ℝ → E},
  S.IsNullFrameAlong γ l e Set.univ →
    SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA γ) →
      (∀ (a b : ℝ), a < b → ¬S.IsConjugateAlong γ Set.univ a b) → ∀ (t : ℝ), S.tidalA γ e t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.rev`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.NullHalfLinePlateauAverage → S.rev.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_halfavg_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
      ∀ {t₀ : ℝ},
        Set.Ici t₀ ⊆ I →
          (∀ (j : Fin 2), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
            (∀ (j : Fin 2), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
              (S.jacobiMatA γ e J t₀).det ≠ 0 →
                SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                  SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) < 0 →
                    (∀ (ε : ℝ),
                        0 < ε →
                          ∃ R₀, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R → -ε ≤ SingularityLab.MatrixODE.halfQ (S.ricA γ) t₀ R) →
                      ∃ b, t₀ < b ∧ (S.jacobiMatA γ e J b).det = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_pos_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (G : ℝ → X) {c : ℝ},
  0 < c →
    ∀ (b : ℝ),
      SingularityLab.MatrixODE.ForwardHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
        SingularityLab.MatrixODE.ForwardHalfPlateauAverage (S.ricA G)
```

#### `SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_neg_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (G : ℝ → X) {c : ℝ},
  c < 0 →
    ∀ (b : ℝ),
      SingularityLab.MatrixODE.ForwardHalfPlateauAverage (S.ricA fun u => G (c * u + b)) ↔
        SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun t => S.ricA G (-t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuous_ricA_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X},
  S.IsSpacetimeGeodesic G Set.univ →
    SingularityLab.Geometry.vel G 0 ≠ 0 →
      (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) → Continuous (S.ricA G)
```

#### `SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.TimelikePlateauAverage → S.NullPlateauAverage → S.CausalGeneric → S.AllCausalGeodesicsConjugate
```

### 模块 `SingularityLab.Geometry.HalfLineHP`（22 项）

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage →
        S.CausalGeneric → ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.halfline_core`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.TimelikePlateauAverage →
        S.NullHalfLinePlateauAverage → S.CausalGeneric → S.AllCausalGeodesicsConjugate ∧ ∀ (x : X), S.StronglyCausalAt x
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → IsCompact (S.EFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological → S.RicciConvergence → S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage → S.CausalGeneric → ∀ {p : X}, S.IsFutureReconvergingCone p → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      ∀ {p : X} {k : E},
        S.CCone p k →
          (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
            S.IsReconvergingDir p k → ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage →
        S.CausalGeneric → ∀ {Sg : Set X}, S.IsCompactSpacelikeHypersurface Sg → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage → S.CausalGeneric → S.HPTrappingConditionDual → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → S.IsFutureTrapped (Sg \ S.IFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → IsCompact (S.EFut {p})
```

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullPlateauAverage →
        S.CausalGeneric → ∀ {Sg : Set X}, S.IsCompactSpacelikeHypersurface Sg → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedPastTrappedSurface Sg → S.IsPastTrapped (Sg \ S.IPast Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage →
        S.CausalGeneric →
          S.HPTrappingConditionDual →
            ∃ G D,
              S.IsMaximalSpacetimeGeodesic G D ∧
                (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                  ∃ T, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ IsGLB D T ∧ ∀ t ∈ D, T < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.RicciConvergence → S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage →
        S.CausalGeneric → ∀ {Sg : Set X}, S.IsClosedPastTrappedSurface Sg → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage → S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.NullRicciConvergence → S.TimelikePlateauAverage → S.CausalGeneric → S.HPTrappingCondition → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullHalfLinePlateauAverage →
      ∀ {Sg : Set X} (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
        SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P →
          ∀ {y : SingularityLab.Geometry.LorentzSpacetime.F2},
            y ∈ P.V →
              ∀ {k : E},
                (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
                  (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
                      (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
                    (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
                      ∃ t,
                        0 ≤ t ∧
                          S.geodAt (↑P.e.symm (P.φ y))
                              ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k)
                              t ∈
                            S.IFut Sg
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.NullHalfLinePlateauAverage →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → S.IsFutureTrapped {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage →
        S.CausalGeneric →
          S.HPTrappingCondition →
            ∃ G D,
              S.IsMaximalSpacetimeGeodesic G D ∧
                (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                  ∃ T, (IsLUB D T ∧ ∀ t ∈ D, t < T) ∨ IsGLB D T ∧ ∀ t ∈ D, T < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.TimelikePlateauAverage →
      S.NullHalfLinePlateauAverage → S.CausalGeneric → ∀ {p : X}, S.IsPastReconvergingCone p → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_halfavg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.NullHalfLinePlateauAverage →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsPastReconvergingCone p → S.IsPastTrapped {p}
```

### 模块 `SingularityLab.Geometry.HalfLineHPControls`（3 项）

#### `SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.minkowski_nullPlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.NullPlateauAverage
```

#### `SingularityLab.Geometry.minkowski_halfline_curvature`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.TimelikePlateauAverage ∧
  SingularityLab.Geometry.minkowskiSpacetime.NullHalfLinePlateauAverage ∧
    ¬SingularityLab.Geometry.minkowskiSpacetime.CausalGeneric
```

### 模块 `SingularityLab.MatrixODE.TidalVanish`（28 项）

#### `SingularityLab.MatrixODE.hasDerivAt_bumpAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ r t : ℝ), HasDerivAt (SingularityLab.MatrixODE.bumpAt t₀ r) (SingularityLab.MatrixODE.bumpAt' t₀ r t) t
```

#### `SingularityLab.MatrixODE.exists_bound_deriv_plateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∃ M, 0 ≤ M ∧ ∀ (u : ℝ), |deriv SingularityLab.MatrixODE.plateau u| ≤ M
```

#### `SingularityLab.MatrixODE.indexIntegrand_smul_single`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (f f' : ℝ) (k : Fin d),
  SingularityLab.MatrixODE.indexIntegrand K (f • Pi.single k 1) (f' • Pi.single k 1) = f' ^ 2 - f ^ 2 * K k k
```

#### `SingularityLab.MatrixODE.eq_zero_of_bump_integral`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {g : ℝ → ℝ},
  Continuous g →
    ∀ {t₀ : ℝ},
      (∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∫ (t : ℝ) in t₀ - 1..t₀ + 1, SingularityLab.MatrixODE.bumpAt t₀ δ t * g t = 0) →
        g t₀ = 0
```

#### `SingularityLab.MatrixODE.contDiff_plateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ContDiff ℝ 1 SingularityLab.MatrixODE.plateau
```

#### `SingularityLab.MatrixODE.plateau_le_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), SingularityLab.MatrixODE.plateau u ≤ 1
```

#### `SingularityLab.MatrixODE.indexIntegrand_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ},
  K.transpose = K →
    ∀ (x x' y y' : Fin d → ℝ) (lam : ℝ),
      SingularityLab.MatrixODE.indexIntegrand K (x + lam • y) (x' + lam • y') =
        SingularityLab.MatrixODE.indexIntegrand K x x' + 2 * lam * (x' ⬝ᵥ y' - K.mulVec x ⬝ᵥ y) +
          lam ^ 2 * SingularityLab.MatrixODE.indexIntegrand K y y'
```

#### `SingularityLab.MatrixODE.plateau_eq_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {u : ℝ}, |u| ≤ 1 → SingularityLab.MatrixODE.plateau u = 1
```

#### `SingularityLab.MatrixODE.plateau`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ
```

#### `SingularityLab.MatrixODE.smul_single_dot`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} (a b : ℝ) (i j : Fin d), a • Pi.single i 1 ⬝ᵥ b • Pi.single j 1 = a * b * Pi.single i 1 j
```

#### `SingularityLab.MatrixODE.mulVec_smul_single_dot`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (i j : Fin d),
  K.mulVec (a • Pi.single i 1) ⬝ᵥ b • Pi.single j 1 = a * b * K j i
```

#### `SingularityLab.MatrixODE.bumpAt'_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t₀ r t : ℝ}, 0 < r → 2 * r ≤ |t - t₀| → SingularityLab.MatrixODE.bumpAt' t₀ r t = 0
```

#### `SingularityLab.MatrixODE.bumpAt_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t₀ r t : ℝ}, 0 < r → 2 * r ≤ |t - t₀| → SingularityLab.MatrixODE.bumpAt t₀ r t = 0
```

#### `SingularityLab.MatrixODE.hasVDerivAt_smul_const`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {f : ℝ → ℝ} {f' t : ℝ},
  HasDerivAt f f' t → ∀ (c : Fin d → ℝ), SingularityLab.MatrixODE.HasVDerivAt (fun s => f s • c) (f' • c) t
```

#### `SingularityLab.MatrixODE.deriv_plateau_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {u : ℝ}, |u| ≤ 1 ∨ 2 ≤ |u| → deriv SingularityLab.MatrixODE.plateau u = 0
```

#### `SingularityLab.MatrixODE.bumpAt_eq_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t₀ r t : ℝ}, 0 < r → |t - t₀| ≤ r → SingularityLab.MatrixODE.bumpAt t₀ r t = 1
```

#### `SingularityLab.MatrixODE.integral_eq_of_support`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {g : ℝ → ℝ},
  Continuous g →
    ∀ {t₀ R : ℝ},
      1 ≤ R →
        (∀ (t : ℝ), 1 ≤ |t - t₀| → g t = 0) →
          ∫ (t : ℝ) in t₀ - 2 * R..t₀ + 2 * R, g t = ∫ (t : ℝ) in t₀ - 1..t₀ + 1, g t
```

#### `SingularityLab.MatrixODE.plateau_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {u : ℝ}, 2 ≤ |u| → SingularityLab.MatrixODE.plateau u = 0
```

#### `SingularityLab.MatrixODE.continuous_bumpAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ r : ℝ), Continuous (SingularityLab.MatrixODE.bumpAt t₀ r)
```

#### `SingularityLab.MatrixODE.plateau_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), 0 ≤ SingularityLab.MatrixODE.plateau u
```

#### `SingularityLab.MatrixODE.continuous_deriv_plateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Continuous (deriv SingularityLab.MatrixODE.plateau)
```

#### `SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    (∀ (t : ℝ), (K t).transpose = K t) →
      (∀ (t : ℝ), 0 ≤ (K t).trace) →
        (∀ (a b : ℝ),
            a ≤ b →
              ∀ (V V' : ℝ → Fin d → ℝ),
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b) →
          ∀ (t₀ : ℝ), K t₀ = 0
```

#### `SingularityLab.MatrixODE.bumpAt'.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ r t : ℝ), SingularityLab.MatrixODE.bumpAt' t₀ r t = deriv SingularityLab.MatrixODE.plateau ((t - t₀) / r) / r
```

#### `SingularityLab.MatrixODE.continuous_bumpAt'`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ r : ℝ), Continuous (SingularityLab.MatrixODE.bumpAt' t₀ r)
```

#### `SingularityLab.MatrixODE.differentiable_plateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Differentiable ℝ SingularityLab.MatrixODE.plateau
```

#### `SingularityLab.MatrixODE.bumpAt'`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.bumpAt`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ℝ → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.bumpAt'_eq_zero_of_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {t₀ r t : ℝ}, 0 < r → |t - t₀| ≤ r → SingularityLab.MatrixODE.bumpAt' t₀ r t = 0
```

### 模块 `SingularityLab.MatrixODE.PlateauAverage`（13 项）

#### `SingularityLab.MatrixODE.PlateauAverageNonneg`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → ℝ) → Prop
```

#### `SingularityLab.MatrixODE.plateauQ.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) (t₀ R : ℝ),
  SingularityLab.MatrixODE.plateauQ r t₀ R =
    ∫ (t : ℝ) in t₀ - 2 * R..t₀ + 2 * R, SingularityLab.MatrixODE.bumpAt t₀ R t ^ 2 * r t
```

#### `SingularityLab.MatrixODE.plateauAverageNonneg_comp_affine_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {a : ℝ},
  a ≠ 0 →
    ∀ (b : ℝ),
      (SingularityLab.MatrixODE.PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b)) ↔
        SingularityLab.MatrixODE.PlateauAverageNonneg r
```

#### `SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    (∀ (t : ℝ), (K t).transpose = K t) →
      (SingularityLab.MatrixODE.PlateauAverageNonneg fun t => (K t).trace) →
        (∀ (a b : ℝ),
            a ≤ b →
              ∀ (V V' : ℝ → Fin d → ℝ),
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b) →
          ∀ (t₀ : ℝ), K t₀ = 0
```

#### `SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg_via_avg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    (∀ (t : ℝ), (K t).transpose = K t) →
      (∀ (t : ℝ), 0 ≤ (K t).trace) →
        (∀ (a b : ℝ),
            a ≤ b →
              ∀ (V V' : ℝ → Fin d → ℝ),
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b) →
          ∀ (t₀ : ℝ), K t₀ = 0
```

#### `SingularityLab.MatrixODE.sum_indexForm_wide_le`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    ∀ {M : ℝ},
      (∀ (u : ℝ), |deriv SingularityLab.MatrixODE.plateau u| ≤ M) →
        ∀ (t₀ : ℝ) {R : ℝ},
          0 < R →
            ∑ k,
                SingularityLab.MatrixODE.indexForm K (fun t => SingularityLab.MatrixODE.bumpAt t₀ R t • Pi.single k 1)
                  (fun t => SingularityLab.MatrixODE.bumpAt' t₀ R t • Pi.single k 1) (t₀ - 2 * R) (t₀ + 2 * R) ≤
              4 * ↑d * M ^ 2 / R - SingularityLab.MatrixODE.plateauQ (fun t => (K t).trace) t₀ R
```

#### `SingularityLab.MatrixODE.plateauQ_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) {a : ℝ},
  a ≠ 0 →
    ∀ (b s₀ R : ℝ),
      SingularityLab.MatrixODE.plateauQ (fun s => a ^ 2 * r (a * s + b)) s₀ R =
        |a| * SingularityLab.MatrixODE.plateauQ r (a * s₀ + b) (|a| * R)
```

#### `SingularityLab.MatrixODE.PlateauAverageNonneg.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ},
  SingularityLab.MatrixODE.PlateauAverageNonneg r →
    ∀ {a : ℝ}, a ≠ 0 → ∀ (b : ℝ), SingularityLab.MatrixODE.PlateauAverageNonneg fun s => a ^ 2 * r (a * s + b)
```

#### `SingularityLab.MatrixODE.continuous_indexIntegrand_bump`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {d : ℕ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ},
  Continuous K →
    ∀ (t₀ R : ℝ) (c : Fin d → ℝ),
      Continuous fun t =>
        SingularityLab.MatrixODE.indexIntegrand (K t) (SingularityLab.MatrixODE.bumpAt t₀ R t • c)
          (SingularityLab.MatrixODE.bumpAt' t₀ R t • c)
```

#### `SingularityLab.MatrixODE.plateauAverageNonneg_of_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ}, (∀ (t : ℝ), 0 ≤ r t) → SingularityLab.MatrixODE.PlateauAverageNonneg r
```

#### `SingularityLab.MatrixODE.plateauQ`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (ℝ → ℝ) → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.bumpAt.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t₀ r t : ℝ), SingularityLab.MatrixODE.bumpAt t₀ r t = SingularityLab.MatrixODE.plateau ((t - t₀) / r)
```

#### `SingularityLab.MatrixODE.plateau_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u : ℝ), SingularityLab.MatrixODE.plateau (-u) = SingularityLab.MatrixODE.plateau u
```

### 模块 `SingularityLab.Geometry.ReconvergingCone`（23 项）

#### `SingularityLab.Geometry.LorentzSpacetime.rev_geodAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.rev.geodAt = S.geodAt
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodDom_eq_univ`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    ∀ {p : X} {k : E},
      S.CCone p k →
        S.geodDom p k = Set.univ ∧ ∀ (t : ℝ), S.CCone (S.geodAt p k t) (SingularityLab.Geometry.vel (S.geodAt p k) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.RicciConvergence →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsPastReconvergingCone p → S.IsPastTrapped {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → IsCompact (S.EFut {p})
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.RicciConvergence →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → S.IsFutureTrapped {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.unitNullCone`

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → X → Set E
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.NullRicciConvergence →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsPastReconvergingCone p → S.IsPastTrapped {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      ∀ {p : X} {k : E},
        S.CCone p k →
          (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
            S.IsReconvergingDir p k → ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone`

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

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_unitNullCone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (p : X),
  IsCompact (SingularityLab.Geometry.LorentzSpacetime.unitNullCone p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.rev`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.RicciConvergence → S.rev.RicciConvergence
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

#### `SingularityLab.Geometry.LorentzSpacetime.rev_geodDom`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.rev.geodDom = S.geodDom
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    (∀ (x : X), S.StronglyCausalAt x) →
      ∀ {p : X},
        (∀ (k : E),
            S.CCone p k → (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p}) →
          IsCompact (S.EFut {p})
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.IsCausallyComplete →
      S.NullRicciConvergence →
        (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → S.IsFutureTrapped {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.rev`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.IsCausallyComplete → S.rev.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricci_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 4)] (M : SingularityLab.Geometry.LorentzMetric E) (x v : E),
  M.ricci x (-v) (-v) = M.ricci x v v
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone`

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir`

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

#### `SingularityLab.Geometry.LorentzSpacetime.unitNullCone.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (p : X),
  SingularityLab.Geometry.LorentzSpacetime.unitNullCone p =
    {k | ‖k‖ = 1 ∧ (((S.met p).g (↑(chartAt E p) p)) k) k = 0 ∧ (((S.met p).g (↑(chartAt E p) p)) (S.timeAt p)) k ≤ 0}
```

#### `SingularityLab.Geometry.LorentzSpacetime.cCone_of_unitNullCone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {k : E},
  k ∈ SingularityLab.Geometry.LorentzSpacetime.unitNullCone p → S.CCone p k
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      ∀ {p : X} {k : E},
        S.CCone p k →
          (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
            S.IsReconvergingDir p k → ∃ t, 0 ≤ t ∧ S.geodAt p k t ∈ S.IFut {p}
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {p : X}, S.IsFutureReconvergingCone p → IsCompact (S.EFut {p})
```

### 模块 `SingularityLab.Geometry.TrappedSurface`（20 项）

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → S.IsFutureTrapped (Sg \ S.IFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      ∀ {Sg : Set X} (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
        SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P →
          ∀ {y : SingularityLab.Geometry.LorentzSpacetime.F2},
            y ∈ P.V →
              ∀ {k : E},
                (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
                  (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
                      (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
                    (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
                      ∃ t,
                        0 ≤ t ∧
                          S.geodAt (↑P.e.symm (P.φ y))
                              ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k)
                              t ∈
                            S.IFut Sg
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch`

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
                      (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                        {Sg : Set X} → S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2 → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    (∀ (x : X), S.StronglyCausalAt x) →
      ∀ {Sg : Set X},
        S.IsClosedTrappedSurface Sg →
          (∀ (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
              SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P →
                ∀ {y : SingularityLab.Geometry.LorentzSpacetime.F2},
                  y ∈ P.V →
                    ∀ {k : E},
                      (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
                        (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
                            (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
                          (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
                            ∃ t,
                              0 ≤ t ∧
                                S.geodAt (↑P.e.symm (P.φ y))
                                    ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y)))
                                        (↑P.e.symm (P.φ y)))
                                      k)
                                    t ∈
                                  S.IFut Sg) →
            IsCompact (S.EFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → IsCompact (S.EFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.unitNullBundle`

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
                        {Sg : Set X} →
                          S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2 →
                            SingularityLab.Geometry.LorentzSpacetime.F2 →
                              ℝ → Set (SingularityLab.Geometry.LorentzSpacetime.F2 × E)
```

#### `SingularityLab.Geometry.LorentzSpacetime.F2`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  Type
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedPastTrappedSurface Sg → S.IsPastTrapped (Sg \ S.IPast Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_surfaceJacobiData`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=2 deepTermTruncation=no proofArgs=2 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Sg : Set X}
  (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2)
  {y : SingularityLab.Geometry.LorentzSpacetime.F2},
  y ∈ P.V →
    ∀ {k : E},
      (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
        k ≠ 0 →
          (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
              (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
            ∃ l f u J,
              SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData P.φ P.V y k
                (S.geodAt (↑P.e.symm (P.φ y))
                  ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k))
                (S.geodDom (↑P.e.symm (P.φ y))
                  ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k))
                l f u J
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.bundle_facts`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Sg : Set X}
  (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2)
  {y₀ : SingularityLab.Geometry.LorentzSpacetime.F2} {r : ℝ},
  Metric.closedBall y₀ r ⊆ P.V →
    ∀ {n : SingularityLab.Geometry.LorentzSpacetime.F2 × E},
      n ∈ P.unitNullBundle y₀ r →
        n.1 ∈ P.V ∧
          (((S.metric P.e ⋯).g (P.φ n.1)) n.2) n.2 = 0 ∧
            (((S.metric P.e ⋯).g (P.φ n.1)) (S.timeField P.e ⋯ (P.φ n.1))) n.2 < 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) → ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → IsCompact (S.EFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedTrappedSurface Sg → S.IsFutureTrapped (Sg \ S.IFut Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.cCone_trD`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Sg : Set X}
  (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2)
  {y : SingularityLab.Geometry.LorentzSpacetime.F2},
  y ∈ P.V →
    ∀ {k : E},
      (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
        (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
          S.CCone (↑P.e.symm (P.φ y))
            ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.unitNullBundle.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=3 deepTermTruncation=no proofArgs=3 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Sg : Set X}
  (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2)
  (y₀ : SingularityLab.Geometry.LorentzSpacetime.F2) (r : ℝ),
  P.unitNullBundle y₀ r =
    {n |
      n.1 ∈ Metric.closedBall y₀ r ∧
        ‖n.2‖ = 1 ∧
          (((S.metric P.e ⋯).g (P.φ n.1)) n.2) n.2 = 0 ∧
            (((S.metric P.e ⋯).g (P.φ n.1)) (S.timeField P.e ⋯ (P.φ n.1))) n.2 ≤ 0}
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.RicciConvergence →
      (∀ (x : X), S.StronglyCausalAt x) →
        ∀ {Sg : Set X}, S.IsClosedPastTrappedSurface Sg → S.IsPastTrapped (Sg \ S.IPast Sg)
```

#### `SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.isCompact_unitNullBundle`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Sg : Set X}
  (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2)
  {y₀ : SingularityLab.Geometry.LorentzSpacetime.F2} {r : ℝ},
  Metric.closedBall y₀ r ⊆ P.V → IsCompact (P.unitNullBundle y₀ r)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=4 deepTermTruncation=no proofArgs=4 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsCausallyComplete →
    S.NullRicciConvergence →
      ∀ {Sg : Set X} (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
        SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P →
          ∀ {y : SingularityLab.Geometry.LorentzSpacetime.F2},
            y ∈ P.V →
              ∀ {k : E},
                (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
                  (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
                      (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
                    (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
                      ∃ t,
                        0 ≤ t ∧
                          S.geodAt (↑P.e.symm (P.φ y))
                              ((SingularityLab.Geometry.trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k)
                              t ∈
                            S.IFut Sg
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData.matA_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {φ : SingularityLab.Geometry.LorentzSpacetime.F2 → E} {V : Set SingularityLab.Geometry.LorentzSpacetime.F2}
  {y₀ : SingularityLab.Geometry.LorentzSpacetime.F2} {k₀ : E} {γ : ℝ → X} {I : Set ℝ} {l : ℝ → E} {f : Fin 2 → ℝ → E}
  {u : Fin 2 → SingularityLab.Geometry.LorentzSpacetime.F2} {J : Fin 2 → ℝ → E},
  SingularityLab.Geometry.LorentzSpacetime.SurfaceJacobiData φ V y₀ k₀ γ I l f u J →
    S.jacobiMatA γ f J 0 = 1 ∧
      (S.jacobiMatA' γ f J 0 = Matrix.of fun i j => -S.secondFFv φ y₀ k₀ (u j) (u i)) ∧
        ∀ (j : Fin 2), S.gA γ (SingularityLab.Geometry.vel γ) (J j) 0 = 0
```

## 2. 全库默认打印中的 `⋯` 逐项分类（105 个公开常量）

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

## 3. 审计日志尾段原文（按模块归属的依赖检查 `[dep]`/`SG-DEP`/`SG-DEP-PRIVATE`；SG-06 结果的 `#print axioms`；SG-06 定义与沿用的 SG-04/SG-05 触发/假设谓词的深层 `#print`；最终 SG-06 根与主引理的 `pp.all` 类型；半线/全线平均条件、触发谓词、完备性定义的 `pp.all` `#print`）

该段共 0 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep] SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_neg_iff: 11 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff: 13 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.forwardHalfPlateauAverage_of_nonneg: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ_comp_affine_neg: 8 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ.eq_1: 6 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.exists_det_zero_of_forwardHalf: 66 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_of_nonneg: 9 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_neg_iff: 14 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg: 19 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_pos_iff: 10 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.exists_det_zero_of_halfAvg: 64 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.plateauQ_eq_halfQ_add: 15 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.ForwardHalfPlateauAverage: 6 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.sum_indexForm_half_le: 17 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous: 20 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ_comp_affine_pos: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ: 5 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.bumpAt_neg: 5 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.tidal_eq_zero_of_index_twoSided: 51 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.ForwardHalfPlateauAverage.comp_pos: 9 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP.eq_1: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP_zero_ne_zero: 10 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.twoSidedHalf_controlP: 28 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfline_matrix_strictness: 40 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlQ.eq_1: 6 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.not_forall_fullLine_imp_forwardHalf: 35 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.hasCompactSupport_plateau: 5 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ_controlP_ge: 21 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlP_eq_one: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP_symm: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfQ_controlQ_three: 18 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.integral_plateau_le_four: 11 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlP: 4 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.continuous_controlKP: 10 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP_exists_neg_index: 75 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlP_neg: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.contDiff_controlP: 6 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP: 6 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.not_forwardHalf_controlQ: 22 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.fullLine_not_forwardHalf: 32 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.continuous_controlP: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.not_hasCompactSupport_controlP: 8 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlP.eq_1: 5 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlP_zero: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.halfline_scalar_strictness: 35 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.not_nonneg_controlP: 8 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.controlKP_trace: 7 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.MatrixODE.forwardHalf_controlP: 23 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.nullPlateauAverage: 385 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.conjugate_of_halfavg_null_along: 450 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_iff_chart: 218 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_comp_affine_iff: 129 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage: 137 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg: 624 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_fullavg: 1184 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.null_comp_affine: 126 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage: 136 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_halfavg: 1199 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null_avg: 505 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.rev: 174 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_halfavg_along: 436 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_pos_iff: 126 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_neg_iff: 127 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.continuous_ricA_null: 351 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg: 609 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg: 1645 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.halfline_core: 1199 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_halfavg: 1232 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_halfavg: 1504 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg: 797 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg: 1523 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual: 1677 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg: 1255 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_halfavg: 1139 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg: 1508 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_halfavg: 1286 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness: 1684 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg: 1660 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline: 1685 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg: 895 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_halfavg: 1143 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness: 1692 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg: 1519 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_halfavg: 1175 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit: 846 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
[dep] SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit: 791 project constants traversed (0 outside the SingularityLab namespace); none of the forbidden
SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace (private: [_private.SingularityLab.Scalar.Example.0.SingularityLab.Scalar.Example.hasDerivAt_one_sub]); namespace-prefix traversal visits 6
SG-DEP PASS: 119 checked constants (all constants of the 4 SG-06 modules except 4 comparison results, plus the 2 split lemmas) have no dependency on 23 forbidden constants [SingularityLab.Geometry.LorentzSpacetime.RicciConvergence,
 SingularityLab.Geometry.LorentzSpacetime.TimelikeRicciConvergence,
 SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence,
 SingularityLab.Geometry.LorentzSpacetime.ricciConvergence_iff_timelike,
 SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg,
 SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg_via_avg,
 SingularityLab.MatrixODE.matrix_budget_focusing,
 SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_timelike,
 SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null,
 SingularityLab.Geometry.LorentzSpacetime.focusing_null_along,
 SingularityLab.Geometry.LorentzSpacetime.focusing_timelike_along,
 SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_null_along,
 SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_along,
 SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_ncc,
 SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal,
 SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_ncc,
 SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging,
 SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc,
 SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped,
 SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc,
 SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point,
 SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_avg,
 SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_complete]; 0 off-namespace project constants traversed in total; 7 positive controls OK
'SingularityLab.MatrixODE.halfQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.ForwardHalfPlateauAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.forwardHalfPlateauAverage_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.bumpAt_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.plateauQ_eq_halfQ_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.halfQ_comp_affine_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.halfQ_comp_affine_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.ForwardHalfPlateauAverage.comp_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.forwardHalfPlateauAverage_comp_neg_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.sum_indexForm_half_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.exists_det_zero_of_halfAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.exists_det_zero_of_forwardHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.tidal_eq_zero_of_index_twoSided' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.tidal_eq_zero_of_index_nonneg_via_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.halfQ_controlQ_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.not_forwardHalf_controlQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.fullLine_not_forwardHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.not_forall_fullLine_imp_forwardHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.MatrixODE.hasCompactSupport_plateau' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.integral_plateau_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.contDiff_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.continuous_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlP_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlP_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlP_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.not_nonneg_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.not_hasCompactSupport_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.halfQ_controlP_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.forwardHalf_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.twoSidedHalf_controlP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.halfline_scalar_strictness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlKP_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.continuous_controlKP' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlKP_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlKP_zero_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.halfline_matrix_strictness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.MatrixODE.controlKP_exists_neg_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_iff_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.twoSidedHalf_ricA_comp_affine_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.forwardHalf_ricA_comp_neg_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.null_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.rev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.continuous_ricA_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.nullPlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.tidalA_eq_zero_null_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_fullavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.exists_det_zero_null_halfavg_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.conjugate_of_halfavg_null_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_of_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_of_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_ncc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_ncc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_trapped_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_trappedSurface_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_trappedSurface_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isCompact_EFut_point_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isFutureTrapped_point_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_point_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.halfline_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastTrappedSurface_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.incomplete_of_futureReconvergingCone_halfavg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_classical_via_halfline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.average_and_halfline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.minkowski_nullHalfLinePlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.minkowski_nullPlateauAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.minkowski_halfline_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
def SingularityLab.MatrixODE.plateau : ℝ → ℝ :=
fun u => (u + 2).smoothTransition * (2 - u).smoothTransition
def SingularityLab.MatrixODE.bumpAt : ℝ → ℝ → ℝ → ℝ :=
fun t₀ r t => SingularityLab.MatrixODE.plateau ((t - t₀) / r)
def SingularityLab.MatrixODE.plateauQ : (ℝ → ℝ) → ℝ → ℝ → ℝ :=
fun r t₀ R => ∫ (t : ℝ) in t₀ - 2 * R..t₀ + 2 * R, SingularityLab.MatrixODE.bumpAt t₀ R t ^ 2 * r t
def SingularityLab.MatrixODE.PlateauAverageNonneg : (ℝ → ℝ) → Prop :=
fun r => ∀ (t₀ ε : ℝ), 0 < ε → ∃ R₀, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R → -ε ≤ SingularityLab.MatrixODE.plateauQ r t₀ R
def SingularityLab.MatrixODE.halfQ : (ℝ → ℝ) → ℝ → ℝ → ℝ :=
fun r a R => ∫ (t : ℝ) in a..a + 2 * R, SingularityLab.MatrixODE.bumpAt a R t ^ 2 * r t
def SingularityLab.MatrixODE.ForwardHalfPlateauAverage : (ℝ → ℝ) → Prop :=
fun r => ∀ (a ε : ℝ), 0 < ε → ∃ R₀, 1 ≤ R₀ ∧ ∀ (R : ℝ), R₀ ≤ R → -ε ≤ SingularityLab.MatrixODE.halfQ r a R
def SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage : (ℝ → ℝ) → Prop :=
fun r =>
  SingularityLab.MatrixODE.ForwardHalfPlateauAverage r ∧
    SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun t => r (-t)
def SingularityLab.MatrixODE.controlQ : ℝ → ℝ :=
fun t => 2 * SingularityLab.MatrixODE.plateau t - SingularityLab.MatrixODE.plateau (t - 5)
def SingularityLab.MatrixODE.controlP : ℝ → ℝ :=
fun t => 1 - 2 * SingularityLab.MatrixODE.plateau t
def SingularityLab.MatrixODE.controlKP : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
fun t => Matrix.diagonal (Pi.single 0 (SingularityLab.MatrixODE.controlP t))
def SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X),
    S.IsSpacetimeGeodesic G Set.univ →
      (∀ (t : ℝ), S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
        (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) →
          SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage (S.ricA G)
def SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X),
    S.IsSpacetimeGeodesic G Set.univ →
      (∀ (t : ℝ), S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
        (∀ (t : ℝ), S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) →
          SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA G)
def SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X),
    S.IsSpacetimeGeodesic G Set.univ →
      (∀ (t : ℝ), S.TCone (G t) (SingularityLab.Geometry.vel G t)) →
        SingularityLab.MatrixODE.PlateauAverageNonneg (S.ricA G)
def SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (x : X) (v : E),
    S.CCone x v → (((S.met x).g (↑(chartAt E x) x)) v) v = 0 → 0 ≤ (S.met x).ricci (↑(chartAt E x) x) v v
def SingularityLab.Geometry.LorentzSpacetime.ricA.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S γ t =>
  (S.met (γ t)).ricci (↑(chartAt E (γ t)) (γ t)) (SingularityLab.Geometry.vel γ t) (SingularityLab.Geometry.vel γ t)
def SingularityLab.Geometry.vel.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → E :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X] γ t =>
  deriv (fun s => ↑(chartAt E (γ t)) (γ s)) t
def SingularityLab.Geometry.LorentzSpacetime.gA.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S γ V W t =>
  (((S.met (γ t)).g (↑(chartAt E (γ t)) (γ t))) (V t)) (W t)
def SingularityLab.Geometry.LorentzSpacetime.RicciConvergence.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (x : X) (v : E), S.CCone x v → 0 ≤ (S.met x).ricci (↑(chartAt E x) x) v v
def SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X) (D : Set ℝ),
    S.IsMaximalSpacetimeGeodesic G D →
      (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
        ∃ t ∈ D, S.IsGenericAt (G t) (SingularityLab.Geometry.vel G t)
def SingularityLab.Geometry.LorentzSpacetime.IsGenericAt.{u_1, u_2} : {E : Type u_1} →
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
    [Fact (Module.finrank ℝ E = 4)] S x v =>
  (S.met x).IsGenericVec (↑(chartAt E x) x) v
def SingularityLab.Geometry.LorentzMetric.IsGenericVec.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T => ∃ a b c d, M.genTensor x T a b c d ≠ 0
def SingularityLab.Geometry.LorentzMetric.genTensor.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E → E → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T a b c d =>
  ((M.g x) T) a * M.tidalForm x T b c * ((M.g x) T) d - ((M.g x) T) b * M.tidalForm x T a c * ((M.g x) T) d -
      ((M.g x) T) a * M.tidalForm x T b d * ((M.g x) T) c +
    ((M.g x) T) b * M.tidalForm x T a d * ((M.g x) T) c
def SingularityLab.Geometry.LorentzMetric.tidalForm.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x T a b => M.Rm x a T T b
def SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X) (D : Set ℝ),
    S.IsMaximalSpacetimeGeodesic G D → (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) → D = Set.univ
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} : {E : Type u_1} →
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
  (∃ Sg, S.IsClosedTrappedSurface Sg) ∨ (∃ p, S.IsPastReconvergingCone p) ∨ ∃ Sg, S.IsCompactSpacelikeHypersurface Sg
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual.{u_1, u_2} : {E : Type u_1} →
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
  (∃ Sg, S.IsClosedPastTrappedSurface Sg) ∨ ∃ p, S.IsFutureReconvergingCone p
def SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S Sg =>
  Sg.Nonempty ∧
    IsCompact Sg ∧ ∀ x ∈ Sg, ∃ P, x ∈ P.U ∧ SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P
def SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S Sg =>
  S.rev.IsClosedTrappedSurface Sg
def SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch.{u_1, u_2} : {E : Type u_1} →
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
                      (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                        {Sg : Set X} → S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2 → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S {Sg} P =>
  ∀ y ∈ P.V,
    ∀ (k : E),
      (((S.metric P.e (SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch._proof_4 S P)).g (P.φ y))
              k)
            k =
          0 →
        (∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
            (((S.metric P.e (SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch._proof_4 S P)).g
                    (P.φ y))
                  k)
                ((fderiv ℝ P.φ y) w) =
              0) →
          (((S.metric P.e (SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch._proof_4 S P)).g
                    (P.φ y))
                  (S.timeField P.e (SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch._proof_4 S P)
                    (P.φ y)))
                k <
              0 →
            ∀ (u : Fin 2 → SingularityLab.Geometry.LorentzSpacetime.F2),
              (∀ (i j : Fin 2),
                  (((S.metric P.e
                              (SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch._proof_4 S P)).g
                          (P.φ y))
                        ((fderiv ℝ P.φ y) (u i)))
                      ((fderiv ℝ P.φ y) (u j)) =
                    if i = j then 1 else 0) →
                0 < ∑ i, S.secondFFv P.φ y k (u i) (u i)
def SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{u_1, u_2} : {E : Type u_1} →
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
  (∃ t, 0 < t ∧ t ∈ S.geodDom p k ∧ S.IsConjugateAlong (S.geodAt p k) (S.geodDom p k) 0 t) ∨
    ∃ l f J,
      S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) ∧
        (∀ (j : Fin 2), S.IsJacobiAlong (S.geodAt p k) (J j) (S.geodDom p k)) ∧
          (∀ (j : Fin 2), J j 0 = 0) ∧
            (∀ (j : Fin 2), S.covDA (S.geodAt p k) (J j) 0 = f j 0) ∧
              ∃ t₁ ∈ S.geodDom p k,
                0 < t₁ ∧
                  (S.jacobiMatA (S.geodAt p k) f J t₁).det ≠ 0 ∧
                    SingularityLab.MatrixODE.theta (S.jacobiMatA (S.geodAt p k) f J t₁)
                        (S.jacobiMatA' (S.geodAt p k) f J t₁) <
                      0
def SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (k : E), S.CCone p k → (((S.met p).g (↑(chartAt E p) p)) k) k = 0 → S.IsReconvergingDir p k
def SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone.{u_1, u_2} : {E : Type u_1} →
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
  S.rev.IsFutureReconvergingCone p
def SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S Sg =>
  Sg.Nonempty ∧ IsCompact Sg ∧ ∀ x ∈ Sg, ∃ P, x ∈ P.U
def SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (G : ℝ → X) (D : Set ℝ),
    S.IsMaximalSpacetimeGeodesic G D →
      (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
        ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁
def SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Set ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S γ I =>
  S.IsSpacetimeGeodesic γ I ∧ ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → I ⊆ J → Set.EqOn γ γ' I → J ⊆ I
def SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.{u_1, u_2} : {E : Type u_1} →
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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Set ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S γ I =>
  IsOpen I ∧
    IsPreconnected I ∧
      I.Nonempty ∧
        ∀ t ∈ I,
          ∃ e,
            ∃ (he : e ∈ atlas E X),
              ∃ K, t ∈ K ∧ K ⊆ I ∧ (∀ s ∈ K, γ s ∈ e.source) ∧ (S.metric e he).IsGeodesic (fun s => ↑e (γ s)) K
def SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} : {E : Type u_1} →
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
  ∀ (x : X), ¬S.Chron x x
def SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} : {E : Type u_1} →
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
    [Fact (Module.finrank ℝ E = 4)] S x v =>
  v ≠ 0 ∧ (((S.met x).g (↑(chartAt E x) x)) v) v ≤ 0 ∧ S.IsFutureVec x v
def SingularityLab.Geometry.LorentzSpacetime.TCone.{u_1, u_2} : {E : Type u_1} →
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
    [Fact (Module.finrank ℝ E = 4)] S x v =>
  (((S.met x).g (↑(chartAt E x) x)) v) v < 0 ∧ S.IsFutureVec x v
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_witness.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S),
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
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_halfline_dual_witness.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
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
@SingularityLab.Geometry.LorentzSpacetime.incomplete_of_trappedSurface_halfavg.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  {Sg : Set.{u_2} X}
  (hSg :
    @SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S Sg),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.incomplete_of_pastReconvergingCone_halfavg.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  {p : X}
  (hp :
    @SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S p),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_halfavg.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  {Sg : Set.{u_2} X}
  (hSg :
    @SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S Sg),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.incomplete_of_compactHypersurface_fullavg.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hnull :
    @SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  {Sg : Set.{u_2} X}
  (hSg :
    @SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S Sg),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.exit_of_trapped_normal_halfavg.{u_1,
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
  (hcomp :
    @SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  {Sg : Set.{u_2} X}
  (P :
    @SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
      (@PiLp.normedAddCommGroup.{0, 0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            PiLp.innerProductSpace._proof_1))
        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) fact_one_le_two_ennreal
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
      (@PiLp.normedSpace.{0, 0, 0}
        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
            (@AddMonoidWithOne.toNatCast.{0} ENNReal
              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
            PiLp.innerProductSpace._proof_1))
        Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) fact_one_le_two_ennreal
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.normedField
        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
  (hP :
    @SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.IsTrappedPatch.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S Sg P)
  {y : SingularityLab.Geometry.LorentzSpacetime.F2}
  (hy :
    @Membership.mem.{0, 0} SingularityLab.Geometry.LorentzSpacetime.F2
      (Set.{0} SingularityLab.Geometry.LorentzSpacetime.F2)
      (@Set.instMembership.{0} SingularityLab.Geometry.LorentzSpacetime.F2)
      (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.V.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3 inst_4
        inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
        (@PiLp.normedAddCommGroup.{0, 0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
              (@AddMonoidWithOne.toNatCast.{0} ENNReal
                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
              PiLp.innerProductSpace._proof_1))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) fact_one_le_two_ennreal
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
        (@PiLp.normedSpace.{0, 0, 0}
          (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
            (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
              (@AddMonoidWithOne.toNatCast.{0} ENNReal
                (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
              PiLp.innerProductSpace._proof_1))
          Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) fact_one_le_two_ennreal
          (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.normedField
          (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
            @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
          fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
          @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
            (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
              (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                  (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
            (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
        P)
      y)
  {k : E}
  (hk :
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
            (@SingularityLab.Geometry.LorentzSpacetime.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7
              inst_4 inst_5 inst_8 S
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P)
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.he.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P))
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P y))
          k)
        k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hkn :
    ∀ (w : SingularityLab.Geometry.LorentzSpacetime.F2),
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
            (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1
              (@SingularityLab.Geometry.LorentzSpacetime.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7
                inst_4 inst_5 inst_8 S
                (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                  inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                  (@PiLp.normedAddCommGroup.{0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    Real.normedAddCommGroup)
                  (@PiLp.normedSpace.{0, 0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    Real.normedField
                    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                  P)
                (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.he.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                  inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                  (@PiLp.normedAddCommGroup.{0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    Real.normedAddCommGroup)
                  (@PiLp.normedSpace.{0, 0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    Real.normedField
                    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                  P))
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P y))
            k)
          (@DFunLike.coe.{u_1 + 1, 1, u_1 + 1}
            (@ContinuousLinearMap.{0, 0, 0, u_1} Real Real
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
              SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.topologicalSpace.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.LorentzSpacetime.F2
                (@WithLp.instAddCommGroup.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                  (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    Real.instAddCommGroup)))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@WithLp.instModule.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real
                ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.instAddCommGroup)
                (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                  Real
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
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            SingularityLab.Geometry.LorentzSpacetime.F2 (fun (x : SingularityLab.Geometry.LorentzSpacetime.F2) => E)
            (@ContinuousLinearMap.funLike.{0, 0, 0, u_1} Real Real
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
              SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.topologicalSpace.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.LorentzSpacetime.F2
                (@WithLp.instAddCommGroup.{0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                  (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    Real.instAddCommGroup)))
              E
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
              (@WithLp.instModule.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real
                ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.instAddCommGroup)
                (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                  Real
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
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
            (@fderiv.{0, 0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
              SingularityLab.Geometry.LorentzSpacetime.F2
              (@WithLp.instAddCommGroup.{0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.instAddCommGroup))
              (@WithLp.instModule.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real
                ((i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) →
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real) i)
                (@DivisionSemiring.toSemiring.{0} Real
                  (@Semifield.toDivisionSemiring.{0} Real
                    (@Field.toSemifield.{0} Real
                      (@NormedField.toField.{0} Real
                        (@NontriviallyNormedField.toNormedField.{0} Real
                          (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField))))))
                (@Pi.addCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.instAddCommGroup)
                (@Pi.Function.module.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                  Real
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
                              (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)))))))))
              (@PiLp.topologicalSpace.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @UniformSpace.toTopologicalSpace.{0} Real
                  (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
              (@UniformSpace.toTopologicalSpace.{u_1} E
                (@PseudoMetricSpace.toUniformSpace.{u_1} E
                  (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P)
              y)
            w))
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hkf :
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
          (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1
            (@SingularityLab.Geometry.LorentzSpacetime.metric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7
              inst_4 inst_5 inst_8 S
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P)
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.he.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P))
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P y))
          (@SingularityLab.Geometry.LorentzSpacetime.timeField.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6 inst_7
            inst_4 inst_5 inst_8 S
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P)
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.he.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P)
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P y)))
        k)
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))),
  @Exists.{1} Real fun (t : Real) =>
    And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) t)
      (@Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
        (@SingularityLab.Geometry.LorentzSpacetime.IFut.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S Sg)
        (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S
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
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P))
            (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
              inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
              (@PiLp.normedAddCommGroup.{0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real.normedAddCommGroup)
              (@PiLp.normedSpace.{0, 0, 0}
                (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                    (@AddMonoidWithOne.toNatCast.{0} ENNReal
                      (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                    PiLp.innerProductSpace._proof_1))
                Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                Real.normedField
                (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                    (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                      (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                        (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
              P y))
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
            (@SingularityLab.Geometry.trD.{u_1, u_2} E inst inst_1 X inst_3
              (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                (@PiLp.normedAddCommGroup.{0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  Real.normedAddCommGroup)
                (@PiLp.normedSpace.{0, 0, 0}
                  (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                    (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                      (@AddMonoidWithOne.toNatCast.{0} ENNReal
                        (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                      PiLp.innerProductSpace._proof_1))
                  Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                  fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                  Real.normedField
                  (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                  @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                    (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                      (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                        (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                          (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                P)
              (@chartAt.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_3 inst_4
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
                    (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X
                      inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                      (@PiLp.normedAddCommGroup.{0, 0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                            PiLp.innerProductSpace._proof_1))
                        (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        fact_one_le_two_ennreal
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                        Real.normedAddCommGroup)
                      (@PiLp.normedSpace.{0, 0, 0}
                        (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                          (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                            (@AddMonoidWithOne.toNatCast.{0} ENNReal
                              (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                            PiLp.innerProductSpace._proof_1))
                        Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                        (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                        fact_one_le_two_ennreal
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.normedField
                        (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                          @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                        @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                          (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                            (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                              (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                                (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                          (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                      P))
                  (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X
                    inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                    (@PiLp.normedAddCommGroup.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                          (@AddMonoidWithOne.toNatCast.{0} ENNReal
                            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                          PiLp.innerProductSpace._proof_1))
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      fact_one_le_two_ennreal
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      Real.normedAddCommGroup)
                    (@PiLp.normedSpace.{0, 0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                          (@AddMonoidWithOne.toNatCast.{0} ENNReal
                            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                          PiLp.innerProductSpace._proof_1))
                      Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      fact_one_le_two_ennreal
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.normedField
                      (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                        @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                              (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                              (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                    P y)))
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
                  (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.e.{u_1, u_2, 0} E inst inst_1 inst_2 X
                    inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                    (@PiLp.normedAddCommGroup.{0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                          (@AddMonoidWithOne.toNatCast.{0} ENNReal
                            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                          PiLp.innerProductSpace._proof_1))
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      fact_one_le_two_ennreal
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      Real.normedAddCommGroup)
                    (@PiLp.normedSpace.{0, 0, 0}
                      (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                        (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                          (@AddMonoidWithOne.toNatCast.{0} ENNReal
                            (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                          PiLp.innerProductSpace._proof_1))
                      Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                      (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                      fact_one_le_two_ennreal
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.normedField
                      (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                        @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                              (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                        (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                          (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                            (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                              (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                    P))
                (@SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.φ.{u_1, u_2, 0} E inst inst_1 inst_2 X inst_3
                  inst_4 inst_5 inst_6 inst_7 inst_8 S Sg SingularityLab.Geometry.LorentzSpacetime.F2
                  (@PiLp.normedAddCommGroup.{0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    Real.normedAddCommGroup)
                  (@PiLp.normedSpace.{0, 0, 0}
                    (@OfNat.ofNat.{0} ENNReal (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} ENNReal (nat_lit 2)
                        (@AddMonoidWithOne.toNatCast.{0} ENNReal
                          (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} ENNReal ENNReal.instAddCommMonoidWithOne))
                        PiLp.innerProductSpace._proof_1))
                    Real (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    (fun (x : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) => Real)
                    fact_one_le_two_ennreal (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                    Real.normedField
                    (fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                      @NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) =>
                    @InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
                      (@NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
                        (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
                          (@SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
                            (@NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing))))
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
                  P y)))
            k)
          t))
@SingularityLab.Geometry.LorentzSpacetime.exit_of_reconverging_halfavg.{u_1,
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
  (hcomp :
    @SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hhalf :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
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
  (hrec :
    @SingularityLab.Geometry.LorentzSpacetime.IsReconvergingDir.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S p k),
  @Exists.{1} Real fun (t : Real) =>
    And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) t)
      (@Membership.mem.{u_2, u_2} X (Set.{u_2} X) (@Set.instMembership.{u_2} X)
        (@SingularityLab.Geometry.LorentzSpacetime.IFut.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S (@Singleton.singleton.{u_2, u_2} X (Set.{u_2} X) (@Set.instSingletonSet.{u_2} X) p))
        (@SingularityLab.Geometry.LorentzSpacetime.geodAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S p k t))
@SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_fullavg.{u_1,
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
  (hcomp :
    @SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hnull :
    @SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S),
  @SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 inst_8 S
@SingularityLab.Geometry.LorentzSpacetime.allCausalGeodesicsConjugate_of_halfavg.{u_1,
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
  (hcomp :
    @SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hnull :
    @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S),
  @SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 inst_8 S
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_average_via_halfline.{u_1,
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
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (hncc :
    @SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (havg :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.nullHalfLinePlateauAverage.{u_1,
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
  (h :
    @SingularityLab.Geometry.LorentzSpacetime.NullRicciConvergence.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S),
  @SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
    inst_5 inst_6 inst_7 inst_8 S
@SingularityLab.MatrixODE.exists_det_zero_of_halfAvg : ∀ {d : Nat}
  {A P K : Real → Matrix.{0, 0, 0} (Fin d) (Fin d) Real} {S : Set.{0} Real}
  (hSo :
    @IsOpen.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) S)
  (hSc :
    @IsPreconnected.{0} Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)) S)
  {a : Real} (hsub : @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real) (@Set.Ici.{0} Real Real.instPreorder a) S)
  (hA :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) S t →
        @SingularityLab.MatrixODE.HasMDerivAt.{0} (Fin d) A (P t) t)
  (hP :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) S t →
        @SingularityLab.MatrixODE.HasMDerivAt.{0} (Fin d) P
          (@Neg.neg.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real)
            (@Matrix.neg.{0, 0, 0} (Fin d) (Fin d) Real Real.instNeg)
            (@HMul.hMul.{0, 0, 0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real) (Matrix.{0, 0, 0} (Fin d) (Fin d) Real)
              (Matrix.{0, 0, 0} (Fin d) (Fin d) Real)
              (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid.{0, 0, 0, 0} (Fin d) (Fin d) (Fin d) Real (Fin.fintype d)
                Real.instMul Real.instAddCommMonoid)
              (K t) (A t)))
          t)
  (hK :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) S t →
        @Eq.{1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real) (@Matrix.transpose.{0, 0, 0} (Fin d) (Fin d) Real (K t)) (K t))
  (hKc :
    ∀ (t : Real),
      @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) (@Set.Ici.{0} Real Real.instPreorder a)
          t →
        @ContinuousAt.{0, 0} Real (Matrix.{0, 0, 0} (Fin d) (Fin d) Real)
          (@UniformSpace.toTopologicalSpace.{0} Real
            (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
          (@instTopologicalSpaceMatrix.{0, 0, 0} (Fin d) (Fin d) Real
            (@UniformSpace.toTopologicalSpace.{0} Real
              (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
          K t)
  (h0 :
    @Ne.{1} Real (@Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Real Real.commRing (A a))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hW0 :
    @Eq.{1} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real) (@SingularityLab.MatrixODE.wronskian d (A a) (P a))
      (@OfNat.ofNat.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real) (nat_lit 0)
        (@Zero.toOfNat0.{0} (Matrix.{0, 0, 0} (Fin d) (Fin d) Real)
          (@Matrix.zero.{0, 0, 0} (Fin d) (Fin d) Real Real.instZero))))
  (hθ :
    @LT.lt.{0} Real Real.instLT (@SingularityLab.MatrixODE.theta d (A a) (P a))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hav :
    ∀ (ε : Real),
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε →
        @Exists.{1} Real fun (R₀ : Real) =>
          And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) R₀)
            (∀ (R : Real),
              @LE.le.{0} Real Real.instLE R₀ R →
                @LE.le.{0} Real Real.instLE (@Neg.neg.{0} Real Real.instNeg ε)
                  (SingularityLab.MatrixODE.halfQ
                    (fun (t : Real) => @Matrix.trace.{0, 0} (Fin d) Real (Fin.fintype d) Real.instAddCommMonoid (K t)) a
                    R))),
  @Exists.{1} Real fun (b : Real) =>
    And (@LT.lt.{0} Real Real.instLT a b)
      (@Eq.{1} Real (@Matrix.det.{0, 0} (Fin d) (instDecidableEqFin d) (Fin.fintype d) Real Real.commRing (A b))
        (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
@SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage.plateauAverageNonneg : ∀ {r : Real → Real}
  (hr :
    ∀ (s t : Real),
      @IntervalIntegrable.{0} Real
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        (@NormedAddGroup.toENormedAddMonoid.{0} Real
          (@NormedAddCommGroup.toNormedAddGroup.{0} Real Real.normedAddCommGroup))
        r (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace) s t)
  (h : SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r), SingularityLab.MatrixODE.PlateauAverageNonneg r
SingularityLab.MatrixODE.twoSidedHalfPlateauAverage_comp_affine_iff : ∀ (r : Real → Real) {c : Real}
  (hc : @Ne.{1} Real c (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (b : Real),
  Iff
    (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun (s : Real) =>
      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) c
          (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (r
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c s) b)))
    (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage r)
SingularityLab.MatrixODE.fullLine_not_forwardHalf : And
  (SingularityLab.MatrixODE.PlateauAverageNonneg SingularityLab.MatrixODE.controlQ)
  (Not (SingularityLab.MatrixODE.ForwardHalfPlateauAverage SingularityLab.MatrixODE.controlQ))
SingularityLab.MatrixODE.halfline_scalar_strictness : And
  (@ContDiff.{0, 0, 0} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) Real
    Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    Real Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    (@WithTop.some.{0} ENat (@Top.top.{0} ENat instTopENat)) SingularityLab.MatrixODE.controlP)
  (And
    (Not
      (@HasCompactSupport.{0, 0} Real Real
        (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
        Real.instZero SingularityLab.MatrixODE.controlP))
    (And
      (@Eq.{1} Real
        (SingularityLab.MatrixODE.controlP (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (@Neg.neg.{0} Real Real.instNeg (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))))
      (And (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage SingularityLab.MatrixODE.controlP)
        (Not
          (∀ (t : Real),
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              (SingularityLab.MatrixODE.controlP t))))))
SingularityLab.MatrixODE.halfline_matrix_strictness : And
  (@Continuous.{0, 0} Real
    (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
    (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
    (@instTopologicalSpaceMatrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace)))
    SingularityLab.MatrixODE.controlKP)
  (And
    (∀ (t : Real),
      @Eq.{1}
        (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
        (@Matrix.transpose.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
          (SingularityLab.MatrixODE.controlKP t))
        (SingularityLab.MatrixODE.controlKP t))
    (And
      (@Ne.{1}
        (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
        (SingularityLab.MatrixODE.controlKP (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
        (@OfNat.ofNat.{0}
          (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
          (nat_lit 0)
          (@Zero.toOfNat0.{0}
            (Matrix.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real)
            (@Matrix.zero.{0, 0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
              (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real Real.instZero))))
      (And
        (SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage fun (t : Real) =>
          @Matrix.trace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
            (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.instAddCommMonoid
            (SingularityLab.MatrixODE.controlKP t))
        (Not
          (∀ (t : Real),
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
              (@Matrix.trace.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real
                (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real.instAddCommMonoid
                (SingularityLab.MatrixODE.controlKP t)))))))
def SingularityLab.MatrixODE.halfQ : (r : Real → Real) → (a R : Real) → Real :=
fun (r : Real → Real) (a R : Real) =>
  @intervalIntegral.{0} Real Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    (fun (t : Real) =>
      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
          (SingularityLab.MatrixODE.bumpAt a R t) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (r t))
    a
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast SingularityLab.MatrixODE.halfQ._proof_1))
        R))
    (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace)
def SingularityLab.MatrixODE.ForwardHalfPlateauAverage : (r : Real → Real) → Prop :=
fun (r : Real → Real) =>
  ∀ (a ε : Real),
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε →
      @Exists.{1} Real fun (R₀ : Real) =>
        And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) R₀)
          (∀ (R : Real),
            @LE.le.{0} Real Real.instLE R₀ R →
              @LE.le.{0} Real Real.instLE (@Neg.neg.{0} Real Real.instNeg ε) (SingularityLab.MatrixODE.halfQ r a R))
def SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage : (r : Real → Real) → Prop :=
fun (r : Real → Real) =>
  And (SingularityLab.MatrixODE.ForwardHalfPlateauAverage r)
    (SingularityLab.MatrixODE.ForwardHalfPlateauAverage fun (t : Real) => r (@Neg.neg.{0} Real Real.instNeg t))
def SingularityLab.Geometry.LorentzSpacetime.NullHalfLinePlateauAverage.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (G : Real → X),
    @SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S G (@Set.univ.{0} Real) →
      (∀ (t : Real),
          @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S (G t) (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t)) →
        (∀ (t : Real),
            @Eq.{1} Real
              (@SingularityLab.Geometry.LorentzSpacetime.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 inst_8 S G (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G)
                (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G) t)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) →
          SingularityLab.MatrixODE.TwoSidedHalfPlateauAverage
            (@SingularityLab.Geometry.LorentzSpacetime.ricA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 inst_8 S G)
def SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (G : Real → X),
    @SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S G (@Set.univ.{0} Real) →
      (∀ (t : Real),
          @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S (G t) (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t)) →
        (∀ (t : Real),
            @Eq.{1} Real
              (@SingularityLab.Geometry.LorentzSpacetime.gA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
                inst_6 inst_7 inst_8 S G (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G)
                (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G) t)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) →
          SingularityLab.MatrixODE.PlateauAverageNonneg
            (@SingularityLab.Geometry.LorentzSpacetime.ricA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 inst_8 S G)
def SingularityLab.MatrixODE.PlateauAverageNonneg : (r : Real → Real) → Prop :=
fun (r : Real → Real) =>
  ∀ (t₀ ε : Real),
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε →
      @Exists.{1} Real fun (R₀ : Real) =>
        And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) R₀)
          (∀ (R : Real),
            @LE.le.{0} Real Real.instLE R₀ R →
              @LE.le.{0} Real Real.instLE (@Neg.neg.{0} Real Real.instNeg ε) (SingularityLab.MatrixODE.plateauQ r t₀ R))
def SingularityLab.MatrixODE.plateauQ : (r : Real → Real) → (t₀ R : Real) → Real :=
fun (r : Real → Real) (t₀ R : Real) =>
  @intervalIntegral.{0} Real Real.normedAddCommGroup
    (@InnerProductSpace.toNormedSpace.{0, 0} Real Real Real.instRCLike
      (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} Real Real.normedAddCommGroup)
      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike))
    (fun (t : Real) =>
      @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@HPow.hPow.{0, 0, 0} Real Nat Real
          (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
          (SingularityLab.MatrixODE.bumpAt t₀ R t) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (r t))
    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t₀
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast SingularityLab.MatrixODE.plateauQ._proof_1))
        R))
    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₀
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast SingularityLab.MatrixODE.plateauQ._proof_1))
        R))
    (@MeasureTheory.MeasureSpace.volume.{0} Real Real.measureSpace)
def SingularityLab.MatrixODE.bumpAt : (t₀ r t : Real) → Real :=
fun (t₀ r t : Real) =>
  SingularityLab.MatrixODE.plateau
    (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub) t t₀) r)
def SingularityLab.MatrixODE.plateau : (u : Real) → Real :=
fun (u : Real) =>
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
    (Real.smoothTransition
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) u
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast SingularityLab.MatrixODE.plateau._proof_1))))
    (Real.smoothTransition
      (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
        (@OfNat.ofNat.{0} Real (nat_lit 2)
          (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast SingularityLab.MatrixODE.plateau._proof_1))
        u))
def SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (G : Real → X),
    @SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S G (@Set.univ.{0} Real) →
      (∀ (t : Real),
          @SingularityLab.Geometry.LorentzSpacetime.TCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S (G t) (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t)) →
        SingularityLab.MatrixODE.PlateauAverageNonneg
          (@SingularityLab.Geometry.LorentzSpacetime.ricA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
            inst_7 inst_8 S G)
def SingularityLab.Geometry.LorentzSpacetime.ricA.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        (γ : Real → X) → (t : Real) → Real :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
    (γ : Real → X) (t : Real) =>
  @SingularityLab.Geometry.LorentzMetric.ricci.{u_1} E inst inst_1
    (@SingularityLab.Geometry.LorentzSpacetime.met.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6 inst_7
      inst_8 S (γ t))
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
        X inst_3 inst_4 (γ t))
      (γ t))
    (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 γ t)
    (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 γ t)
def SingularityLab.Geometry.vel.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [@NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace.{u_2} X] →
          [@ChartedSpace.{u_1, u_2} E
                (@UniformSpace.toTopologicalSpace.{u_1} E
                  (@PseudoMetricSpace.toUniformSpace.{u_1} E
                    (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                      (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                X inst_2] →
            (γ : Real → X) → (t : Real) → E :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
    [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
    {X : Type u_2} [inst_2 : TopologicalSpace.{u_2} X]
    [inst_3 :
      @ChartedSpace.{u_1, u_2} E
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        X inst_2]
    (γ : Real → X) (t : Real) =>
  @deriv.{0, u_1} Real (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E
    (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
    (@NormedSpace.toModule.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)
      inst_1)
    (@UniformSpace.toTopologicalSpace.{u_1} E
      (@PseudoMetricSpace.toUniformSpace.{u_1} E
        (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
    (fun (s : Real) =>
      @OpenPartialHomeomorph.toFun'.{u_2, u_1} X E inst_2
        (@UniformSpace.toTopologicalSpace.{u_1} E
          (@PseudoMetricSpace.toUniformSpace.{u_1} E
            (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
        (@chartAt.{u_1, u_2} E
          (@UniformSpace.toTopologicalSpace.{u_1} E
            (@PseudoMetricSpace.toUniformSpace.{u_1} E
              (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
          X inst_2 inst_3 (γ t))
        (γ s))
    t
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingCondition.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  Or
    (@Exists.{u_2 + 1} (Set.{u_2} X) fun (Sg : Set.{u_2} X) =>
      @SingularityLab.Geometry.LorentzSpacetime.IsClosedTrappedSurface.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
        inst_5 inst_6 inst_7 inst_8 S Sg)
    (Or
      (@Exists.{u_2 + 1} X fun (p : X) =>
        @SingularityLab.Geometry.LorentzSpacetime.IsPastReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
          inst_5 inst_6 inst_7 inst_8 S p)
      (@Exists.{u_2 + 1} (Set.{u_2} X) fun (Sg : Set.{u_2} X) =>
        @SingularityLab.Geometry.LorentzSpacetime.IsCompactSpacelikeHypersurface.{u_1, u_2} E inst inst_1 inst_2 X
          inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S Sg))
def SingularityLab.Geometry.LorentzSpacetime.HPTrappingConditionDual.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  Or
    (@Exists.{u_2 + 1} (Set.{u_2} X) fun (Sg : Set.{u_2} X) =>
      @SingularityLab.Geometry.LorentzSpacetime.IsClosedPastTrappedSurface.{u_1, u_2} E inst inst_1 inst_2 X inst_3
        inst_4 inst_5 inst_6 inst_7 inst_8 S Sg)
    (@Exists.{u_2 + 1} X fun (p : X) =>
      @SingularityLab.Geometry.LorentzSpacetime.IsFutureReconvergingCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
        inst_5 inst_6 inst_7 inst_8 S p)
def SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (G : Real → X) (D : Set.{0} Real),
    @SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
        inst_5 inst_6 inst_7 inst_8 S G D →
      (∀ (t : Real),
          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
            @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 inst_8 S (G t)
              (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t)) →
        @Eq.{1} (Set.{0} Real) D (@Set.univ.{0} Real)
def SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (G : Real → X) (D : Set.{0} Real),
    @SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
        inst_5 inst_6 inst_7 inst_8 S G D →
      (∀ (t : Real),
          @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
            @SingularityLab.Geometry.LorentzSpacetime.CCone.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
              inst_6 inst_7 inst_8 S (G t)
              (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t)) →
        @Exists.{1} Real fun (t : Real) =>
          And (@Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t)
            (@SingularityLab.Geometry.LorentzSpacetime.IsGenericAt.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
              inst_5 inst_6 inst_7 inst_8 S (G t)
              (@SingularityLab.Geometry.vel.{u_1, u_2} E inst inst_1 X inst_3 inst_4 G t))
def SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup.{u_1} E] →
    [inst_1 :
        @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)] →
      [inst_2 :
          @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
            (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
              (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace.{u_2} X] →
            [inst_4 :
                @ChartedSpace.{u_1, u_2} E
                  (@UniformSpace.toTopologicalSpace.{u_1} E
                    (@PseudoMetricSpace.toUniformSpace.{u_1} E
                      (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
                        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
                  X inst_3] →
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
                        (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField) E inst
                        inst_1))] →
                [inst_6 : @T2Space.{u_2} X inst_3] →
                  [inst_7 : @SecondCountableTopology.{u_2} X inst_3] →
                    [inst_8 :
                        Fact
                          (@Eq.{1} Nat
                            (@Module.finrank.{0, u_1} Real E Real.semiring
                              (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
                              (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
                                (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
                            (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))] →
                      (S :
                          @SingularityLab.Geometry.LorentzSpacetime.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_6
                            inst_7 inst_4 inst_5 inst_8) →
                        Prop :=
fun {E : Type u_1} [inst : NormedAddCommGroup.{u_1} E]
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
        inst_8) =>
  ∀ (x : X),
    Not
      (@SingularityLab.Geometry.LorentzSpacetime.Chron.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
        inst_7 inst_8 S x x)
```

