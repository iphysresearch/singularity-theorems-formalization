# SG-10 完整类型附录（自动生成自 `logs/sg10_run2/audit.log`）

审计结论行：

- `SG-ELISIONS: 116 public constants with ⋯ in the default print: 110 proof arguments only, 6 with deep-term truncation (deep print logged); unresolved after pp.proofs: []`
- `SG-AUDIT PASS: 116 SingularityLab modules in the import closure, 3710 constants checked (2828 public listed); every axiom closure ⊆ [propext,`
- `SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace; namespace-prefix traversal visits 6`
- `SG-DEP PASS: tier A 194 and tier C 89 constants avoid 31 forbidden constants and the kinetic / kappa-zero tier; tier K 42 constants listed separately (4 reach pointwise/shortcut constants, allowed there); 20 independent matter definitions avoid 5 Ricci constants; 0 off-namespace project constants traversed; 97 positive controls listed`
- `SG-AUDIT-LOCAL PASS: 22 constants declared in this audit file; no axiom declarations; closures ⊆ [propext,`

省略号分类规则（由 `#sg_audit` 逐常量计算）：默认打印含 `⋯` 时，以 `pp.deepTerms true`、大 `pp.maxSteps` 重印；重印与默认打印不同即判定默认打印有**深层项（命题/数据）截断**，并在下文第 2 节给出深层完整打印；深层打印中剩余的 `⋯` 为**证明参数**（`pp.proofs`）；再加 `pp.proofs true` 的第三次打印必须不含 `⋯`（`fullPrint=0`），否则审计失败。

## 1. SG-10 新增 6 个模块与有代码改动的 0 个既有模块的全部公开声明

### 模块 `SingularityLab.Geometry.EinsteinTrace`（47 项）

#### `SingularityLab.Geometry.LorentzMetric.ricci_add_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v v' w : E),
  M.ricci x (v + v') w = M.ricci x v w + M.ricci x v' w
```

#### `SingularityLab.Geometry.LorentzMetric.formTrace.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (G B : E →L[ℝ] E →L[ℝ] ℝ),
  SingularityLab.Geometry.LorentzMetric.formTrace G B = (LinearMap.trace ℝ E) ↑(G.inverse ∘SL B)
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp_add_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v v' w : E),
  M.riemOp x (v + v') w = M.riemOp x v w + M.riemOp x v' w
```

#### `SingularityLab.Geometry.preForm_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E}
  (φ : E →L[ℝ] ℝ), (SingularityLab.Geometry.preForm E L) φ = φ ∘SL L
```

#### `SingularityLab.Geometry.pullForm_inverse_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E →L[ℝ] E →L[ℝ] ℝ},
  G.IsInvertible →
    ∀ {L : E →L[ℝ] E},
      L.IsInvertible →
        ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (u : E),
          (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L).inverse
              ((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L) u) =
            L.inverse (G.inverse (B (L u)))
```

#### `SingularityLab.Geometry.trace_pullForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ),
  G.IsInvertible →
    ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) {L : E →L[ℝ] E},
      L.IsInvertible →
        (LinearMap.trace ℝ E)
            ↑((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L).inverse ∘SL
                SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L) =
          (LinearMap.trace ℝ E) ↑(G.inverse ∘SL B)
```

#### `SingularityLab.Geometry.LorentzMetric.riemLast`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E →L[ℝ] E
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ),
  M.traceG x (c • B) = c * M.traceG x B
```

#### `SingularityLab.Geometry.LorentzMetric.pullForm_add`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B B' : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E),
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (B + B') L =
    SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L +
      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B' L
```

#### `SingularityLab.Geometry.LorentzMetric.riem_smul_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (u v w : E) (c : ℝ), M.riem x u (c • v) w = c • M.riem x u v w
```

#### `SingularityLab.Geometry.LorentzMetric.riem_add_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (u v v' w : E),
  M.riem x u (v + v') w = M.riem x u v w + M.riem x u v' w
```

#### `SingularityLab.Geometry.LorentzMetric.ricciForm`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp_smul_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w : E) (c : ℝ), M.riemOp x (c • v) w = c • M.riemOp x v w
```

#### `SingularityLab.Geometry.LorentzMetric.traceG`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ
```

#### `SingularityLab.Geometry.preForm_isInvertible`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E →L[ℝ] E},
  L.IsInvertible → (SingularityLab.Geometry.preForm E L).IsInvertible
```

#### `SingularityLab.Geometry.LorentzMetric.formTrace`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.ricciForm_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x v w : E), ((M.ricciForm x) v) w = M.ricci x v w
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E), M.traceG x 0 = 0
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_self_four`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → Module.finrank ℝ E = 4 → M.traceG x (M.g x) = 4
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_half_smul_self`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → Module.finrank ℝ E = 4 → ∀ (c : ℝ), M.traceG x (c • M.g x) = 4 * c
```

#### `SingularityLab.Geometry.LorentzMetric.formTrace_pullForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G B' : E →L[ℝ] E →L[ℝ] ℝ),
  G.IsInvertible →
    ∀ {L : E →L[ℝ] E},
      L.IsInvertible →
        SingularityLab.Geometry.LorentzMetric.formTrace (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L)
            (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B' L) =
          SingularityLab.Geometry.LorentzMetric.formTrace G B'
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp_add_last`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w w' : E),
  M.riemOp x v (w + w') = M.riemOp x v w + M.riemOp x v w'
```

#### `SingularityLab.Geometry.pullForm_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E),
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L = SingularityLab.Geometry.preForm E L ∘SL B ∘SL L
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_add`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (B B' : E →L[ℝ] E →L[ℝ] ℝ),
  M.traceG x (B + B') = M.traceG x B + M.traceG x B'
```

#### `SingularityLab.Geometry.LorentzMetric.pullForm_sub`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B B' : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E),
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (B - B') L =
    SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L -
      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B' L
```

#### `SingularityLab.Geometry.LorentzMetric.riem_apply_last`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x u v w : E), M.riem x u v w = (M.riemLast x u v) w
```

#### `SingularityLab.Geometry.pullForm_isInvertible`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E →L[ℝ] E →L[ℝ] ℝ},
  G.IsInvertible →
    ∀ {L : E →L[ℝ] E}, L.IsInvertible → (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm G L).IsInvertible
```

#### `SingularityLab.Geometry.preForm`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (E : Type u_2) →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E) → (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_self`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → M.traceG x (M.g x) = ↑(Module.finrank ℝ E)
```

#### `SingularityLab.Geometry.LorentzMetric.ricciInner`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E →ₗ[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.einsteinForm_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x v w : E),
  ((M.einsteinForm x) v) w = M.ricci x v w - M.scalarCurvature x / 2 * ((M.g x) v) w
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_sub`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (B B' : E →L[ℝ] E →L[ℝ] ℝ),
  M.traceG x (B - B') = M.traceG x B - M.traceG x B'
```

#### `SingularityLab.Geometry.LorentzMetric.ricciForm.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (x x_1 : E), x = x_1 → M.ricciForm x = M_1.ricciForm x_1
```

#### `SingularityLab.Geometry.LorentzMetric.scalarCurvature`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.scalarCurvature.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (x x_1 : E), x = x_1 → M.scalarCurvature x = M_1.scalarCurvature x_1
```

#### `SingularityLab.Geometry.LorentzMetric.einsteinForm`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.traceG.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (B : E →L[ℝ] E →L[ℝ] ℝ),
  M.traceG x B = SingularityLab.Geometry.LorentzMetric.formTrace (M.g x) B
```

#### `SingularityLab.Geometry.LorentzMetric.riemLast.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x u v : E),
  M.riemLast x u v = ((fderiv ℝ M.Γ x) u) v - ((fderiv ℝ M.Γ x) v) u + (M.Γ x) u ∘SL (M.Γ x) v - (M.Γ x) v ∘SL (M.Γ x) u
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_smul_last`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v : E) (c : ℝ) (w : E), M.ricci x v (c • w) = c * M.ricci x v w
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_smul_mid`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w : E) (c : ℝ), M.ricci x (c • v) w = c * M.ricci x v w
```

#### `SingularityLab.Geometry.LorentzMetric.ricciOuter`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E →ₗ[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.trace_conj_inv`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
  {L : E →L[ℝ] E}, L.IsInvertible → (LinearMap.trace ℝ E) ↑((L.inverse ∘SL A) ∘SL L) = (LinearMap.trace ℝ E) ↑A
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp_smul_last`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w : E) (c : ℝ), M.riemOp x v (c • w) = c • M.riemOp x v w
```

#### `SingularityLab.Geometry.LorentzMetric.einsteinForm.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E),
  M.einsteinForm x = M.ricciForm x - (M.scalarCurvature x / 2) • M.g x
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_eq_pullForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) {L : E →L[ℝ] E},
      L.IsInvertible →
        M.traceG x B =
          (LinearMap.trace ℝ E)
            ↑((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (M.g x) L).inverse ∘SL
                SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L)
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_add_last`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w w' : E),
  M.ricci x v (w + w') = M.ricci x v w + M.ricci x v w'
```

#### `SingularityLab.Geometry.LorentzMetric.pullForm_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ)
  (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E),
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (c • B) L =
    c • SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L
```

### 模块 `SingularityLab.Geometry.StressTensor`（36 项）

#### `SingularityLab.Geometry.StressTensorField.mk`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              (T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ) →
                (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                    ((T e he y) u) v = ((T e he y) v) u) →
                  (∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                        T e he y =
                          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                            (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
                            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                    SingularityLab.Geometry.StressTensorField X
```

#### `SingularityLab.Geometry.StressTensorField`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (X : Type u_3) →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Type (max u_1 u_3)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartScal.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
      y = y_1 → S.chartScal e he y = S_1.chartScal e_1 ⋯ y_1
```

#### `SingularityLab.Geometry.StressTensorField.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {X : Type u_3} {inst_2 : TopologicalSpace X}
  {inst_3 : ChartedSpace E X} {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))}
  {T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ}
  {symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T e he y) u) v = ((T e he y) v) u}
  {compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)}
  {T_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ}
  {symm_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T_1 e he y) u) v = ((T_1 e he y) v) u}
  {compat_1 :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T_1 e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T_1 e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)},
  { T := T, symm := symm, compat := compat } = { T := T_1, symm := symm_1, compat := compat_1 } → T = T_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X),
  Module.finrank ℝ E = 4 →
    ∀ {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
      y ∈ (S.metric e he).U →
        S.EinsteinEquationAt T κ Λ e he y →
          ∀ (v w : E),
            (S.metric e he).ricci y v w =
              κ * (((T.T e he y) v) w - S.traceT T e he y / 2 * (((S.metric e he).g y) v) w) +
                Λ * (((S.metric e he).g y) v) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartEinstein_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    S.chartEinstein e he y =
      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
        (S.chartEinstein e' he' (↑(SingularityLab.Geometry.transition e e') y))
        (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
```

#### `SingularityLab.Geometry.StressTensorField.noConfusionType`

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
                SingularityLab.Geometry.StressTensorField X →
                  {E' : Type u_1} →
                    [inst' : NormedAddCommGroup E'] →
                      [inst'_1 : NormedSpace ℝ E'] →
                        {X' : Type u_3} →
                          [inst'_2 : TopologicalSpace X'] →
                            [inst'_3 : ChartedSpace E' X'] →
                              [inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                SingularityLab.Geometry.StressTensorField X' → Sort u
```

#### `SingularityLab.Geometry.StressTensorField.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {X : Type u_3} →
        {inst_2 : TopologicalSpace X} →
          {inst_3 : ChartedSpace E X} →
            {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
              SingularityLab.Geometry.StressTensorField X → ℕ
```

#### `SingularityLab.Geometry.StressTensorField.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_5 : SizeOf E] [inst_6 : SizeOf X] (T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ)
  (symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T e he y) u) v = ((T e he y) v) u)
  (compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)),
  sizeOf { T := T, symm := symm, compat := compat } = 1
```

#### `SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.scalar_of_einsteinAt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X),
  Module.finrank ℝ E = 4 →
    ∀ {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
      y ∈ (S.metric e he).U → S.EinsteinEquationAt T κ Λ e he y → S.chartScal e he y = 4 * Λ - κ * S.traceT T e he y
```

#### `SingularityLab.Geometry.StressTensorField.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.StressTensorField X → Sort u} →
                (t : SingularityLab.Geometry.StressTensorField X) →
                  ((T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ) →
                      (symm :
                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                            ((T e he y) u) v = ((T e he y) v) u) →
                        (compat :
                            ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                              ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                T e he y =
                                  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                    (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
                                    (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                          motive { T := T, symm := symm, compat := compat }) →
                    motive t
```

#### `SingularityLab.Geometry.StressTensorField.compat`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (self : SingularityLab.Geometry.StressTensorField X) (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X),
  ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
    self.T e he y =
      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
        (self.T e' he' (↑(SingularityLab.Geometry.transition e e') y))
        (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
```

#### `SingularityLab.Geometry.LorentzSpacetime.EinsteinEquationAt`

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
                        SingularityLab.Geometry.StressTensorField X →
                          ℝ → ℝ → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → Prop
```

#### `SingularityLab.Geometry.StressTensorField.rec`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.StressTensorField X → Sort u} →
                ((T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ) →
                    (symm :
                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                          ((T e he y) u) v = ((T e he y) v) u) →
                      (compat :
                          ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                            ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                              T e he y =
                                SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                  (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
                                  (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                        motive { T := T, symm := symm, compat := compat }) →
                  (t : SingularityLab.Geometry.StressTensorField X) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceT`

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
                        SingularityLab.Geometry.StressTensorField X →
                          (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartScal`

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
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.einsteinAt_of_traceReversed`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X),
  Module.finrank ℝ E = 4 →
    ∀ {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
      y ∈ (S.metric e he).U →
        (∀ (v w : E),
            (S.metric e he).ricci y v w =
              κ * (((T.T e he y) v) w - S.traceT T e he y / 2 * (((S.metric e he).g y) v) w) +
                Λ * (((S.metric e he).g y) v) w) →
          S.EinsteinEquationAt T κ Λ e he y
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceT.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (T T_1 : SingularityLab.Geometry.StressTensorField X),
      T = T_1 →
        ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
          y = y_1 → S.traceT T e he y = S_1.traceT T_1 e_1 ⋯ y_1
```

#### `SingularityLab.Geometry.LorentzMetric.scalarCurvature.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E), M.scalarCurvature x = M.traceG x (M.ricciForm x)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartEinstein.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.chartEinstein e he y = (S.metric e he).einsteinForm y
```

#### `SingularityLab.Geometry.StressTensorField.symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (self : SingularityLab.Geometry.StressTensorField X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
  ((self.T e he y) u) v = ((self.T e he y) v) u
```

#### `SingularityLab.Geometry.StressTensorField.recOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.StressTensorField X → Sort u} →
                (t : SingularityLab.Geometry.StressTensorField X) →
                  ((T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ) →
                      (symm :
                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                            ((T e he y) u) v = ((T e he y) v) u) →
                        (compat :
                            ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                              ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                T e he y =
                                  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                    (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
                                    (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                          motive { T := T, symm := symm, compat := compat }) →
                    motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceT.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.traceT T e he y = (S.metric e he).traceG y (T.T e he y)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartEinstein`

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
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.StressTensorField.noConfusion`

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
                {t : SingularityLab.Geometry.StressTensorField X} →
                  {E' : Type u_1} →
                    {inst' : NormedAddCommGroup E'} →
                      {inst'_1 : NormedSpace ℝ E'} →
                        {X' : Type u_3} →
                          {inst'_2 : TopologicalSpace X'} →
                            {inst'_3 : ChartedSpace E' X'} →
                              {inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                {t' : SingularityLab.Geometry.StressTensorField X'} →
                                  E = E' →
                                    inst ≍ inst' →
                                      inst_1 ≍ inst'_1 →
                                        X = X' →
                                          inst_2 ≍ inst'_2 →
                                            inst_3 ≍ inst'_3 →
                                              inst_4 ≍ inst'_4 →
                                                t ≍ t' →
                                                  SingularityLab.Geometry.StressTensorField.noConfusionType P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.transition_mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ (he' : e' ∈ atlas E X) {y : E},
      y ∈ (SingularityLab.Geometry.transition e e').source →
        ↑(SingularityLab.Geometry.transition e e') y ∈ (S.metric e' he').U
```

#### `SingularityLab.Geometry.StressTensorField.mk.noConfusion`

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
                {T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ} →
                  {symm :
                      ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                        ((T e he y) u) v = ((T e he y) v) u} →
                    {compat :
                        ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                          ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                            T e he y =
                              SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
                                (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)} →
                      {T' : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ} →
                        {symm' :
                            ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
                              ((T' e he y) u) v = ((T' e he y) v) u} →
                          {compat' :
                              ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                                ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                  T' e he y =
                                    SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                      (T' e' he' (↑(SingularityLab.Geometry.transition e e') y))
                                      (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)} →
                            { T := T, symm := symm, compat := compat } = { T := T', symm := symm', compat := compat' } →
                              (T ≍ T' → P) → P
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartMetric_isInvertible`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) {y : E},
  y ∈ (S.metric e he).U → ((S.metric e he).g y).IsInvertible
```

#### `SingularityLab.Geometry.StressTensorField.T`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.StressTensorField X →
                (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartScal_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    S.chartScal e he y = S.chartScal e' he' (↑(SingularityLab.Geometry.transition e e') y)
```

#### `SingularityLab.Geometry.StressTensorField.T.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (self self_1 : SingularityLab.Geometry.StressTensorField X),
  self = self_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (a : e ∈ atlas E X) (a_1 a_2 : E),
      a_1 = a_2 → self.T e a a_1 = self_1.T e_1 ⋯ a_2
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceT_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) (T : SingularityLab.Geometry.StressTensorField X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    S.traceT T e he y = S.traceT T e' he' (↑(SingularityLab.Geometry.transition e e') y)
```

#### `SingularityLab.Geometry.LorentzSpacetime.einsteinForm_eq_of_at`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X),
  Module.finrank ℝ E = 4 →
    ∀ {κ Λ : ℝ} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
      y ∈ (S.metric e he).U →
        S.EinsteinEquationAt T κ Λ e he y →
          (S.metric e he).ricciForm y - (S.chartScal e he y / 2) • (S.metric e he).g y + Λ • (S.metric e he).g y =
            κ • T.T e he y
```

#### `SingularityLab.Geometry.StressTensorField.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ)
  (symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T e he y) u) v = ((T e he y) v) u)
  (compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y))
  (T_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ)
  (symm_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T_1 e he y) u) v = ((T_1 e he y) v) u)
  (compat_1 :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        T_1 e he y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            (T_1 e' he' (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)),
  ({ T := T, symm := symm, compat := compat } = { T := T_1, symm := symm_1, compat := compat_1 }) = (T = T_1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartScal.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E),
  S.chartScal e he y = (S.metric e he).scalarCurvature y
```

### 模块 `SingularityLab.Geometry.MatterConvergence`（23 项）

#### `SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X) (κ Λ : ℝ)
  (γ : ℝ → X) (t : ℝ),
  S.timelikeMatterIntegrand T κ Λ γ t =
    κ * (SingularityLab.Geometry.LorentzSpacetime.fluxT T γ t + S.traceTA T γ t / 2) - Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → ℝ → (ℝ → X) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.plateauAverageNonneg_pos_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ} {κ : ℝ},
  0 < κ →
    SingularityLab.MatrixODE.PlateauAverageNonneg r → SingularityLab.MatrixODE.PlateauAverageNonneg fun t => κ * r t
```

#### `SingularityLab.Geometry.LorentzSpacetime.plateauAverageNonneg_pos_div`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {r : ℝ → ℝ} {κ : ℝ},
  0 < κ →
    (SingularityLab.MatrixODE.PlateauAverageNonneg fun t => κ * r t) → SingularityLab.MatrixODE.PlateauAverageNonneg r
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricA_eq_timelikeMatterIntegrand`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X},
      (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
        ∀ (t : ℝ), S.ricA γ t = S.timelikeMatterIntegrand T κ Λ γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
  y ∈ (S.metric e he).U →
    ∀ {κ Λ : ℝ},
      S.EinsteinEquationAt T κ Λ e he y →
        ∀ (v : E), (((S.metric e he).g y) v) v = 0 → κ * ((T.T e he y) v) v = (S.metric e he).ricci y v v
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → S.NullMatterPlateauAverage T → S.NullPlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.implies_nullMatterPlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → S.NullPlateauAverage → S.NullMatterPlateauAverage T
```

#### `SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.implies_timelikePlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ → S.TimelikeMatterPlateauAverage T κ Λ → S.TimelikePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelikeMatter_iff_timelikePlateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ → (S.TimelikeMatterPlateauAverage T κ Λ ↔ S.TimelikePlateauAverage)
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceTA`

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
                        SingularityLab.Geometry.StressTensorField X → (ℝ → X) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricA_eq_matterTimelike`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
  y ∈ (S.metric e he).U →
    ∀ {κ Λ : ℝ},
      S.EinsteinEquationAt T κ Λ e he y →
        ∀ (v : E),
          (((S.metric e he).g y) v) v = -1 →
            (S.metric e he).ricci y v v = κ * (((T.T e he y) v) v + S.traceT T e he y / 2) - Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.plateauQ_const_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (r : ℝ → ℝ) (κ t₀ R : ℝ),
  SingularityLab.MatrixODE.plateauQ (fun t => κ * r t) t₀ R = κ * SingularityLab.MatrixODE.plateauQ r t₀ R
```

#### `SingularityLab.Geometry.LorentzSpacetime.einsteinEquation_rev_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.rev.EinsteinEquation T κ Λ ↔ S.EinsteinEquation T κ Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (T : SingularityLab.Geometry.StressTensorField X) (γ : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.fluxT T γ t =
    SingularityLab.Geometry.LorentzSpacetime.matterFormA T γ (SingularityLab.Geometry.vel γ)
      (SingularityLab.Geometry.vel γ) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.StressTensorField X → (ℝ → X) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.traceTA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (T : SingularityLab.Geometry.StressTensorField X) (γ : ℝ → X)
  (t : ℝ), S.traceTA T γ t = S.traceT T (chartAt E (γ t)) ⋯ (↑(chartAt E (γ t)) (γ t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → (S.NullMatterPlateauAverage T ↔ S.NullPlateauAverage)
```

#### `SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.implies_timelikeMatterPlateauAverage`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ → S.TimelikePlateauAverage → S.TimelikeMatterPlateauAverage T κ Λ
```

#### `SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterFormA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (T : SingularityLab.Geometry.StressTensorField X) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.matterFormA T γ V W t =
    ((T.T (chartAt E (γ t)) ⋯ (↑(chartAt E (γ t)) (γ t))) (V t)) (W t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → SingularityLab.Geometry.StressTensorField X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterFormA`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.StressTensorField X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ
```

### 模块 `SingularityLab.Geometry.MatterBudgetHP`（31 项）

#### `SingularityLab.Geometry.LorentzSpacetime.rev_traceT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X}
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y : E), S.rev.traceT T e he y = S.traceT T e he y
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      S.IsChronological →
        S.TimelikeMatterPlateauAverage T κ Λ →
          S.NullMatterPlateauAverage T → S.CausalGeneric → S.HPMatterBudgetTrappingCondition T κ → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget.implies`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      ∀ {Sg : Set X} (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
        S.hasMatterNullFiniteBudget P T κ →
          SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.HasNullFiniteBudget S P
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual.implies_finiteBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → S.HPMatterBudgetTrappingConditionDual T κ → S.HPFiniteBudgetTrappingConditionDual
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      S.IsChronological →
        S.TimelikeMatterPlateauAverage T κ Λ →
          S.NullMatterPlateauAverage T →
            S.CausalGeneric →
              S.HPMatterBudgetTrappingCondition T κ →
                ∃ G D,
                  S.IsMaximalSpacetimeGeodesic G D ∧
                    (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                      ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual_witness`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      S.IsChronological →
        S.TimelikeMatterPlateauAverage T κ Λ →
          S.NullMatterPlateauAverage T →
            S.CausalGeneric →
              S.HPMatterBudgetTrappingConditionDual T κ →
                ∃ G D,
                  S.IsMaximalSpacetimeGeodesic G D ∧
                    (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
                      ∃ T0, (IsLUB D T0 ∧ ∀ t ∈ D, t < T0) ∨ IsGLB D T0 ∧ ∀ t ∈ D, T0 < t
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_matterPointBudget_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ},
      S.IsNullFrameAlong γ l e I →
        (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ : ℝ},
            a ∈ I →
              a < t₁ →
                Set.Ici t₁ ⊆ I →
                  (∀ (j : Fin 2), J j a = 0) →
                    (∀ (j : Fin 2), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J t₁).det ≠ 0 →
                        SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget 2 T κ γ t₁
                            (SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁)) →
                          ∃ R, 0 < R ∧ ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget`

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
                        {Sg : Set X} →
                          S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2 →
                            SingularityLab.Geometry.StressTensorField X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterIndexCost`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              ℕ → SingularityLab.Geometry.StressTensorField X → ℝ → (ℝ → X) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceMatterBudget_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ → ∀ (Sg : Set X), S.TrappedSurfaceMatterBudget Sg T κ ↔ S.TrappedSurfaceFiniteBudget Sg
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null_pointwise`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X},
      (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
        ∀ (t : ℝ), κ * SingularityLab.Geometry.LorentzSpacetime.fluxT T γ t = S.ricA γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost_window`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X} {I : Set ℝ},
      (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
        ∀ {a R : ℝ},
          0 ≤ R →
            Set.Icc a (a + 2 * R) ⊆ I →
              SingularityLab.Geometry.LorentzSpacetime.matterIndexCost 2 T κ γ a R =
                SingularityLab.MatrixODE.indexCost 2 (S.ricA γ) a R
```

#### `SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget.implies_matter`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → ∀ {p : X}, S.ReconvergingFiniteBudget p → S.ReconvergingMatterBudget T κ p
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget`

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
                        Set X → SingularityLab.Geometry.StressTensorField X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null_at`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X} {t : ℝ},
      S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0 →
        κ * SingularityLab.Geometry.LorentzSpacetime.fluxT T γ t = S.ricA γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_rev_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → ∀ (p : X), S.rev.ReconvergingMatterBudget T κ p ↔ S.rev.ReconvergingFiniteBudget p
```

#### `SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget`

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
                        SingularityLab.Geometry.StressTensorField X → ℝ → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ},
      S.IsNullFrameAlong γ l e I →
        (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ R : ℝ},
            a ∈ I →
              a < t₁ →
                0 < R →
                  Set.Icc t₁ (t₁ + 2 * R) ⊆ I →
                    (∀ (j : Fin 2), J j a = 0) →
                      (∀ (j : Fin 2), S.covDA γ (J j) a = e j a) →
                        (S.jacobiMatA γ e J t₁).det ≠ 0 →
                          SingularityLab.Geometry.LorentzSpacetime.matterIndexCost 2 T κ γ t₁ R <
                              -SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) →
                            ∃ b, t₁ < b ∧ b ≤ t₁ + 2 * R ∧ S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      ∀ {γ : ℝ → X},
        (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
          ∀ (a R : ℝ),
            SingularityLab.Geometry.LorentzSpacetime.matterIndexCost 2 T κ γ a R =
              SingularityLab.MatrixODE.indexCost 2 (S.ricA γ) a R
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              ℕ → SingularityLab.Geometry.StressTensorField X → ℝ → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq_window`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  S.EinsteinEquation T κ Λ →
    ∀ {γ : ℝ → X} {I : Set ℝ},
      (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
        ∀ {a R : ℝ},
          0 ≤ R →
            Set.Icc a (a + 2 * R) ⊆ I →
              κ * SingularityLab.MatrixODE.halfQ (SingularityLab.Geometry.LorentzSpacetime.fluxT T γ) a R =
                SingularityLab.MatrixODE.halfQ (S.ricA γ) a R
```

#### `SingularityLab.Geometry.LorentzSpacetime.matterIndexCost.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (d : ℕ)
  (T : SingularityLab.Geometry.StressTensorField X) (κ : ℝ) (γ : ℝ → X) (a R : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.matterIndexCost d T κ γ a R =
    ↑d * SingularityLab.MatrixODE.plateauEnergy a R -
      κ * SingularityLab.MatrixODE.halfQ (SingularityLab.Geometry.LorentzSpacetime.fluxT T γ) a R
```

#### `SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget.implies_finiteBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ → ∀ {Sg : Set X}, S.TrappedSurfaceMatterBudget Sg T κ → S.TrappedSurfaceFiniteBudget Sg
```

#### `SingularityLab.Geometry.LorentzSpacetime.HasNullFiniteBudget.implies_matter`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      ∀ {Sg : Set X} (P : S.SpacelikePatch Sg SingularityLab.Geometry.LorentzSpacetime.F2),
        SingularityLab.Geometry.LorentzSpacetime.SpacelikePatch.HasNullFiniteBudget S P →
          S.hasMatterNullFiniteBudget P T κ
```

#### `SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → ∀ (p : X), S.ReconvergingMatterBudget T κ p ↔ S.ReconvergingFiniteBudget p
```

#### `SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget.implies`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → ∀ {p : X}, S.ReconvergingMatterBudget T κ p → S.ReconvergingFiniteBudget p
```

#### `SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      ∀ {γ : ℝ → X},
        (∀ (t : ℝ), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
          ∀ (a R : ℝ),
            κ * SingularityLab.MatrixODE.halfQ (SingularityLab.Geometry.LorentzSpacetime.fluxT T γ) a R =
              SingularityLab.MatrixODE.halfQ (S.ricA γ) a R
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ →
    S.EinsteinEquation T κ Λ →
      S.IsChronological →
        S.TimelikeMatterPlateauAverage T κ Λ →
          S.NullMatterPlateauAverage T →
            S.CausalGeneric → S.HPMatterBudgetTrappingConditionDual T κ → ¬S.IsCausallyComplete
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition.implies_finiteBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {T : SingularityLab.Geometry.StressTensorField X} {κ Λ : ℝ},
  0 < κ → S.EinsteinEquation T κ Λ → S.HPMatterBudgetTrappingCondition T κ → S.HPFiniteBudgetTrappingCondition
```

### 模块 `SingularityLab.Geometry.MatterControls`（76 项）

#### `SingularityLab.Geometry.kappa_range_counterexample`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.minkowski.ricci 0 SingularityLab.Geometry.Minkowski.kN
      SingularityLab.Geometry.Minkowski.kN =
    0 ∧
  ((-SingularityLab.Geometry.PlaneWave.cf 0 0) SingularityLab.Geometry.Minkowski.kN)
      SingularityLab.Geometry.Minkowski.kN <
    0
```

#### `SingularityLab.Geometry.LorentzMetric.nGCovect`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → (E →L[ℝ] ℝ) → ℝ
```

#### `SingularityLab.Geometry.qTwo_matter_conjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∃ R,
  0 < R ∧
    ∃ b,
      3 * Real.pi / 4 < b ∧
        b ≤ 3 * Real.pi / 4 + 2 * R ∧
          SingularityLab.Geometry.PlaneWave.pw.IsConjugateAlong SingularityLab.Geometry.PlaneWave.gamN Set.univ 0 b
```

#### `SingularityLab.Geometry.trace_neq_diagSum`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.PlaneWave.cf 0 0) ≠
  ∑ i,
    ((SingularityLab.Geometry.PlaneWave.cf 0 0) (SingularityLab.Geometry.Minkowski.ev i))
      (SingularityLab.Geometry.Minkowski.ev i)
```

#### `SingularityLab.Geometry.shearL_isInvertible`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.shearL.IsInvertible
```

#### `SingularityLab.Geometry.qTwo_traceG_du`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (z : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
          SingularityLab.Geometry.PlaneWave.contDiff_qTwo).traceG
      z (SingularityLab.Geometry.PlaneWave.cf 0 0) =
    0
```

#### `SingularityLab.Geometry.negDt_eta_ev0_kN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
    SingularityLab.Geometry.Minkowski.kN =
  -1
```

#### `SingularityLab.Geometry.shearL_not_orthogonal`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
          SingularityLab.Geometry.shearL)
        (SingularityLab.Geometry.Minkowski.ev 0))
      (SingularityLab.Geometry.Minkowski.ev 1) =
    1 ∧
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
      (SingularityLab.Geometry.Minkowski.ev 1) =
    0
```

#### `SingularityLab.Geometry.minkowski_EFE_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (v w : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.Minkowski.minkowski.ricci 0 v w -
        SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.Minkowski.minkowski.ricciForm 0) /
            2 *
          (SingularityLab.Geometry.Minkowski.eta v) w +
      1 * (SingularityLab.Geometry.Minkowski.eta v) w =
    1 * (SingularityLab.Geometry.Minkowski.eta v) w
```

#### `SingularityLab.Geometry.LorentzMetric.nGCovect.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (ω : E →L[ℝ] ℝ), M.nGCovect x ω = ω ((M.g x).inverse ω)
```

#### `SingularityLab.Geometry.qTwo_ricciForm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (z : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
          SingularityLab.Geometry.PlaneWave.contDiff_qTwo).ricciForm
      z =
    2 • SingularityLab.Geometry.PlaneWave.cf 0 0
```

#### `SingularityLab.Geometry.minkowski_traceG_eta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.Minkowski.minkowski.traceG y SingularityLab.Geometry.Minkowski.eta = 4
```

#### `SingularityLab.Geometry.shearLinv`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.E4 →L[ℝ] SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.qTwoT`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.StressTensorField SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.qTwo_kappa_flux_eq_ricA`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  2 *
      SingularityLab.Geometry.LorentzSpacetime.fluxT SingularityLab.Geometry.qTwoT
        SingularityLab.Geometry.PlaneWave.gamN t =
    SingularityLab.Geometry.PlaneWave.pw.ricA SingularityLab.Geometry.PlaneWave.gamN t
```

#### `SingularityLab.Geometry.pw_ricci_check`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (z v w : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
          SingularityLab.Geometry.PlaneWave.contDiff_qTwo).ricci
      z v w =
    2 * v 0 * w 0
```

#### `SingularityLab.Geometry.pw_ricA_eq_kappa_T`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (z : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
          SingularityLab.Geometry.PlaneWave.contDiff_qTwo).ricci
      z SingularityLab.Geometry.PlaneWave.vN SingularityLab.Geometry.PlaneWave.vN =
    2 *
      ((SingularityLab.Geometry.PlaneWave.cf 0 0) SingularityLab.Geometry.PlaneWave.vN)
        SingularityLab.Geometry.PlaneWave.vN
```

#### `SingularityLab.Geometry.negDt_kappaZero_control`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.EinsteinEquation SingularityLab.Geometry.negDtT 0 0 ∧
    SingularityLab.Geometry.minkowskiSpacetime.CCone y SingularityLab.Geometry.Minkowski.kN ∧
      (((SingularityLab.Geometry.minkowskiSpacetime.met y).g (↑(chartAt SingularityLab.Geometry.Minkowski.E4 y) y))
              SingularityLab.Geometry.Minkowski.kN)
            SingularityLab.Geometry.Minkowski.kN =
          0 ∧
        (SingularityLab.Geometry.minkowskiSpacetime.met y).ricci (↑(chartAt SingularityLab.Geometry.Minkowski.E4 y) y)
              SingularityLab.Geometry.Minkowski.kN SingularityLab.Geometry.Minkowski.kN =
            0 ∧
          ((SingularityLab.Geometry.negDtT.T (chartAt SingularityLab.Geometry.Minkowski.E4 y) ⋯
                  (↑(chartAt SingularityLab.Geometry.Minkowski.E4 y) y))
                SingularityLab.Geometry.Minkowski.kN)
              SingularityLab.Geometry.Minkowski.kN <
            0
```

#### `SingularityLab.Geometry.qTwo_chartScal_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.PlaneWave.pw.chartScal e he y = 0
```

#### `SingularityLab.Geometry.qTwo_control_scope`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.IsMaximalSpacetimeGeodesic SingularityLab.Geometry.PlaneWave.gamN Set.univ ∧
  (∀ (t : ℝ),
      SingularityLab.Geometry.PlaneWave.pw.CCone (SingularityLab.Geometry.PlaneWave.gamN t)
        (SingularityLab.Geometry.vel SingularityLab.Geometry.PlaneWave.gamN t)) ∧
    ¬SingularityLab.Geometry.PlaneWave.pw.CausalGeneric
```

#### `SingularityLab.Geometry.minkowski_dropLambda_contraction`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y u : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.Minkowski.eta u) u = -1 →
    1 *
          ((SingularityLab.Geometry.Minkowski.eta u) u +
            SingularityLab.Geometry.Minkowski.minkowski.traceG y SingularityLab.Geometry.Minkowski.eta / 2) =
        1 ∧
      SingularityLab.Geometry.Minkowski.minkowski.ricci y u u = 0 ∧
        1 *
            ((SingularityLab.Geometry.Minkowski.eta u) u +
              SingularityLab.Geometry.Minkowski.minkowski.traceG y SingularityLab.Geometry.Minkowski.eta / 2) ≠
          SingularityLab.Geometry.Minkowski.minkowski.ricci y u u
```

#### `SingularityLab.Geometry.ev_zero_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.ev 0 0 = 1
```

#### `SingularityLab.Geometry.negDt_kN_cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.CCone y SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.mink_ricciForm_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (x : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.Minkowski.minkowski.ricciForm x = 0
```

#### `SingularityLab.Geometry.shearLinv.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.shearLinv =
  ContinuousLinearMap.id ℝ SingularityLab.Geometry.Minkowski.E4 -
    (ContinuousLinearMap.proj 0).smulRight (SingularityLab.Geometry.Minkowski.ev 1)
```

#### `SingularityLab.Geometry.LorentzMetric.kineticStress`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → (E →L[ℝ] ℝ) → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.qTwo_traceT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.PlaneWave.pw.traceT SingularityLab.Geometry.qTwoT e he y = 0
```

#### `SingularityLab.Geometry.pw_T_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ((SingularityLab.Geometry.PlaneWave.cf 0 0) SingularityLab.Geometry.PlaneWave.vN)
    SingularityLab.Geometry.PlaneWave.vN =
  1
```

#### `SingularityLab.Geometry.negDt_eta_ev_one_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 1))
    (SingularityLab.Geometry.Minkowski.ev 0) =
  0
```

#### `SingularityLab.Geometry.shearL_pull_eta_ne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
    SingularityLab.Geometry.shearL ≠
  SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.shearL.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.shearL =
  ContinuousLinearMap.id ℝ SingularityLab.Geometry.Minkowski.E4 +
    (ContinuousLinearMap.proj 0).smulRight (SingularityLab.Geometry.Minkowski.ev 1)
```

#### `SingularityLab.Geometry.negDt_kN_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.kN 0 = 1
```

#### `SingularityLab.Geometry.qTwo_metric_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.PlaneWave.pw.metric e he =
    SingularityLab.Geometry.PlaneWave.metric SingularityLab.Geometry.PlaneWave.qTwo
      SingularityLab.Geometry.PlaneWave.contDiff_qTwo
```

#### `SingularityLab.Geometry.minkowski_withLambda_contraction`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (y u : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.Minkowski.eta u) u = -1 →
    1 *
          ((SingularityLab.Geometry.Minkowski.eta u) u +
            SingularityLab.Geometry.Minkowski.minkowski.traceG y SingularityLab.Geometry.Minkowski.eta / 2) -
        1 =
      SingularityLab.Geometry.Minkowski.minkowski.ricci y u u
```

#### `SingularityLab.Geometry.minkowskiT_unit`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y u : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.Minkowski.eta u) u = -1 → ((SingularityLab.Geometry.minkowskiT.T e he y) u) u = -1
```

#### `SingularityLab.Geometry.minkowskiT`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.StressTensorField SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.qTwo_EFE`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.PlaneWave.pw.EinsteinEquation SingularityLab.Geometry.qTwoT 2 0
```

#### `SingularityLab.Geometry.LorentzMetric.kineticStress.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (ω : E →L[ℝ] ℝ),
  M.kineticStress x ω = (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω - (M.nGCovect x ω / 2) • M.g x
```

#### `SingularityLab.Geometry.qTwo_matterBudget`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget 2 SingularityLab.Geometry.qTwoT 2
  SingularityLab.Geometry.PlaneWave.gamN (3 * Real.pi / 4)
  (SingularityLab.MatrixODE.theta
    (SingularityLab.Geometry.PlaneWave.pw.jacobiMatA SingularityLab.Geometry.PlaneWave.gamN
      SingularityLab.Geometry.PlaneWave.nE SingularityLab.Geometry.PlaneWave.sinJ (3 * Real.pi / 4))
    (SingularityLab.Geometry.PlaneWave.pw.jacobiMatA' SingularityLab.Geometry.PlaneWave.gamN
      SingularityLab.Geometry.PlaneWave.nE SingularityLab.Geometry.PlaneWave.sinJ (3 * Real.pi / 4)))
```

#### `SingularityLab.Geometry.negDt_EFE`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.EinsteinEquation SingularityLab.Geometry.negDtT 0 0
```

#### `SingularityLab.Geometry.eta_ev_one_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 1))
    (SingularityLab.Geometry.Minkowski.ev 1) =
  1
```

#### `SingularityLab.Geometry.minkowski_without_lambda_wrong`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.minkowski.ricci 0 (SingularityLab.Geometry.Minkowski.ev 0)
        (SingularityLab.Geometry.Minkowski.ev 0) -
      SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.Minkowski.minkowski.ricciForm 0) /
          2 *
        (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
          (SingularityLab.Geometry.Minkowski.ev 0) +
    0 *
      (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
        (SingularityLab.Geometry.Minkowski.ev 0) ≠
  1 *
    (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
      (SingularityLab.Geometry.Minkowski.ev 0)
```

#### `SingularityLab.Geometry.LorentzMetric.traceReversed_kineticStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    Module.finrank ℝ E = 4 →
      ∀ (ω : E →L[ℝ] ℝ) (v w : E),
        ((M.kineticStress x ω) v) w - M.traceG x (M.kineticStress x ω) / 2 * ((M.g x) v) w = ω v * ω w
```

#### `SingularityLab.Geometry.LorentzMetric.traceG_kineticStress`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → Module.finrank ℝ E = 4 → ∀ (ω : E →L[ℝ] ℝ), M.traceG x (M.kineticStress x ω) = -M.nGCovect x ω
```

#### `SingularityLab.Geometry.minkowski_chartScal_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.minkowskiSpacetime.chartScal e he y = 0
```

#### `SingularityLab.Geometry.qTwo_inverse_proj0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (z : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.PlaneWave.g SingularityLab.Geometry.PlaneWave.qTwo z).inverse (ContinuousLinearMap.proj 0) =
    -SingularityLab.Geometry.Minkowski.ev 1
```

#### `SingularityLab.Geometry.shearL_ev0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.shearL (SingularityLab.Geometry.Minkowski.ev 0) =
  SingularityLab.Geometry.Minkowski.ev 0 + SingularityLab.Geometry.Minkowski.ev 1
```

#### `SingularityLab.Geometry.minkowski_ricci_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (v w : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.Minkowski.minkowski.ricci 0 v w = 0
```

#### `SingularityLab.Geometry.coord_diagSum_dtdt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∑ i,
    ((SingularityLab.Geometry.PlaneWave.cf 0 0) (SingularityLab.Geometry.Minkowski.ev i))
      (SingularityLab.Geometry.Minkowski.ev i) =
  1
```

#### `SingularityLab.Geometry.eta_inverse_proj0`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.eta.inverse (ContinuousLinearMap.proj 0) = -SingularityLab.Geometry.Minkowski.ev 0
```

#### `SingularityLab.Geometry.negDt_eta_ev00`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
    (SingularityLab.Geometry.Minkowski.ev 0) =
  -1
```

#### `SingularityLab.Geometry.negDtT`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.StressTensorField SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.shearL_pull_eta`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (u v : SingularityLab.Geometry.Minkowski.E4),
  ((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
          SingularityLab.Geometry.shearL)
        u)
      v =
    -(u 0 * v 0) + (u 1 + u 0) * (v 1 + v 0) + u 2 * v 2 + u 3 * v 3
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_nonneg_of_kineticEFE`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} {κ : ℝ},
  0 ≤ κ →
    x ∈ M.U →
      Module.finrank ℝ E = 4 →
        ∀ (ω : E →L[ℝ] ℝ),
          (∀ (v w : E),
              M.ricci x v w - M.scalarCurvature x / 2 * ((M.g x) v) w + 0 * ((M.g x) v) w =
                κ * ((M.kineticStress x ω) v) w) →
            ∀ (v : E), 0 ≤ M.ricci x v v
```

#### `SingularityLab.Geometry.shear_traceG_invariant`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.formTrace
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
      SingularityLab.Geometry.shearL)
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.PlaneWave.cf 0 0)
      SingularityLab.Geometry.shearL) =
  -1
```

#### `SingularityLab.Geometry.negT_kN_negative`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ((-SingularityLab.Geometry.PlaneWave.cf 0 0) SingularityLab.Geometry.Minkowski.kN)
    SingularityLab.Geometry.Minkowski.kN <
  0
```

#### `SingularityLab.Geometry.shearL`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.E4 →L[ℝ] SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.qTwo_fluxT_gamN`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.fluxT SingularityLab.Geometry.qTwoT SingularityLab.Geometry.PlaneWave.gamN
      t =
    1
```

#### `SingularityLab.Geometry.shear_trace_eq_minkowski`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.formTrace
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
      SingularityLab.Geometry.shearL)
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.PlaneWave.cf 0 0)
      SingularityLab.Geometry.shearL) =
  SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.PlaneWave.cf 0 0)
```

#### `SingularityLab.Geometry.formTrace_eta_cf00`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.formTrace SingularityLab.Geometry.Minkowski.eta
    (SingularityLab.Geometry.PlaneWave.cf 0 0) =
  -1
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_eq_kineticSquare`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} {κ : ℝ},
  x ∈ M.U →
    Module.finrank ℝ E = 4 →
      ∀ (ω : E →L[ℝ] ℝ),
        (∀ (v w : E),
            M.ricci x v w - M.scalarCurvature x / 2 * ((M.g x) v) w + 0 * ((M.g x) v) w =
              κ * ((M.kineticStress x ω) v) w) →
          ∀ (v : E), M.ricci x v v = κ * ω v ^ 2
```

#### `SingularityLab.Geometry.minkowski_ricci_timelike_contraction`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y u : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.Minkowski.eta u) u = -1 →
    SingularityLab.Geometry.Minkowski.minkowski.ricci y u u =
      1 *
          (((SingularityLab.Geometry.minkowskiT.T e he y) u) u +
            SingularityLab.Geometry.minkowskiSpacetime.traceT SingularityLab.Geometry.minkowskiT e he y / 2) -
        1
```

#### `SingularityLab.Geometry.shearL_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (v : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.shearL v = v + v 0 • SingularityLab.Geometry.Minkowski.ev 1
```

#### `SingularityLab.Geometry.minkowski_traceT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ (e : OpenPartialHomeomorph SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (he : e ∈ atlas SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4)
  (y : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.minkowskiSpacetime.traceT SingularityLab.Geometry.minkowskiT e he y = 4
```

#### `SingularityLab.Geometry.eta_ev_zero_one`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev 0))
    (SingularityLab.Geometry.Minkowski.ev 1) =
  0
```

#### `SingularityLab.Geometry.shearL_ev1`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.shearL (SingularityLab.Geometry.Minkowski.ev 1) = SingularityLab.Geometry.Minkowski.ev 1
```

#### `SingularityLab.Geometry.minkowski_EFE_gT`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.minkowskiSpacetime.EinsteinEquation SingularityLab.Geometry.minkowskiT 1 1
```

#### `SingularityLab.Geometry.minkowski_traceG_dtdt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.PlaneWave.cf 0 0) = -1
```

#### `SingularityLab.Geometry.LorentzMetric.kineticStress_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E) (ω : E →L[ℝ] ℝ) (v w : E),
  ((M.kineticStress x ω) v) w = ω v * ω w - M.nGCovect x ω / 2 * ((M.g x) v) w
```

#### `SingularityLab.Geometry.shear_trace_ne_diagSum`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.formTrace
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm SingularityLab.Geometry.Minkowski.eta
      SingularityLab.Geometry.shearL)
    (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.PlaneWave.cf 0 0)
      SingularityLab.Geometry.shearL) ≠
  ∑ i,
    ((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.PlaneWave.cf 0 0)
          SingularityLab.Geometry.shearL)
        (SingularityLab.Geometry.Minkowski.ev i))
      (SingularityLab.Geometry.Minkowski.ev i)
```

#### `SingularityLab.Geometry.LorentzMetric.kineticStress_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (ω : E →L[ℝ] ℝ) (v w : E), ((M.kineticStress x ω) v) w = ((M.kineticStress x ω) w) v
```

#### `SingularityLab.Geometry.minkowski_scal_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.minkowski.traceG 0 (SingularityLab.Geometry.Minkowski.minkowski.ricciForm 0) = 0
```

#### `SingularityLab.Geometry.shearL_pull_dtdt`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm (SingularityLab.Geometry.PlaneWave.cf 0 0)
    SingularityLab.Geometry.shearL =
  SingularityLab.Geometry.PlaneWave.cf 0 0
```

#### `SingularityLab.Geometry.LorentzMetric.formTrace_rankOne`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] ℝ),
  SingularityLab.Geometry.LorentzMetric.formTrace G ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω) = ω (G.inverse ω)
```

#### `SingularityLab.Geometry.ev_one_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  SingularityLab.Geometry.Minkowski.ev 1 0 = 0
```

#### `SingularityLab.Geometry.negDt_kN_null`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  (SingularityLab.Geometry.Minkowski.eta SingularityLab.Geometry.Minkowski.kN) SingularityLab.Geometry.Minkowski.kN = 0
```

### 模块 `SingularityLab.Geometry.MatterKinetic`（21 项）

#### `SingularityLab.Geometry.CovectorField.noConfusionType`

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
                SingularityLab.Geometry.CovectorField X →
                  {E' : Type u_1} →
                    [inst' : NormedAddCommGroup E'] →
                      [inst'_1 : NormedSpace ℝ E'] →
                        {X' : Type u_3} →
                          [inst'_2 : TopologicalSpace X'] →
                            [inst'_3 : ChartedSpace E' X'] →
                              [inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                SingularityLab.Geometry.CovectorField X' → Sort u
```

#### `SingularityLab.Geometry.CovectorField.mk`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              (form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ) →
                (∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                    ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                      form e he y =
                        form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                          fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) →
                  SingularityLab.Geometry.CovectorField X
```

#### `SingularityLab.Geometry.CovectorField.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.CovectorField X → Sort u} →
                (t : SingularityLab.Geometry.CovectorField X) →
                  ((form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ) →
                      (compat :
                          ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                            ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                              form e he y =
                                form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                                  fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) →
                        motive { form := form, compat := compat }) →
                    motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → SingularityLab.Geometry.CovectorField X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.null_and_average`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  0 ≤ κ → S.KineticEinsteinEquation ω κ → S.NullRicciConvergence ∧ S.TimelikePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricciConvergence`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  0 ≤ κ → S.KineticEinsteinEquation ω κ → S.RicciConvergence
```

#### `SingularityLab.Geometry.CovectorField.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ)
  (compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        form e he y =
          form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
            fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
  (form_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ)
  (compat_1 :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        form_1 e he y =
          form_1 e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
            fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y),
  ({ form := form, compat := compat } = { form := form_1, compat := compat_1 }) = (form = form_1)
```

#### `SingularityLab.Geometry.CovectorField.compat`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  (self : SingularityLab.Geometry.CovectorField X) (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X),
  ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
    self.form e he y =
      self.form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
        fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y
```

#### `SingularityLab.Geometry.CovectorField.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {X : Type u_3} →
        {inst_2 : TopologicalSpace X} →
          {inst_3 : ChartedSpace E X} →
            {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
              SingularityLab.Geometry.CovectorField X → ℕ
```

#### `SingularityLab.Geometry.CovectorField.mk.noConfusion`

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
                {form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ} →
                  {compat :
                      ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                        ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                          form e he y =
                            form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                              fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y} →
                    {form' : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ} →
                      {compat' :
                          ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                            ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                              form' e he y =
                                form' e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                                  fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y} →
                        { form := form, compat := compat } = { form := form', compat := compat' } →
                          (form ≍ form' → P) → P
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.timelikeRicciConvergence`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  0 ≤ κ → S.KineticEinsteinEquation ω κ → S.TimelikeRicciConvergence
```

#### `SingularityLab.Geometry.CovectorField.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {X : Type u_3} {inst_2 : TopologicalSpace X}
  {inst_3 : ChartedSpace E X} {inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))}
  {form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ}
  {compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        form e he y =
          form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
            fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y}
  {form_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ}
  {compat_1 :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        form_1 e he y =
          form_1 e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
            fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y},
  { form := form, compat := compat } = { form := form_1, compat := compat_1 } → form = form_1
```

#### `SingularityLab.Geometry.CovectorField.recOn`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.CovectorField X → Sort u} →
                (t : SingularityLab.Geometry.CovectorField X) →
                  ((form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ) →
                      (compat :
                          ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                            ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                              form e he y =
                                form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                                  fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) →
                        motive { form := form, compat := compat }) →
                    motive t
```

#### `SingularityLab.Geometry.CovectorField.rec`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              {motive : SingularityLab.Geometry.CovectorField X → Sort u} →
                ((form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ) →
                    (compat :
                        ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
                          ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                            form e he y =
                              form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
                                fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) →
                      motive { form := form, compat := compat }) →
                  (t : SingularityLab.Geometry.CovectorField X) → motive t
```

#### `SingularityLab.Geometry.CovectorField`

other；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (X : Type u_3) →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] → Type (max u_1 u_3)
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.average_and_halfline`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  0 ≤ κ → S.KineticEinsteinEquation ω κ → S.TimelikePlateauAverage ∧ S.NullHalfLinePlateauAverage
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  0 ≤ κ → S.KineticEinsteinEquation ω κ → ∀ (x : X) (v : E), 0 ≤ (S.met x).ricci (↑(chartAt E x) x) v v
```

#### `SingularityLab.Geometry.CovectorField.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_3} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_5 : SizeOf E] [inst_6 : SizeOf X] (form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ)
  (compat :
    ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        form e he y =
          form e' he' (↑(SingularityLab.Geometry.transition e e') y) ∘SL
            fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y),
  sizeOf { form := form, compat := compat } = 1
```

#### `SingularityLab.Geometry.CovectorField.noConfusion`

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
                {t : SingularityLab.Geometry.CovectorField X} →
                  {E' : Type u_1} →
                    {inst' : NormedAddCommGroup E'} →
                      {inst'_1 : NormedSpace ℝ E'} →
                        {X' : Type u_3} →
                          {inst'_2 : TopologicalSpace X'} →
                            {inst'_3 : ChartedSpace E' X'} →
                              {inst'_4 : HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                {t' : SingularityLab.Geometry.CovectorField X'} →
                                  E = E' →
                                    inst ≍ inst' →
                                      inst_1 ≍ inst'_1 →
                                        X = X' →
                                          inst_2 ≍ inst'_2 →
                                            inst_3 ≍ inst'_3 →
                                              inst_4 ≍ inst'_4 →
                                                t ≍ t' → SingularityLab.Geometry.CovectorField.noConfusionType P t t'
```

#### `SingularityLab.Geometry.CovectorField.form`

def；公理 [propext, Classical.choice, Quot.sound]；省略 `none`

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_3} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              SingularityLab.Geometry.CovectorField X → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq`

theorem；公理 [propext, Classical.choice, Quot.sound]；省略 `default=1 deepTermTruncation=no proofArgs=1 fullPrint=0`

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ω : SingularityLab.Geometry.CovectorField X} {κ : ℝ},
  S.KineticEinsteinEquation ω κ →
    ∀ (x : X) (v : E), (S.met x).ricci (↑(chartAt E x) x) v v = κ * (ω.form (chartAt E x) ⋯ (↑(chartAt E x) x)) v ^ 2
```

## 2. 全库默认打印中的 `⋯` 逐项分类（116 个公开常量）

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

## 3. 审计日志尾段原文（按模块归属的依赖检查 `[dep]`/`[dep-cmp]`/`SG-DEP`/`SG-DEP-PRIVATE`；SG-10 结果的 `#print axioms`；SG-10 三个新谓词与其绑定定义的完整 `#print`；主根、曲面退出与矩阵层主引理的 `pp.all` 类型）

该段共 22 处 `⋯`（若非 0，均出现在结构体打印器输出中，为证明参数；SG-04 附录已给出相应构造子的 `pp.all`+`pp.proofs` 完整类型）。

```text
[dep] SingularityLab.Geometry.LorentzMetric.ricci_add_mid: 97 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.formTrace.eq_1: 7 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemOp_add_mid: 94 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.preForm_apply: 9 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pullForm_inverse_apply: 23 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.trace_pullForm: 25 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemLast: 86 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_smul: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.pullForm_add: 12 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riem_smul_mid: 92 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riem_add_mid: 93 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricciForm: 139 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemOp_smul_mid: 93 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG: 15 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.preForm_isInvertible: 9 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.formTrace: 6 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricciForm_apply: 140 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_zero: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_self_four: 26 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_half_smul_self: 28 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.formTrace_pullForm: 31 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemOp_add_last: 102 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pullForm_eq: 20 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_add: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.pullForm_sub: 12 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riem_apply_last: 97 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pullForm_isInvertible: 22 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.preForm: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_self: 25 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricciInner: 109 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.einsteinForm_apply: 149 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_sub: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricciForm.congr_simp: 140 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.scalarCurvature: 144 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.scalarCurvature.congr_simp: 145 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.einsteinForm: 148 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG.eq_1: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemLast.eq_1: 87 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricci_smul_last: 105 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricci_smul_mid: 96 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricciOuter: 131 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.trace_conj_inv: 1 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.riemOp_smul_last: 102 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.einsteinForm.eq_1: 149 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_eq_pullForm: 47 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricci_add_last: 105 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.pullForm_smul: 12 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.mk: 14 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField: 14 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartScal.congr_simp: 162 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.mk.inj: 20 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed: 186 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartEinstein_transition: 263 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.noConfusionType: 17 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.ctorIdx: 15 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.mk.sizeOf_spec: 18 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation: 170 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.scalar_of_einsteinAt: 185 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.casesOn: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.compat: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.EinsteinEquationAt: 169 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.rec: 15 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceT: 35 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartScal: 161 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.einsteinAt_of_traceReversed: 184 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceT.congr_simp: 36 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.scalarCurvature.eq_1: 145 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartEinstein.eq_1: 166 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.symm: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.recOn: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceT.eq_1: 36 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartEinstein: 165 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.noConfusion: 18 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.transition_mem_U: 26 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.mk.noConfusion: 19 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartMetric_isInvertible: 31 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.T: 15 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartScal_transition: 255 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.T.congr_simp: 16 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceT_transition: 63 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.einsteinForm_eq_of_at: 170 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.StressTensorField.mk.injEq: 21 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.chartScal.eq_1: 162 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand.eq_1: 46 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand: 45 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.plateauAverageNonneg_pos_mul: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.plateauAverageNonneg_pos_div: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ricA_eq_timelikeMatterIntegrand: 207 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null: 170 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage: 212 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.implies_nullMatterPlateauAverage: 212 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.implies_timelikePlateauAverage: 360 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.timelikeMatter_iff_timelikePlateau: 362 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceTA: 37 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ricA_eq_matterTimelike: 186 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.plateauQ_const_mul: 6 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.einsteinEquation_rev_iff: 184 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.fluxT.eq_1: 23 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.fluxT: 22 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.traceTA.eq_1: 38 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau: 215 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.implies_timelikeMatterPlateauAverage: 230 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage: 139 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterFormA.eq_1: 21 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage: 128 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterFormA: 20 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.rev_traceT: 49 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual: 339 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget: 1812 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget.implies: 429 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual.implies_finiteBudget: 473 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_witness: 1819 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual_witness: 1808 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_matterPointBudget_along: 531 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget: 270 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterIndexCost: 31 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceMatterBudget_iff: 439 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null_pointwise: 188 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost_window: 200 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget.implies_matter: 417 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition: 340 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget: 276 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.fluxT_eq_ricA_null_at: 188 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_rev_iff: 427 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget: 295 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along: 529 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost: 200 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget: 32 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq_window: 194 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.matterIndexCost.eq_1: 32 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget.implies_finiteBudget: 437 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.HasNullFiniteBudget.implies_matter: 429 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_iff: 419 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget.implies: 417 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq: 194 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual: 1801 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition.implies_finiteBudget: 474 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.nGCovect: 12 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_matter_conjugate: 748 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.trace_neq_diagSum: 55 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_isInvertible: 10 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_traceG_du: 64 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_not_orthogonal: 46 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_EFE_one: 175 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.nGCovect.eq_1: 13 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_ricciForm: 242 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_traceG_eta: 52 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearLinv: 7 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwoT: 28 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_kappa_flux_eq_ricA: 261 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pw_ricci_check: 194 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pw_ricA_eq_kappa_T: 197 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_chartScal_zero: 286 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_control_scope: 307 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_dropLambda_contraction: 140 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.ev_zero_zero: 3 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.mink_ricciForm_zero: 168 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearLinv.eq_1: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.kineticStress: 24 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_traceT: 111 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.pw_T_vel: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_pull_eta_ne: 47 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL.eq_1: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_metric_eq: 82 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_withLambda_contraction: 140 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowskiT_unit: 42 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowskiT: 40 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_EFE: 305 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.kineticStress.eq_1: 25 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_matterBudget: 438 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.eta_ev_one_one: 22 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_without_lambda_wrong: 177 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceReversed_kineticStress: 48 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.traceG_kineticStress: 46 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_chartScal_zero: 211 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_inverse_proj0: 55 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_ev0: 10 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_ricci_zero: 120 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.coord_diagSum_dtdt: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.eta_inverse_proj0: 31 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_pull_eta: 38 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricci_nonneg_of_kineticEFE: 178 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shear_traceG_invariant: 78 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL: 7 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.qTwo_fluxT_gamN: 45 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shear_trace_eq_minkowski: 88 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.formTrace_eta_cf00: 44 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.ricci_eq_kineticSquare: 177 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_ricci_timelike_contraction: 246 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_apply: 8 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_traceT: 97 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.eta_ev_zero_one: 22 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_ev1: 10 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_EFE_gT: 228 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_traceG_dtdt: 53 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.kineticStress_apply: 25 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shear_trace_ne_diagSum: 82 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.kineticStress_symm: 30 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.minkowski_scal_zero: 174 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.shearL_pull_dtdt: 25 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.LorentzMetric.formTrace_rankOne: 7 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep] SingularityLab.Geometry.ev_one_zero: 3 project constants traversed (0 outside the SingularityLab namespace); none of the 31 forbidden, none of the kinetic / kappa-zero tier
[dep-K] SingularityLab.Geometry.kappa_range_counterexample: 130 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_eta_ev0_kN: 26 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_kappaZero_control: 262 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_kN_cCone: 92 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_eta_ev_one_zero: 22 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_kN_zero: 7 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_EFE: 235 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_eta_ev00: 22 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDtT: 29 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negT_kN_negative: 10 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.negDt_kN_null: 28 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.noConfusionType: 6 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.mk: 3 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.casesOn: 5 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation: 185 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.null_and_average: 242 project constants traversed; reaches 5 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricciConvergence: 220 project constants traversed; reaches 1 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.mk.injEq: 10 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.compat: 5 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.ctorIdx: 4 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.mk.noConfusion: 8 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.timelikeRicciConvergence: 230 project constants traversed; reaches 3 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.mk.inj: 9 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.recOn: 5 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.rec: 4 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField: 3 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.average_and_halfline: 255 project constants traversed; reaches 7 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_nonneg: 207 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.mk.sizeOf_spec: 7 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.noConfusion: 7 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.CovectorField.form: 4 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
[dep-K] SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq: 206 project constants traversed; reaches 0 pointwise/shortcut constants (allowed in this tier)
SG-DEP-PRIVATE PASS: SingularityLab.Scalar.Example.hasDerivAt_W: module-based traversal visits 7 project constants incl. 1 outside the namespace; namespace-prefix traversal visits 6
SG-DEP PASS: tier A 194 and tier C 89 constants avoid 31 forbidden constants and the kinetic / kappa-zero tier; tier K 42 constants listed separately (4 reach pointwise/shortcut constants, allowed there); 20 independent matter definitions avoid 5 Ricci constants; 0 off-namespace project constants traversed; 97 positive controls listed
'SingularityLab.Geometry.LorentzMetric.formTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.traceG' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.traceG_self_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.traceG_eq_pullForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.formTrace_pullForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.ricciForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.scalarCurvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.einsteinForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.formTrace_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.nGCovect' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.kineticStress' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.traceG_kineticStress' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzMetric.traceReversed_kineticStress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetric.ricci_eq_kineticSquare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzMetric.ricci_nonneg_of_kineticEFE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.trace_pullForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.StressTensorField' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.CovectorField' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.traceT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.chartScal' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.traceT_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.chartScal_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.chartEinstein_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.EinsteinEquationAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.scalar_of_einsteinAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.ricci_eq_traceReversed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.einsteinAt_of_traceReversed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.matterFormA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.traceTA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.fluxT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.implies_nullPlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.implies_nullMatterPlateauAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.timelikeMatter_iff_timelikePlateau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.einsteinEquation_rev_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.matterIndexCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.halfQ_fluxT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.matterIndexCost_eq_indexCost_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.exists_conjugate_of_matterPointBudget_along' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceMatterBudget_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_rev_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricci_eq_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.ricciConvergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.null_and_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.average_and_halfline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.minkowskiT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.minkowski_EFE_gT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.minkowski_ricci_timelike_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SingularityLab.Geometry.minkowski_dropLambda_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwoT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_EFE' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_fluxT_gamN' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_kappa_flux_eq_ricA' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_matterBudget' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_matter_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.qTwo_control_scope' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.minkowski_traceG_dtdt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.coord_diagSum_dtdt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.trace_neq_diagSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.shearL' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.shearL_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.shear_traceG_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.shearL_pull_eta_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.negDtT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.negDt_EFE' depends on axioms: [propext, Classical.choice, Quot.sound]
'SingularityLab.Geometry.negDt_kappaZero_control' depends on axioms: [propext, Classical.choice, Quot.sound]
structure SingularityLab.Geometry.StressTensorField.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type u_3) [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] : Type (max u_1 u_3)
number of parameters: 7
fields:
  SingularityLab.Geometry.StressTensorField.T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ
  SingularityLab.Geometry.StressTensorField.symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E),
      ((self.T e he y) u) v = ((self.T e he y) v) u
  SingularityLab.Geometry.StressTensorField.compat : ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
      (he' : e' ∈ atlas E X),
      ∀ y ∈ (transition e e').source,
        self.T e he y =
          LorentzMetric.ChartMap.pullForm (self.T e' he' (↑(transition e e') y)) (fderiv ℝ (↑(transition e e')) y)
constructor:
  SingularityLab.Geometry.StressTensorField.mk.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type u_3} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    (T : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] E →L[ℝ] ℝ)
    (symm : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u v : E), ((T e he y) u) v = ((T e he y) v) u)
    (compat :
      ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
        ∀ y ∈ (transition e e').source,
          T e he y =
            LorentzMetric.ChartMap.pullForm (T e' he' (↑(transition e e') y)) (fderiv ℝ (↑(transition e e')) y)) :
    StressTensorField X
structure SingularityLab.Geometry.CovectorField.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type u_3) [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] : Type (max u_1 u_3)
number of parameters: 7
fields:
  SingularityLab.Geometry.CovectorField.form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ
  SingularityLab.Geometry.CovectorField.compat : ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
      (he' : e' ∈ atlas E X),
      ∀ y ∈ (transition e e').source,
        self.form e he y = self.form e' he' (↑(transition e e') y) ∘SL fderiv ℝ (↑(transition e e')) y
constructor:
  SingularityLab.Geometry.CovectorField.mk.{u_1, u_3} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type u_3} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
    (form : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E →L[ℝ] ℝ)
    (compat :
      ∀ (e e' : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
        ∀ y ∈ (transition e e').source,
          form e he y = form e' he' (↑(transition e e') y) ∘SL fderiv ℝ (↑(transition e e')) y) :
    CovectorField X
def SingularityLab.Geometry.LorentzMetric.formTrace.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] G B => (LinearMap.trace ℝ E) ↑(G.inverse ∘SL B)
def SingularityLab.Geometry.LorentzMetric.traceG.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → LorentzMetric E → E → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x B => LorentzMetric.formTrace (M.g x) B
def SingularityLab.Geometry.LorentzMetric.ricciForm.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → LorentzMetric E → E → E →L[ℝ] E →L[ℝ] ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] M x =>
  LinearMap.toContinuousLinearMap (M.ricciOuter x)
def SingularityLab.Geometry.LorentzMetric.scalarCurvature.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → LorentzMetric E → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] M x => M.traceG x (M.ricciForm x)
def SingularityLab.Geometry.LorentzMetric.einsteinForm.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → LorentzMetric E → E → E →L[ℝ] E →L[ℝ] ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] M x =>
  M.ricciForm x - (M.scalarCurvature x / 2) • M.g x
def SingularityLab.Geometry.LorentzMetric.nGCovect.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → LorentzMetric E → E → (E →L[ℝ] ℝ) → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x ω => ω ((M.g x).inverse ω)
def SingularityLab.Geometry.LorentzMetric.kineticStress.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → LorentzMetric E → E → (E →L[ℝ] ℝ) → E →L[ℝ] E →L[ℝ] ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] M x ω =>
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ω ω - (M.nGCovect x ω / 2) • M.g x
def SingularityLab.Geometry.LorentzSpacetime.traceT.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X →
                        StressTensorField X → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T e he y =>
  (S.metric e he).traceG y (T.T e he y)
def SingularityLab.Geometry.LorentzSpacetime.EinsteinEquationAt.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X →
                        StressTensorField X → ℝ → ℝ → (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ Λ e he y =>
  ∀ (v w : E),
    (S.metric e he).ricci y v w - S.chartScal e he y / 2 * (((S.metric e he).g y) v) w +
        Λ * (((S.metric e he).g y) v) w =
      κ * ((T.T e he y) v) w
def SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → StressTensorField X → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ Λ =>
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ∀ y ∈ (S.metric e he).U, S.EinsteinEquationAt T κ Λ e he y
def SingularityLab.Geometry.LorentzSpacetime.matterFormA.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              StressTensorField X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] T γ V W t =>
  ((T.T (chartAt E (γ t)) ⋯ (↑(chartAt E (γ t)) (γ t))) (V t)) (W t)
def SingularityLab.Geometry.LorentzSpacetime.traceTA.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → StressTensorField X → (ℝ → X) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T γ t =>
  S.traceT T (chartAt E (γ t)) ⋯ (↑(chartAt E (γ t)) (γ t))
def SingularityLab.Geometry.LorentzSpacetime.fluxT.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              StressTensorField X → (ℝ → X) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] T γ t =>
  LorentzSpacetime.matterFormA T γ (vel γ) (vel γ) t
def SingularityLab.Geometry.LorentzSpacetime.timelikeMatterIntegrand.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → StressTensorField X → ℝ → ℝ → (ℝ → X) → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ Λ γ t =>
  κ * (LorentzSpacetime.fluxT T γ t + S.traceTA T γ t / 2) - Λ
def SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → StressTensorField X → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ Λ =>
  ∀ (G : ℝ → X),
    S.IsSpacetimeGeodesic G Set.univ →
      (∀ (t : ℝ), S.TCone (G t) (vel G t)) →
        (∀ (t : ℝ), S.gA G (vel G) (vel G) t = -1) →
          SingularityLab.MatrixODE.PlateauAverageNonneg (S.timelikeMatterIntegrand T κ Λ G)
def SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → LorentzSpacetime E X → StressTensorField X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T =>
  ∀ (G : ℝ → X),
    S.IsSpacetimeGeodesic G Set.univ →
      (∀ (t : ℝ), S.CCone (G t) (vel G t)) →
        (∀ (t : ℝ), S.gA G (vel G) (vel G) t = 0) →
          SingularityLab.MatrixODE.PlateauAverageNonneg (LorentzSpacetime.fluxT T G)
def SingularityLab.Geometry.LorentzSpacetime.matterIndexCost.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              ℕ → StressTensorField X → ℝ → (ℝ → X) → ℝ → ℝ → ℝ :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] d T κ γ a R =>
  ↑d * SingularityLab.MatrixODE.plateauEnergy a R - κ * SingularityLab.MatrixODE.halfQ (LorentzSpacetime.fluxT T γ) a R
def SingularityLab.Geometry.LorentzSpacetime.matterPlateauFocusingBudget.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            [inst_4 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
              ℕ → StressTensorField X → ℝ → (ℝ → X) → ℝ → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] d T κ γ a θ =>
  ∃ R, 0 < R ∧ LorentzSpacetime.matterIndexCost d T κ γ a R < -θ
def SingularityLab.Geometry.LorentzSpacetime.hasMatterNullFiniteBudget.{u_1, u_2} : {E : Type u_1} →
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
                      (S : LorentzSpacetime E X) →
                        {Sg : Set X} → S.SpacelikePatch Sg LorentzSpacetime.F2 → StressTensorField X → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S {Sg} P T κ =>
  ∀ y ∈ P.V,
    ∀ (k : E),
      (((S.metric P.e ⋯).g (P.φ y)) k) k = 0 →
        (∀ (w : LorentzSpacetime.F2), (((S.metric P.e ⋯).g (P.φ y)) k) ((fderiv ℝ P.φ y) w) = 0) →
          (((S.metric P.e ⋯).g (P.φ y)) (S.timeField P.e ⋯ (P.φ y))) k < 0 →
            ∀ (u : Fin 2 → LorentzSpacetime.F2),
              (∀ (i j : Fin 2),
                  (((S.metric P.e ⋯).g (P.φ y)) ((fderiv ℝ P.φ y) (u i))) ((fderiv ℝ P.φ y) (u j)) =
                    if i = j then 1 else 0) →
                S.IsSpacetimeGeodesic
                    (S.geodAt (↑P.e.symm (P.φ y)) ((trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k))
                    Set.univ →
                  ∃ R,
                    0 < R ∧
                      LorentzSpacetime.matterIndexCost 2 T κ
                          (S.geodAt (↑P.e.symm (P.φ y))
                            ((trD P.e (chartAt E (↑P.e.symm (P.φ y))) (↑P.e.symm (P.φ y))) k))
                          0 R <
                        ∑ i, S.secondFFv P.φ y k (u i) (u i)
def SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → Set X → StressTensorField X → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S Sg T κ =>
  ∀ (P : S.SpacelikePatch Sg LorentzSpacetime.F2),
    LorentzSpacetime.SpacelikePatch.IsTrappedPatch S P → S.hasMatterNullFiniteBudget P T κ
def SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget.{u_1, u_2} : {E : Type u_1} →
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
                      LorentzSpacetime E X → StressTensorField X → ℝ → X → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ p =>
  ∀ (k : E),
    S.CCone p k →
      (((S.met p).g (↑(chartAt E p) p)) k) k = 0 →
        ∀ (l : ℝ → E) (f J : Fin 2 → ℝ → E),
          S.IsNullFrameAlong (S.geodAt p k) l f (S.geodDom p k) →
            (∀ (j : Fin 2), S.IsJacobiAlong (S.geodAt p k) (J j) (S.geodDom p k)) →
              (∀ (j : Fin 2), J j 0 = 0) →
                (∀ (j : Fin 2), S.covDA (S.geodAt p k) (J j) 0 = f j 0) →
                  S.IsSpacetimeGeodesic (S.geodAt p k) Set.univ →
                    ∀ t₁ ∈ S.geodDom p k,
                      0 < t₁ →
                        (S.jacobiMatA (S.geodAt p k) f J t₁).det ≠ 0 →
                          SingularityLab.MatrixODE.theta (S.jacobiMatA (S.geodAt p k) f J t₁)
                                (S.jacobiMatA' (S.geodAt p k) f J t₁) <
                              0 →
                            LorentzSpacetime.matterPlateauFocusingBudget 2 T κ (S.geodAt p k) t₁
                              (SingularityLab.MatrixODE.theta (S.jacobiMatA (S.geodAt p k) f J t₁)
                                (S.jacobiMatA' (S.geodAt p k) f J t₁))
def SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → LorentzSpacetime E X → StressTensorField X → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ =>
  (∃ Sg, S.IsClosedTrappedSurface Sg ∧ S.TrappedSurfaceMatterBudget Sg T κ) ∨
    (∃ p, S.IsPastReconvergingCone p ∧ S.rev.ReconvergingMatterBudget T κ p) ∨ ∃ Sg, S.IsCompactSpacelikeHypersurface Sg
def SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → LorentzSpacetime E X → StressTensorField X → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S T κ =>
  (∃ Sg, S.IsClosedPastTrappedSurface Sg ∧ S.rev.TrappedSurfaceMatterBudget Sg T κ) ∨
    ∃ p, S.IsFutureReconvergingCone p ∧ S.ReconvergingMatterBudget T κ p
def SingularityLab.Geometry.LorentzSpacetime.KineticEinsteinEquation.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_2} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : ChartedSpace E X] →
              [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                [inst_6 : T2Space X] →
                  [inst_7 : SecondCountableTopology X] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → LorentzSpacetime E X → CovectorField X → ℝ → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X} [TopologicalSpace X] [ChartedSpace E X]
    [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
    [Fact (Module.finrank ℝ E = 4)] S ω κ =>
  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
    ∀ y ∈ (S.metric e he).U,
      ∀ (v w : E),
        (S.metric e he).ricci y v w - S.chartScal e he y / 2 * (((S.metric e he).g y) v) w +
            0 * (((S.metric e he).g y) v) w =
          κ * (((S.metric e he).kineticStress y (ω.form e he y)) v) w
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htl :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ Λ)
  (hnl :
    @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htl :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ Λ)
  (hnl :
    @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual.{u_1, u_2} E inst inst_1 inst_2 X
      inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S T κ),
  Not
    (@SingularityLab.Geometry.LorentzSpacetime.IsCausallyComplete.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_witness.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htl :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ Λ)
  (hnl :
    @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingCondition.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ),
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
          (@Exists.{1} Real fun (T0 : Real) =>
            Or
              (And (@IsLUB.{0} Real Real.instLE D T0)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT t T0))
              (And (@IsGLB.{0} Real Real.instLE D T0)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT T0 t))))
@SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_matterBudget_dual_witness.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (hchr :
    @SingularityLab.Geometry.LorentzSpacetime.IsChronological.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htl :
    @SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ Λ)
  (hnl :
    @SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T)
  (hgen :
    @SingularityLab.Geometry.LorentzSpacetime.CausalGeneric.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
  (htrap :
    @SingularityLab.Geometry.LorentzSpacetime.HPMatterBudgetTrappingConditionDual.{u_1, u_2} E inst inst_1 inst_2 X
      inst_3 inst_4 inst_5 inst_6 inst_7 inst_8 S T κ),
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
          (@Exists.{1} Real fun (T0 : Real) =>
            Or
              (And (@IsLUB.{0} Real Real.instLE D T0)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT t T0))
              (And (@IsGLB.{0} Real Real.instLE D T0)
                (∀ (t : Real),
                  @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) D t →
                    @LT.lt.{0} Real Real.instLT T0 t))))
@SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1,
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
                        (T :
                            @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4
                              inst_5) →
                          (κ Λ : Real) → Prop
@SingularityLab.Geometry.LorentzSpacetime.nullMatter_iff_nullPlateau.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.NullMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T)
    (@SingularityLab.Geometry.LorentzSpacetime.NullPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.timelikeMatter_iff_timelikePlateau.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.TimelikeMatterPlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S T κ Λ)
    (@SingularityLab.Geometry.LorentzSpacetime.TimelikePlateauAverage.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S)
@SingularityLab.Geometry.LorentzSpacetime.conjugate_of_matterFiniteWindow_null_along.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  {γ : Real → X} {l : Real → E} {e J : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real → E}
  {I : Set.{0} Real}
  (hF :
    @SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) γ l e I)
  (hJ :
    ∀ (j : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))),
      @SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
        inst_6 inst_7 inst_8 S γ (J j) I)
  {a t₁ R : Real} (ha : @Membership.mem.{0, 0} Real (Set.{0} Real) (@Set.instMembership.{0} Real) I a)
  (hat₁ : @LT.lt.{0} Real Real.instLT a t₁)
  (hR : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R)
  (hsub :
    @LE.le.{0} (Set.{0} Real) (@Set.instLE.{0} Real)
      (@Set.Icc.{0} Real Real.instPreorder t₁
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₁
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@OfNat.ofNat.{0} Real (nat_lit 2)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
            R)))
      I)
  (hJa :
    ∀ (j : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))),
      @Eq.{u_1 + 1} E (J j a)
        (@OfNat.ofNat.{u_1} E (nat_lit 0)
          (@Zero.toOfNat0.{u_1} E
            (@NegZeroClass.toZero.{u_1} E
              (@SubNegZeroMonoid.toNegZeroClass.{u_1} E
                (@SubtractionMonoid.toSubNegZeroMonoid.{u_1} E
                  (@SubtractionCommMonoid.toSubtractionMonoid.{u_1} E
                    (@AddCommGroup.toDivisionAddCommMonoid.{u_1} E
                      (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)))))))))
  (hDJa :
    ∀ (j : Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))),
      @Eq.{u_1 + 1} E
        (@SingularityLab.Geometry.LorentzSpacetime.covDA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5 inst_6
          inst_7 inst_8 S γ (J j) a)
        (e j a))
  (h1 :
    @Ne.{1} Real
      (@Matrix.det.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (instDecidableEqFin (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) Real Real.commRing
        (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
          inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) γ e J t₁))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
  (hJc :
    @LT.lt.{0} Real Real.instLT
      (@SingularityLab.Geometry.LorentzSpacetime.matterIndexCost.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) T κ γ t₁ R)
      (@Neg.neg.{0} Real Real.instNeg
        (@SingularityLab.MatrixODE.theta (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
          (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) γ e J t₁)
          (@SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
            inst_6 inst_7 inst_8 S (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) γ e J t₁)))),
  @Exists.{1} Real fun (b : Real) =>
    And (@LT.lt.{0} Real Real.instLT t₁ b)
      (And
        (@LE.le.{0} Real Real.instLE b
          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) t₁
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 2)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
              R)))
        (@SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
          inst_5 inst_6 inst_7 inst_8 S γ I a b))
@SingularityLab.Geometry.LorentzSpacetime.trappedSurfaceMatterBudget_iff.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (Sg : Set.{u_2} X),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceMatterBudget.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S Sg T κ)
    (@SingularityLab.Geometry.LorentzSpacetime.TrappedSurfaceFiniteBudget.{u_1, u_2} E inst inst_1 inst_2 X inst_3
      inst_4 inst_5 inst_6 inst_7 inst_8 S Sg)
@SingularityLab.Geometry.LorentzSpacetime.reconvergingMatterBudget_iff.{u_1,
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
  {T : @SingularityLab.Geometry.StressTensorField.{u_1, u_2} E inst inst_1 X inst_3 inst_4 inst_5} {κ Λ : Real}
  (hκ : @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) κ)
  (hefe :
    @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4 inst_5
      inst_6 inst_7 inst_8 S T κ Λ)
  (p : X),
  Iff
    (@SingularityLab.Geometry.LorentzSpacetime.ReconvergingMatterBudget.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S T κ p)
    (@SingularityLab.Geometry.LorentzSpacetime.ReconvergingFiniteBudget.{u_1, u_2} E inst inst_1 inst_2 X inst_3 inst_4
      inst_5 inst_6 inst_7 inst_8 S p)
SingularityLab.Geometry.qTwo_matter_conjugate : @Exists.{1} Real fun (R : Real) =>
  And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R)
    (@Exists.{1} Real fun (b : Real) =>
      And
        (@LT.lt.{0} Real Real.instLT
          (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              Real.pi)
            (@OfNat.ofNat.{0} Real (nat_lit 4)
              (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                  (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
          b)
        (And
          (@LE.le.{0} Real Real.instLE b
            (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                  (@OfNat.ofNat.{0} Real (nat_lit 3)
                    (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                      (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                        (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                  Real.pi)
                (@OfNat.ofNat.{0} Real (nat_lit 4)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 4) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))))
              (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                (@OfNat.ofNat.{0} Real (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                R)))
          (@SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
                  ((fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real) i)
                  Real.normedField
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
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)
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
              (@ContMDiffAdd.toIsManifold.{0, 0, 0, 0} Real
                (@DenselyNormedField.toNontriviallyNormedField.{0} Real Real.denselyNormedField)
                SingularityLab.Geometry.Minkowski.E4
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
                SingularityLab.Geometry.Minkowski.E4
                (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                  (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                  fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                  Real.normedAddCommGroup)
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
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)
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
                          (@Pi.normedAddCommGroup.{0, 0}
                            (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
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
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)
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
            SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.PlaneWave.pw
            SingularityLab.Geometry.PlaneWave.gamN (@Set.univ.{0} Real)
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) b)))
SingularityLab.Geometry.minkowski_EFE_gT : @SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{0, 0}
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
  SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.minkowskiSpacetime
  SingularityLab.Geometry.minkowskiT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
SingularityLab.Geometry.negDt_kappaZero_control : ∀ (y : ⋯),
  And
    (@SingularityLab.Geometry.LorentzSpacetime.EinsteinEquation.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
      SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.minkowskiSpacetime
      SingularityLab.Geometry.negDtT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))
    (And
      (@SingularityLab.Geometry.LorentzSpacetime.CCone.{0, 0} SingularityLab.Geometry.Minkowski.E4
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
        SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat SingularityLab.Geometry.minkowskiSpacetime y
        SingularityLab.Geometry.Minkowski.kN)
      (And
        (@Eq.{1} Real
          (@DFunLike.coe.{1, 1, 1}
            (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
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
              (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
              (@Semiring.toModule.{0} Real Real.semiring))
            SingularityLab.Geometry.Minkowski.E4 (fun (x : SingularityLab.Geometry.Minkowski.E4) => Real)
            (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
              (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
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
              (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                  (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                    (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                    fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                    Real.normedAddCommGroup)))
              Real
              (@UniformSpace.toTopologicalSpace.{0} Real
                (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
              Real.instAddCommMonoid
              (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                    (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
              (@Semiring.toModule.{0} Real Real.semiring))
            (@DFunLike.coe.{1, 1, 1}
              (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                SingularityLab.Geometry.Minkowski.E4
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
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))
                (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                  SingularityLab.Geometry.Minkowski.E4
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
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))
                  Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
                  (@Semiring.toModule.{0} Real Real.semiring))
                (@ContinuousLinearMap.topologicalSpace.{0, 0, 0, 0} Real Real Real.normedField Real.normedField
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                  SingularityLab.Geometry.Minkowski.E4 Real
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup))
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
                  Real.instAddCommGroup (@Semiring.toModule.{0} Real Real.semiring)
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
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  instIsTopologicalAddGroupReal)
                (@ContinuousLinearMap.addCommMonoid.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                  SingularityLab.Geometry.Minkowski.E4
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
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))
                  Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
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
                (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                  (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                      (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
                (@ContinuousLinearMap.module.{0, 0, 0, 0, 0} Real Real Real Real.semiring Real.semiring Real.semiring
                  SingularityLab.Geometry.Minkowski.E4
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
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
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
              SingularityLab.Geometry.Minkowski.E4
              (fun (x : SingularityLab.Geometry.Minkowski.E4) =>
                @ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                  SingularityLab.Geometry.Minkowski.E4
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
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))
                  Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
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
                        (@RCLike.toInnerProductSpaceReal.{0} Real Real.instRCLike)))
                  (@Semiring.toModule.{0} Real Real.semiring))
              (@ContinuousLinearMap.funLike.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                SingularityLab.Geometry.Minkowski.E4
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
                (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                  (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                    (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                      (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                      fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                      Real.normedAddCommGroup)))
                (@ContinuousLinearMap.{0, 0, 0, 0} Real Real Real.semiring Real.semiring
                  (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))
                  SingularityLab.Geometry.Minkowski.E4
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
                  (@AddCommGroup.toAddCommMonoid.{0} SingularityLab.Geometry.Minkowski.E4
                    (@NormedAddCommGroup.toAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup)))
                  Real
                  (@UniformSpace.toTopologicalSpace.{0} Real
                    (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
                  Real.instAddCommMonoid
                  (@NormedSpace.toModule.{0, 0} Real SingularityLab.Geometry.Minkowski.E4 Real.normedField
                    (@NormedAddCommGroup.toSeminormedAddCommGroup.{0} SingularityLab.Geometry.Minkowski.E4
                      (@Pi.normedAddCommGroup.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        (fun (a : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) => Real)
                        (Fin.fintype (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                        fun (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) =>
                        Real.normedAddCommGroup))
                    (@Pi.normedSpace.{0, 0, 0} Real Real.normedField
                      (Fin (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) ⋯ ⋯ ⋯ ⋯))
                  ⋯)
                ⋯ ⋯ ⋯ ⋯)
              ⋯ ⋯)
            ⋯)
          ⋯)
        ⋯))
@SingularityLab.Geometry.LorentzMetric.ricci_eq_kineticSquare.{u_1} : ∀ {E : Type u_1}
  [inst : NormedAddCommGroup.{u_1} E]
  [inst_1 : @NormedSpace.{0, u_1} Real E Real.normedField (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst)]
  [inst_2 :
    @FiniteDimensional.{0, u_1} Real E Real.instDivisionRing (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)]
  (M : @SingularityLab.Geometry.LorentzMetric.{u_1} E inst inst_1) {x : E} {κ : Real}
  (hx :
    @Membership.mem.{u_1, u_1} E (Set.{u_1} E) (@Set.instMembership.{u_1} E)
      (@SingularityLab.Geometry.LorentzMetric.U.{u_1} E inst inst_1 M) x)
  (h4 :
    @Eq.{1} Nat
      (@Module.finrank.{0, u_1} Real E Real.semiring
        (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst))
        (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
          (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1))
      (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
  (ω :
    @ContinuousLinearMap.{0, 0, u_1, 0} Real Real Real.semiring Real.semiring
      (@RingHom.id.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)) E
      (@UniformSpace.toTopologicalSpace.{u_1} E
        (@PseudoMetricSpace.toUniformSpace.{u_1} E
          (@SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} E
            (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst))))
      (@AddCommGroup.toAddCommMonoid.{u_1} E (@NormedAddCommGroup.toAddCommGroup.{u_1} E inst)) Real
      (@UniformSpace.toTopologicalSpace.{0} Real (@PseudoMetricSpace.toUniformSpace.{0} Real Real.pseudoMetricSpace))
      Real.instAddCommMonoid
      (@NormedSpace.toModule.{0, u_1} Real E Real.normedField
        (@NormedAddCommGroup.toSeminormedAddCommGroup.{u_1} E inst) inst_1)
      (@Semiring.toModule.{0} Real Real.semiring))
  (hefe :
    ∀ (v w : E),
      @Eq.{1} Real
        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
          (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
            (@SingularityLab.Geometry.LorentzMetric.ricci.{u_1} E inst inst_1 M x v w)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@SingularityLab.Geometry.LorentzMetric.scalarCurvature.{u_1} E inst inst_1 inst_2 M x)
                (@OfNat.ofNat.{0} Real (nat_lit 2)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))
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
                  (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1 M x) v)
                w)))
          (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
            (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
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
                (@SingularityLab.Geometry.LorentzMetric.g.{u_1} E inst inst_1 M x) v)
              w)))
        (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) κ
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
                (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring
                  E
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
                (@ContinuousLinearMap.module.{0, 0, 0, u_1, 0} Real Real Real Real.semiring Real.semiring Real.semiring
                  E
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
              (@SingularityLab.Geometry.LorentzMetric.kineticStress.{u_1} E inst inst_1 M x ω) v)
            w)))
  (v : E),
  @Eq.{1} Real (@SingularityLab.Geometry.LorentzMetric.ricci.{u_1} E inst inst_1 M x v v)
    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) κ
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
          ω v)
        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))
```

