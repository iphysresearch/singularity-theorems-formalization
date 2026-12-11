# SG-01 完整类型附录（自动生成自 `logs/run3/audit.log`）

共 63 个公开声明；类型为 Lean 实际打印，不是手抄。

#### `SingularityLab.Scalar.deriv_le_of_pos_of_le_one`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T : ℝ},
  (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
    Continuous W'' →
      ContinuousOn a (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
          (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
            ∀ {t : ℝ},
              t ∈ Set.Icc 0 T →
                (∀ s ∈ Set.Icc 0 t, 0 < W s) → (∀ s ∈ Set.Icc 0 t, W s ≤ 1) → W' t ≤ W' 0 + ∫ (s : ℝ) in 0..t, a s
```

#### `SingularityLab.Scalar.budget_focusing_first_zero`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            W 0 = 1 →
              W' 0 = -κ →
                (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
                  ∫ (t : ℝ) in 0..T, a t < κ →
                    1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T →
                      ∃ t₀ ∈ Set.Ioc 0 T,
                        W t₀ = 0 ∧ (∀ s ∈ Set.Ico 0 t₀, 0 < W s) ∧ W' t₀ ≤ -(κ - ∫ (s : ℝ) in 0..T, a s)
```

#### `SingularityLab.Scalar.deriv_neg_of_pos`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
              W 0 = 1 →
                W' 0 = -κ →
                  ∫ (t : ℝ) in 0..T, a t < κ →
                    ∀ {τ : ℝ}, τ ≤ T → (∀ t ∈ Set.Icc 0 τ, 0 < W t) → ∀ t ∈ Set.Icc 0 τ, W' t < 0
```

#### `SingularityLab.Scalar.deriv_le_budget`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
              W 0 = 1 →
                W' 0 = -κ →
                  ∫ (t : ℝ) in 0..T, a t < κ →
                    ∀ {τ : ℝ},
                      τ ≤ T → (∀ t ∈ Set.Icc 0 τ, 0 < W t) → ∀ t ∈ Set.Icc 0 τ, W' t ≤ -(κ - ∫ (s : ℝ) in 0..T, a s)
```

#### `SingularityLab.Scalar.le_of_pos`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
              W 0 = 1 →
                W' 0 = -κ →
                  ∫ (t : ℝ) in 0..T, a t < κ →
                    ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ T → (∀ t ∈ Set.Icc 0 τ, 0 < W t) → W τ ≤ 1 - (κ - ∫ (s : ℝ) in 0..T, a s) * τ
```

#### `SingularityLab.Scalar.integral_le_budget`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a : ℝ → ℝ} {T : ℝ},
  ContinuousOn a (Set.Icc 0 T) →
    (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) → ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∫ (s : ℝ) in 0..t, a s ≤ ∫ (s : ℝ) in 0..T, a s
```

#### `SingularityLab.Scalar.budget_focusing`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            W 0 = 1 →
              W' 0 = -κ →
                (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
                  ∫ (t : ℝ) in 0..T, a t < κ → 1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T → ∃ t ∈ Set.Ioc 0 T, W t = 0
```

#### `SingularityLab.Scalar.le_initial_of_deriv_nonpos`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' : ℝ → ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) → ∀ {τ : ℝ}, (∀ t ∈ Set.Ioo 0 τ, W' t ≤ 0) → ∀ t ∈ Set.Icc 0 τ, W t ≤ W 0
```

#### `SingularityLab.Scalar.budget_focusing_contDiff`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W a : ℝ → ℝ} {T κ : ℝ},
  0 < T →
    0 < κ →
      ContDiff ℝ 2 W →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            W 0 = 1 →
              deriv W 0 = -κ →
                (∀ t ∈ Set.Icc 0 T, 0 < W t → deriv (deriv W) t ≤ a t * W t) →
                  ∫ (t : ℝ) in 0..T, a t < κ → 1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T → ∃ t ∈ Set.Ioc 0 T, W t = 0
```

#### `SingularityLab.Scalar.hasDerivAt_of_contDiff_two`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W : ℝ → ℝ},
  ContDiff ℝ 2 W →
    (∀ (t : ℝ), HasDerivAt W (deriv W t) t) ∧
      (∀ (t : ℝ), HasDerivAt (deriv W) (deriv (deriv W) t) t) ∧ Continuous (deriv (deriv W))
```

#### `SingularityLab.Scalar.budget_focusing_contract`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  0 < T →
    0 < κ →
      (∀ (t : ℝ), HasDerivAt W (W' t) t) →
        (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
          Continuous W'' →
            ContinuousOn a (Set.Icc 0 T) →
              (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
                W 0 = 1 →
                  W' 0 = -κ →
                    (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
                      ∫ (t : ℝ) in 0..T, a t < κ → 1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T → ∃ t ∈ Set.Ioc 0 T, W t = 0
```

#### `SingularityLab.Scalar.le_one_of_pos`

theorem；模块 `SingularityLab.Scalar.BudgetFocusing`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        ContinuousOn a (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
            (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
              W 0 = 1 →
                W' 0 = -κ →
                  ∫ (t : ℝ) in 0..T, a t < κ →
                    ∀ {τ : ℝ}, τ ≤ T → (∀ t ∈ Set.Icc 0 τ, 0 < W t) → ∀ t ∈ Set.Icc 0 τ, W t ≤ 1
```

#### `SingularityLab.Scalar.classical_focusing`

theorem；模块 `SingularityLab.Scalar.ClassicalLimit`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' : ℝ → ℝ} {κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        0 < κ → W 0 = 1 → W' 0 = -κ → (∀ t ∈ Set.Icc 0 κ⁻¹, 0 < W t → W'' t ≤ 0) → ∃ t ∈ Set.Ioc 0 κ⁻¹, W t = 0
```

#### `SingularityLab.Scalar.classical_focusing_of_le`

theorem；模块 `SingularityLab.Scalar.ClassicalLimit`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' : ℝ → ℝ} {T κ : ℝ},
  (∀ (t : ℝ), HasDerivAt W (W' t) t) →
    (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
      Continuous W'' →
        0 < κ → 1 ≤ κ * T → W 0 = 1 → W' 0 = -κ → (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ 0) → ∃ t ∈ Set.Ioc 0 T, W t = 0
```

#### `SingularityLab.Scalar.concave_implies_budget_comparison`

theorem；模块 `SingularityLab.Scalar.ClassicalLimit`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W'' : ℝ → ℝ} {T : ℝ} {a : ℝ → ℝ},
  (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
    (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ 0) → ∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t
```

#### `SingularityLab.Scalar.classical_focusing_contDiff`

theorem；模块 `SingularityLab.Scalar.ClassicalLimit`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W : ℝ → ℝ} {κ : ℝ},
  ContDiff ℝ 2 W →
    0 < κ →
      W 0 = 1 → deriv W 0 = -κ → (∀ t ∈ Set.Icc 0 κ⁻¹, 0 < W t → deriv (deriv W) t ≤ 0) → ∃ t ∈ Set.Ioc 0 κ⁻¹, W t = 0
```

#### `SingularityLab.Scalar.Example.budget_product`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (SingularityLab.Scalar.Example.κ -
      ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t) *
    SingularityLab.Scalar.Example.T =
  29 / 25
```

#### `SingularityLab.Scalar.Example.deriv_W`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv SingularityLab.Scalar.Example.W = SingularityLab.Scalar.Example.W'
```

#### `SingularityLab.Scalar.Example.budget_eq`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t = 1 / 2
```

#### `SingularityLab.Scalar.Example.budget_len`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  1 ≤
  (SingularityLab.Scalar.Example.κ -
      ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t) *
    SingularityLab.Scalar.Example.T
```

#### `SingularityLab.Scalar.Example.budget_lt`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t < SingularityLab.Scalar.Example.κ
```

#### `SingularityLab.Scalar.Example.W_pos_iff`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), 0 < SingularityLab.Scalar.Example.W t ↔ t < 1
```

#### `SingularityLab.Scalar.Example.W.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), SingularityLab.Scalar.Example.W t = ((1 - t) ^ 3 + 24 * (1 - t)) / 25
```

#### `SingularityLab.Scalar.Example.contDiff_W_infty`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ContDiff ℝ (↑⊤) SingularityLab.Scalar.Example.W
```

#### `SingularityLab.Scalar.Example.W`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → ℝ
```

#### `SingularityLab.Scalar.Example.W''.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), SingularityLab.Scalar.Example.W'' t = 6 * (1 - t) / 25
```

#### `SingularityLab.Scalar.Example.T.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.T = 2
```

#### `SingularityLab.Scalar.Example.deriv_deriv_W_zero`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv (deriv SingularityLab.Scalar.Example.W) 0 = 6 / 25
```

#### `SingularityLab.Scalar.Example.deriv_deriv_W`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv (deriv SingularityLab.Scalar.Example.W) = SingularityLab.Scalar.Example.W''
```

#### `SingularityLab.Scalar.Example.continuous_W''`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Continuous SingularityLab.Scalar.Example.W''
```

#### `SingularityLab.Scalar.Example.a_nonneg`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ t ∈ Set.Icc 0 SingularityLab.Scalar.Example.T, 0 ≤ SingularityLab.Scalar.Example.a t
```

#### `SingularityLab.Scalar.Example.not_concave`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (T₀ : ℝ),
  0 ≤ T₀ → ¬∀ t ∈ Set.Icc 0 T₀, 0 < SingularityLab.Scalar.Example.W t → SingularityLab.Scalar.Example.W'' t ≤ 0
```

#### `SingularityLab.Scalar.Example.continuousOn_a`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ContinuousOn SingularityLab.Scalar.Example.a (Set.Icc 0 SingularityLab.Scalar.Example.T)
```

#### `SingularityLab.Scalar.Example.hasDerivAt_W'`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), HasDerivAt SingularityLab.Scalar.Example.W' (SingularityLab.Scalar.Example.W'' t) t
```

#### `SingularityLab.Scalar.Example.focusing_contDiff`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∃ t ∈ Set.Ioc 0 SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.W t = 0
```

#### `SingularityLab.Scalar.Example.deriv_W_zero`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv SingularityLab.Scalar.Example.W 0 = -(27 / 25)
```

#### `SingularityLab.Scalar.Example.W'_zero`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.W' 0 = -SingularityLab.Scalar.Example.κ
```

#### `SingularityLab.Scalar.Example.a`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → ℝ
```

#### `SingularityLab.Scalar.Example.hasDerivAt_W`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), HasDerivAt SingularityLab.Scalar.Example.W (SingularityLab.Scalar.Example.W' t) t
```

#### `SingularityLab.Scalar.Example.W''_zero`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.W'' 0 = 6 / 25
```

#### `SingularityLab.Scalar.Example.W_zero`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.W 0 = 1
```

#### `SingularityLab.Scalar.Example.W'.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), SingularityLab.Scalar.Example.W' t = (-3 * (1 - t) ^ 2 - 24) / 25
```

#### `SingularityLab.Scalar.Example.contDiff_W`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (n : WithTop ℕ∞), ContDiff ℝ n SingularityLab.Scalar.Example.W
```

#### `SingularityLab.Scalar.Example.κ.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.κ = 27 / 25
```

#### `SingularityLab.Scalar.Example.a.eq_1`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (_t : ℝ), SingularityLab.Scalar.Example.a _t = 1 / 4
```

#### `SingularityLab.Scalar.Example.comparison`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ t ∈ Set.Icc 0 SingularityLab.Scalar.Example.T,
  0 < SingularityLab.Scalar.Example.W t →
    SingularityLab.Scalar.Example.W'' t ≤ SingularityLab.Scalar.Example.a t * SingularityLab.Scalar.Example.W t
```

#### `SingularityLab.Scalar.Example.focusing`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∃ t ∈ Set.Ioc 0 SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.W t = 0
```

#### `SingularityLab.Scalar.Example.W_one`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Scalar.Example.W 1 = 0
```

#### `SingularityLab.Scalar.Example.defect_eq`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Scalar.Example.a t * SingularityLab.Scalar.Example.W t - SingularityLab.Scalar.Example.W'' t =
    (1 - t) ^ 3 / 100
```

#### `SingularityLab.Scalar.Example.W'`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → ℝ
```

#### `SingularityLab.Scalar.Example.κ`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ
```

#### `SingularityLab.Scalar.Example.W''`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → ℝ
```

#### `SingularityLab.Scalar.Example.T`

def；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ
```

#### `SingularityLab.Scalar.Example.new_and_not_old`

theorem；模块 `SingularityLab.Scalar.Example`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (ContDiff ℝ (↑⊤) SingularityLab.Scalar.Example.W ∧
    ContinuousOn SingularityLab.Scalar.Example.a (Set.Icc 0 SingularityLab.Scalar.Example.T) ∧
      (∀ t ∈ Set.Icc 0 SingularityLab.Scalar.Example.T, 0 ≤ SingularityLab.Scalar.Example.a t) ∧
        SingularityLab.Scalar.Example.W 0 = 1 ∧
          deriv SingularityLab.Scalar.Example.W 0 = -SingularityLab.Scalar.Example.κ ∧
            (∀ t ∈ Set.Icc 0 SingularityLab.Scalar.Example.T,
                0 < SingularityLab.Scalar.Example.W t →
                  deriv (deriv SingularityLab.Scalar.Example.W) t ≤
                    SingularityLab.Scalar.Example.a t * SingularityLab.Scalar.Example.W t) ∧
              ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t <
                  SingularityLab.Scalar.Example.κ ∧
                1 ≤
                  (SingularityLab.Scalar.Example.κ -
                      ∫ (t : ℝ) in 0..SingularityLab.Scalar.Example.T, SingularityLab.Scalar.Example.a t) *
                    SingularityLab.Scalar.Example.T) ∧
  ¬∀ t ∈ Set.Icc 0 SingularityLab.Scalar.Example.T,
      0 < SingularityLab.Scalar.Example.W t → deriv (deriv SingularityLab.Scalar.Example.W) t ≤ 0
```

#### `SingularityLab.Scalar.comparison_of_raychaudhuri`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℝ} {W W'' : ℝ → ℝ} {t a σsq R : ℝ},
  0 < d → 0 < W t → 0 ≤ σsq → -(d * a) ≤ R → W'' t = -((R + σsq) / d) * W t → W'' t ≤ a * W t
```

#### `SingularityLab.Scalar.expansion.eq_1`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (d : ℝ) (W W' : ℝ → ℝ) (t : ℝ), SingularityLab.Scalar.expansion d W W' t = d * W' t / W t
```

#### `SingularityLab.Scalar.expansion`

def；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
```

#### `SingularityLab.Scalar.expansion_tendsto_atBot`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℝ} {W W' : ℝ → ℝ} {t₀ : ℝ},
  0 < d →
    ContinuousAt W t₀ →
      ContinuousAt W' t₀ →
        W t₀ = 0 →
          W' t₀ < 0 →
            (∀ᶠ (s : ℝ) in nhdsWithin t₀ (Set.Iio t₀), 0 < W s) →
              Filter.Tendsto (SingularityLab.Scalar.expansion d W W') (nhdsWithin t₀ (Set.Iio t₀)) Filter.atBot
```

#### `SingularityLab.Scalar.hasDerivAt_expansion`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ},
  d ≠ 0 →
    HasDerivAt W (W' t) t →
      HasDerivAt W' (W'' t) t →
        W t ≠ 0 →
          HasDerivAt (SingularityLab.Scalar.expansion d W W')
            (d * W'' t / W t - SingularityLab.Scalar.expansion d W W' t ^ 2 / d) t
```

#### `SingularityLab.Scalar.expansion_riccati`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ},
  d ≠ 0 →
    HasDerivAt W (W' t) t →
      HasDerivAt W' (W'' t) t →
        W t ≠ 0 →
          deriv (SingularityLab.Scalar.expansion d W W') t + SingularityLab.Scalar.expansion d W W' t ^ 2 / d =
            d * W'' t / W t
```

#### `SingularityLab.Scalar.scalar_raychaudhuri_iff`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ},
  d ≠ 0 →
    HasDerivAt W (W' t) t →
      HasDerivAt W' (W'' t) t →
        W t ≠ 0 →
          ∀ (σsq R : ℝ),
            deriv (SingularityLab.Scalar.expansion d W W') t =
                -(SingularityLab.Scalar.expansion d W W' t ^ 2 / d) - σsq - R ↔
              W'' t = -((R + σsq) / d) * W t
```

#### `SingularityLab.Scalar.scalar_raychaudhuri_budget_focusing`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ},
  0 < d →
    (∀ (t : ℝ), HasDerivAt W (W' t) t) →
      (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
        Continuous W'' →
          ContinuousOn a (Set.Icc 0 T) →
            (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
              W 0 = 1 →
                SingularityLab.Scalar.expansion d W W' 0 = -(d * κ) →
                  (∀ t ∈ Set.Icc 0 T,
                      0 < W t →
                        deriv (SingularityLab.Scalar.expansion d W W') t =
                          -(SingularityLab.Scalar.expansion d W W' t ^ 2 / d) - σsq t - R t) →
                    (∀ t ∈ Set.Icc 0 T, 0 ≤ σsq t) →
                      (∀ t ∈ Set.Icc 0 T, -(d * a t) ≤ R t) →
                        ∫ (t : ℝ) in 0..T, a t < κ → 1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T → ∃ t ∈ Set.Ioc 0 T, W t = 0
```

#### `SingularityLab.Scalar.budget_focusing_theta_blowup`

theorem；模块 `SingularityLab.Scalar.ThetaBridge`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d T κ : ℝ} {W W' W'' a : ℝ → ℝ},
  0 < d →
    (∀ (t : ℝ), HasDerivAt W (W' t) t) →
      (∀ (t : ℝ), HasDerivAt W' (W'' t) t) →
        Continuous W'' →
          ContinuousOn a (Set.Icc 0 T) →
            (∀ t ∈ Set.Icc 0 T, 0 ≤ a t) →
              W 0 = 1 →
                W' 0 = -κ →
                  (∀ t ∈ Set.Icc 0 T, 0 < W t → W'' t ≤ a t * W t) →
                    ∫ (t : ℝ) in 0..T, a t < κ →
                      1 ≤ (κ - ∫ (t : ℝ) in 0..T, a t) * T →
                        ∃ t₀ ∈ Set.Ioc 0 T,
                          W t₀ = 0 ∧
                            (∀ s ∈ Set.Ico 0 t₀, 0 < W s) ∧
                              Filter.Tendsto (SingularityLab.Scalar.expansion d W W') (nhdsWithin t₀ (Set.Iio t₀))
                                Filter.atBot
```

审计结论行：`SG-AUDIT PASS: 78 constants checked (63 public listed); every axiom closure ⊆ [propext, Classical.choice, Quot.sound]`
