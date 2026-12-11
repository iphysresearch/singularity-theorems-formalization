# SG-02 指定声明完整类型（区间端点、最大性、类光商、焦点边界；自动生成自 `logs/sg02_run2/audit.log`）

共 36 项；缺失 无。

#### `SingularityLab.Scalar.budget_no_positive`

theorem；模块 `SingularityLab.Scalar.LocalBudget`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ},
  (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W' t) (Set.Icc t₀ t₁) t) →
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Set.Icc t₀ t₁) t) →
      ContinuousOn W'' (Set.Icc t₀ t₁) →
        ContinuousOn a (Set.Icc t₀ t₁) →
          (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
            W t₀ = 1 →
              W' t₀ = -κ →
                (∀ t ∈ Set.Icc t₀ t₁, W'' t ≤ a t * W t) →
                  ∫ (t : ℝ) in t₀..t₁, a t < κ →
                    1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) → (∀ t ∈ Set.Icc t₀ t₁, 0 < W t) → False
```

#### `SingularityLab.Scalar.budget_focusing_local`

theorem；模块 `SingularityLab.Scalar.LocalBudget`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' W'' a : ℝ → ℝ} {t₀ t₁ κ : ℝ},
  (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W' t) (Set.Icc t₀ t₁) t) →
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W' (W'' t) (Set.Icc t₀ t₁) t) →
      ContinuousOn W'' (Set.Icc t₀ t₁) →
        ContinuousOn a (Set.Icc t₀ t₁) →
          (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
            W t₀ = 1 →
              W' t₀ = -κ →
                (∀ t ∈ Set.Icc t₀ t₁, 0 < W t → W'' t ≤ a t * W t) →
                  ∫ (t : ℝ) in t₀..t₁, a t < κ →
                    1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) → ∃ t ∈ Set.Ioc t₀ t₁, W t = 0
```

#### `SingularityLab.MatrixODE.matrix_budget_focusing`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      ∀ {t₁ κ : ℝ} {a : ℝ → ℝ},
        0 < d →
          Set.Icc t₀ t₁ ⊆ S →
            (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
              (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
                (∀ t ∈ S, (K t).transpose = K t) →
                  ContinuousOn (fun t => (K t).trace) (Set.Icc t₀ t₁) →
                    (A t₀).det ≠ 0 →
                      SingularityLab.MatrixODE.wronskian (A t₀) (P t₀) = 0 →
                        SingularityLab.MatrixODE.theta (A t₀) (P t₀) = -(↑d * κ) →
                          ContinuousOn a (Set.Icc t₀ t₁) →
                            (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
                              (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ (K t).trace) →
                                ∫ (t : ℝ) in t₀..t₁, a t < κ →
                                  1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) → ∃ t ∈ Set.Ioc t₀ t₁, (A t).det = 0
```

#### `SingularityLab.Geometry.LorentzMetric.focusing_timelike`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          0 < d →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {t₀ t₁ κ : ℝ} {a : ℝ → ℝ},
                Set.Icc t₀ t₁ ⊆ S →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                    (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                      (M.jacobiMat γ e J t₀).det ≠ 0 →
                        SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                          SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(↑d * κ) →
                            ContinuousOn a (Set.Icc t₀ t₁) →
                              (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
                                (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                                  ∫ (t : ℝ) in t₀..t₁, a t < κ →
                                    1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) →
                                      ∃ t ∈ Set.Ioc t₀ t₁, (M.jacobiMat γ e J t).det = 0
```

#### `SingularityLab.Geometry.LorentzMetric.focusing_null`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          0 < d →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {t₀ t₁ κ : ℝ} {a : ℝ → ℝ},
                Set.Icc t₀ t₁ ⊆ S →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                    (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                      (M.jacobiMat γ e J t₀).det ≠ 0 →
                        SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                          SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(↑d * κ) →
                            ContinuousOn a (Set.Icc t₀ t₁) →
                              (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
                                (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                                  ∫ (t : ℝ) in t₀..t₁, a t < κ →
                                    1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) →
                                      ∃ t ∈ Set.Ioc t₀ t₁, (M.jacobiMat γ e J t).det = 0
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_budget`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          0 < d →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
                a ∈ S →
                  a < t₁ →
                    Set.Icc t₁ t₂ ⊆ S →
                      (∀ (j : Fin d), J j a = 0) →
                        (∀ (j : Fin d), M.covD γ (J j) a = e j a) →
                          (M.jacobiMat γ e J t₁).det ≠ 0 →
                            SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₁) (M.jacobiMat' γ e J t₁) = -(↑d * κ) →
                              ContinuousOn α (Set.Icc t₁ t₂) →
                                (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                                  (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                                    ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                      1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                        ∃ b ∈ Set.Ioc t₁ t₂, M.IsConjugate γ S a b
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_budget_null`

theorem；模块 `SingularityLab.Geometry.ConjugateNull`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          0 < d →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
                a ∈ S →
                  a < t₁ →
                    Set.Icc t₁ t₂ ⊆ S →
                      (∀ (j : Fin d), J j a = 0) →
                        (∀ (j : Fin d), M.covD γ (J j) a = e j a) →
                          (M.jacobiMat γ e J t₁).det ≠ 0 →
                            SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₁) (M.jacobiMat' γ e J t₁) = -(↑d * κ) →
                              ContinuousOn α (Set.Icc t₁ t₂) →
                                (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                                  (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                                    ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                      1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                        ∃ b ∈ Set.Ioc t₁ t₂, M.IsConjugate γ S a b
```

#### `SingularityLab.Geometry.LorentzMetric.focal_of_budget`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ} {Hs : M.HypersurfacePatch Fs} {t₀ t₁ κ : ℝ} {y₀ : Fs} {u : Fin d → Fs}
  {α : ℝ → ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          0 < d →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              Set.Icc t₀ t₁ ⊆ S →
                SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
                  (M.jacobiMat γ e J t₀).det ≠ 0 →
                    SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = -(↑d * κ) →
                      ContinuousOn α (Set.Icc t₀ t₁) →
                        (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ α t) →
                          (∀ t ∈ Set.Icc t₀ t₁, -(↑d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                            ∫ (t : ℝ) in t₀..t₁, α t < κ →
                              1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, α t) * (t₁ - t₀) →
                                ∃ b ∈ Set.Ioc t₀ t₁, SingularityLab.Geometry.LorentzMetric.IsFocal Hs γ S t₀ y₀ b
```

#### `SingularityLab.Geometry.LorentzMetric.focal_of_index_neg`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ}
  {γ X : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ} {Hs : M.HypersurfacePatch Fs} {t₀ b : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            t₀ ≤ b →
              Set.Icc t₀ b ⊆ S →
                SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
                  (∀ (j : Fin d), (fderiv ℝ Hs.φ y₀) (u j) = e j t₀) →
                    (∀ t ∈ Set.Icc t₀ b, ((M.g (γ t)) (deriv γ t)) (X t) = 0) →
                      (∀ t ∈ Set.Icc t₀ b, ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0) →
                        (∀ t ∈ Set.Icc t₀ b, DifferentiableAt ℝ X t) →
                          (∀ t ∈ Set.Icc t₀ b, ContinuousAt (M.covD γ X) t) →
                            ∀ {w : Fs},
                              X t₀ = (fderiv ℝ Hs.φ y₀) w →
                                X b = 0 →
                                  M.indexGeom γ X t₀ b - Hs.secondFF y₀ w w < 0 →
                                    ∃ t ∈ Set.Ioc t₀ b, SingularityLab.Geometry.LorentzMetric.IsFocal Hs γ S t₀ y₀ t
```

#### `SingularityLab.Geometry.LorentzMetric.IsConjugate`

def；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → Set ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocal`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.HypersurfacePatch Fs → (ℝ → E) → Set ℝ → ℝ → Fs → ℝ → Prop
```

#### `SingularityLab.MatrixODE.index_nonneg_point_source`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
  IsOpen S →
    IsPreconnected S →
      a ≤ b →
        Set.Icc a b ⊆ S →
          (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
            (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
              (∀ t ∈ S, (K t).transpose = K t) →
                (∀ t ∈ Set.Icc a b, ContinuousAt K t) →
                  A a = 0 →
                    P a = 1 →
                      (∀ t ∈ Set.Ioc a b, (A t).det ≠ 0) →
                        (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                          (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                            V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          ∀ {J : Fin d → ℝ → E},
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {a b : ℝ},
                a ≤ b →
                  Set.Icc a b ⊆ S →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), M.covD γ (J j) a = e j a) →
                        (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (X t) = 0) →
                          (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0) →
                            (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ X t) →
                              (∀ t ∈ Set.Icc a b, ContinuousAt (M.covD γ X) t) →
                                X a = 0 → X b = 0 → M.indexGeom γ X a b < 0 → ∃ t ∈ Set.Ioc a b, M.IsConjugate γ S a t
```

#### `SingularityLab.Geometry.LorentzMetric.IsMaximalGeodesic`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E},
  x₀ ∈ M.U →
    ∀ (v₀ : E) (t₀ : ℝ),
      ∃ γ I,
        t₀ ∈ I ∧
          γ t₀ = x₀ ∧
            deriv γ t₀ = v₀ ∧
              M.IsMaximalGeodesic γ I ∧
                ∀ (γ' : ℝ → E) (J : Set ℝ),
                  M.IsGeodesic γ' J → t₀ ∈ J → γ' t₀ = x₀ → deriv γ' t₀ = v₀ → J ⊆ I ∧ Set.EqOn γ' γ J
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.eqOn`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ},
  M.IsGeodesic γ₁ I₁ →
    M.IsGeodesic γ₂ I₂ →
      ∀ {t₀ : ℝ},
        t₀ ∈ I₁ →
          t₀ ∈ I₂ →
            γ₁ t₀ = γ₂ t₀ →
              deriv γ₁ t₀ = deriv γ₂ t₀ → Set.EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ Set.EqOn (deriv γ₁) (deriv γ₂) (I₁ ∩ I₂)
```

#### `SingularityLab.Geometry.Minkowski.maximal_timeline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsMaximalGeodesic SingularityLab.Geometry.Minkowski.timeline Set.univ
```

#### `SingularityLab.Geometry.IsLorentzian.nonneg_of_perp_null`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → 0 ≤ (b w) w
```

#### `SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → (b w) w = 0 → ∃ c, w = c • k
```

#### `SingularityLab.Geometry.IsLorentzian.pos_of_perp_null_not_mem`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → (∀ (c : ℝ), w ≠ c • k) → 0 < (b w) w
```

#### `SingularityLab.Geometry.IsLorentzian.screen_form_well_defined`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {k v w : E}, (b k) k = 0 → (b k) v = 0 → (b k) w = 0 → ∀ (α β : ℝ), (b (v + α • k)) (w + β • k) = (b v) w
```

#### `SingularityLab.Geometry.LorentzMetric.riem_null_well_defined`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x k : E},
  x ∈ M.U → ∀ (v w : E) (c c' : ℝ), ((M.g x) (w + c' • k)) (M.riem x (v + c • k) k k) = ((M.g x) w) (M.riem x v k k)
```

#### `SingularityLab.Geometry.LorentzMetric.tidal_trace_null`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    Module.finrank ℝ E = d + 1 + 1 → ∀ {t : ℝ}, t ∈ S → (M.tidal γ e t).trace = M.ricci (γ t) (deriv γ t) (deriv γ t)
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange_null`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e e' J : Fin d → ℝ → E} {S : Set ℝ} {l l' : ℝ → E},
  M.IsNullFrame γ l e S →
    M.IsNullFrame γ l' e' S →
      Module.finrank ℝ E = d + 1 + 1 →
        ∀ {t : ℝ},
          t ∈ S →
            (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
              (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (M.covD γ (J j) t) = 0) →
                M.frameChange γ e e' t * (M.frameChange γ e e' t).transpose = 1 ∧
                  M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
                    M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
                      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t).transpose
```

#### `SingularityLab.Geometry.LorentzMetric.degenerate_null`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ {t₀ t : ℝ},
        t₀ ∈ S →
          t ∈ S →
            (M.jacobiMat γ e J t₀).det ≠ 0 →
              (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
                (M.jacobiMat γ e J t).det = 0 →
                  ∃ c, c ≠ 0 ∧ (∃ α, ∑ j, c j • J j t = α • deriv γ t) ∧ ∀ (α : ℝ), ∑ j, c j • J j t₀ ≠ α • deriv γ t₀
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero_null`

theorem；模块 `SingularityLab.Geometry.ConjugateNull`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            ∀ {a b : ℝ},
              a ∈ S →
                b ∈ S →
                  a < b →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), M.covD γ (J j) a = e j a) → (M.jacobiMat γ e J b).det = 0 → M.IsConjugate γ S a b
```

#### `SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom_quotient`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    ∀ {t : ℝ},
      t ∈ S →
        ∀ {f : ℝ → ℝ},
          DifferentiableAt ℝ f t →
            DifferentiableAt ℝ X t →
              ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0 →
                M.indexIntegrandGeom γ (fun s => X s + f s • deriv γ s) t = M.indexIntegrandGeom γ X t
```

#### `SingularityLab.Geometry.LorentzMetric.indexGeom_quotient`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    ∀ {a b : ℝ},
      a ≤ b →
        Set.Icc a b ⊆ S →
          ∀ {f : ℝ → ℝ},
            (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) →
              (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ X t) →
                (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0) →
                  M.indexGeom γ (fun s => X s + f s • deriv γ s) a b = M.indexGeom γ X a b
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg_null_quot`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          ∀ {J : Fin d → ℝ → E},
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {a b : ℝ},
                a ≤ b →
                  Set.Icc a b ⊆ S →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), M.covD γ (J j) a = e j a) →
                        (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (X t) = 0) →
                          (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0) →
                            (∀ t ∈ S, DifferentiableAt ℝ X t) →
                              (∀ t ∈ Set.Icc a b, ContinuousAt (M.covD γ X) t) →
                                ∀ {α β : ℝ},
                                  X a = α • deriv γ a →
                                    X b = β • deriv γ b →
                                      M.indexGeom γ X a b < 0 → ∃ t ∈ Set.Ioc a b, M.IsConjugate γ S a t
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_secondFF`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs},
  y ∈ Hs.V → ∀ (u v : Fs), ((M.g (Hs.φ y)) (Hs.weingarten y u)) ((fderiv ℝ Hs.φ y) v) = -Hs.secondFF y u v
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.normal_variation_data`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    (0, 0) ∈ O →
      ∀ {σ : ℝ → Fs} {u : Fs},
        HasDerivAt σ u 0 →
          σ 0 ∈ Hs.V →
            ((fun s => F (s, 0)) =ᶠ[nhds 0] fun s => Hs.φ (σ s)) →
              ((fun s => deriv (fun τ => F (s, τ)) 0) =ᶠ[nhds 0] fun s => Hs.N (σ s)) →
                deriv (fun s => F (s, 0)) 0 = (fderiv ℝ Hs.φ (σ 0)) u ∧
                  M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun s => F (s, τ)) 0) 0 = Hs.weingarten (σ 0) u
```

#### `SingularityLab.Geometry.LorentzMetric.wronskian_focal`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ} {Hs : M.HypersurfacePatch Fs} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 →
      t₀ ∈ S →
        SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
          SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.theta_focal`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ} {Hs : M.HypersurfacePatch Fs} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  M.IsTimelikeFrame γ e S →
    t₀ ∈ S →
      SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
        (∀ (j : Fin d), (fderiv ℝ Hs.φ y₀) (u j) = e j t₀) →
          M.jacobiMat γ e J t₀ = 1 ∧
            SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) =
              -∑ j, Hs.secondFF y₀ (u j) (u j)
```

#### `SingularityLab.Geometry.LorentzMetric.focal_of_det_zero`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ} {Hs : M.HypersurfacePatch Fs} {t₀ b : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            t₀ ∈ S →
              b ∈ S →
                t₀ < b →
                  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
                    (M.jacobiMat γ e J t₀).det ≠ 0 →
                      (M.jacobiMat γ e J b).det = 0 → SingularityLab.Geometry.LorentzMetric.IsFocal Hs γ S t₀ y₀ b
```

#### `SingularityLab.Geometry.LorentzMetric.wronskian_point_source`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    ∀ {a : ℝ},
      a ∈ S →
        (∀ (j : Fin d), J j a = 0) →
          (∀ (j : Fin d), M.covD γ (J j) a = e j a) →
            SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J a) (M.jacobiMat' γ e J a) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_det_zero`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            ∀ {a b : ℝ},
              a ∈ S →
                b ∈ S →
                  a < b →
                    (∀ (j : Fin d), J j a = 0) →
                      (∀ (j : Fin d), M.covD γ (J j) a = e j a) → (M.jacobiMat γ e J b).det = 0 → M.IsConjugate γ S a b
```

审计结论行：`SG-AUDIT PASS: 938 constants checked (645 public listed); every axiom closure ⊆ [propext, Classical.choice, Quot.sound]`
