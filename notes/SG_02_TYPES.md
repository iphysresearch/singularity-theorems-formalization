# SG-02 完整类型附录（自动生成自 `logs/sg02_run2/audit.log`）

SG-02 新增模块中共 582 个公开声明（SG-01 冻结模块见 `SG_01_TYPES.md`）；类型为 Lean 实际打印。

#### `SingularityLab.Analysis.exists_linearODE`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
  {I : Set ℝ},
  IsOpen I →
    I.OrdConnected →
      ContinuousOn A I →
        ∀ {c d t₀ : ℝ},
          c ∈ I →
            d ∈ I → t₀ ∈ Set.Icc c d → ∀ (x₀ : F), ∃ α, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc c d, HasDerivAt α ((A t) (α t)) t
```

#### `SingularityLab.Analysis.exists_backward`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
  {a b : ℝ},
  ContinuousOn A (Set.Icc a b) →
    ∀ {t₀ : ℝ},
      t₀ ∈ Set.Icc a b →
        ∀ (x₀ : F), ∃ α, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc a t₀, HasDerivWithinAt α ((A t) (α t)) (Set.Icc a t₀) t
```

#### `SingularityLab.Analysis.exists_linearODE_Icc`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
  {a b : ℝ},
  ContinuousOn A (Set.Icc a b) →
    ∀ {t₀ : ℝ},
      t₀ ∈ Set.Icc a b →
        ∀ (x₀ : F), ∃ α, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc a b, HasDerivWithinAt α ((A t) (α t)) (Set.Icc a b) t
```

#### `SingularityLab.Analysis.exists_forward`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
  {a b : ℝ},
  ContinuousOn A (Set.Icc a b) →
    ∀ {t₀ : ℝ},
      t₀ ∈ Set.Icc a b →
        ∀ (x₀ : F), ∃ α, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc t₀ b, HasDerivWithinAt α ((A t) (α t)) (Set.Icc t₀ b) t
```

#### `SingularityLab.Analysis.hasDerivWithinAt_glue`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {f : ℝ → F → F} {α β : ℝ → F} {p c q : ℝ},
  p ≤ c →
    c ≤ q →
      (∀ t ∈ Set.Icc p c, HasDerivWithinAt α (f t (α t)) (Set.Icc p c) t) →
        (∀ t ∈ Set.Icc c q, HasDerivWithinAt β (f t (β t)) (Set.Icc c q) t) →
          α c = β c →
            ∀ t ∈ Set.Icc p q,
              HasDerivWithinAt (fun s => if s ≤ c then α s else β s) (f t (if t ≤ c then α t else β t)) (Set.Icc p q) t
```

#### `SingularityLab.Analysis.exists_local`

theorem；模块 `SingularityLab.Analysis.LinearODE`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {A : ℝ → F →L[ℝ] F}
  {a b : ℝ},
  ContinuousOn A (Set.Icc a b) →
    ∀ {C : ℝ},
      (∀ t ∈ Set.Icc a b, ‖A t‖ ≤ C) →
        1 ≤ C →
          ∀ {s : ℝ},
            s ∈ Set.Icc a b →
              ∀ (x : F),
                ∃ β,
                  β s = x ∧
                    ∀ t ∈ Set.Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C))),
                      HasDerivWithinAt β ((A t) (β t)) (Set.Icc (max a (s - 1 / (2 * C))) (min b (s + 1 / (2 * C)))) t
```

#### `SingularityLab.Analysis.fderiv_fderiv_symm`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ}
  {n : WithTop ℕ∞},
  ContDiffAt ℝ n F q → 2 ≤ n → ∀ (v w : ℝ × ℝ), ((fderiv ℝ (fderiv ℝ F) q) v) w = ((fderiv ℝ (fderiv ℝ F) q) w) v
```

#### `SingularityLab.Analysis.hasDerivAt_slice_fst`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {G : ℝ × ℝ → X} {s t : ℝ},
  DifferentiableAt ℝ G (s, t) → HasDerivAt (fun σ => G (σ, t)) ((fderiv ℝ G (s, t)) (1, 0)) s
```

#### `SingularityLab.Analysis.differentiableAt_fderiv_fderiv_apply`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q →
    ∀ (v w : ℝ × ℝ), DifferentiableAt ℝ (fun r => ((fderiv ℝ (fderiv ℝ F) r) v) w) q
```

#### `SingularityLab.Analysis.minSmoothness_two_le_three`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  minSmoothness ℝ 2 ≤ 3
```

#### `SingularityLab.Analysis.hasDerivAt_slice_snd`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {G : ℝ × ℝ → X} {s t : ℝ},
  DifferentiableAt ℝ G (s, t) → HasDerivAt (fun τ => G (s, τ)) ((fderiv ℝ G (s, t)) (0, 1)) t
```

#### `SingularityLab.Analysis.differentiableAt_fderiv_apply`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  DifferentiableAt ℝ (fderiv ℝ F) q → ∀ (v : ℝ × ℝ), DifferentiableAt ℝ (fun r => (fderiv ℝ F r) v) q
```

#### `SingularityLab.Analysis.fderiv3_symm₁₂`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  ContDiffAt ℝ 3 F q →
    ∀ (u v w : ℝ × ℝ), (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q) u) v) w = (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q) v) u) w
```

#### `SingularityLab.Analysis.fderiv3_symm₂₃`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  ContDiffAt ℝ 3 F q →
    ∀ (u v w : ℝ × ℝ), (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q) u) v) w = (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q) u) w) v
```

#### `SingularityLab.Analysis.fderiv_fderiv_apply`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  DifferentiableAt ℝ (fderiv ℝ F) q →
    ∀ (v w : ℝ × ℝ), (fderiv ℝ (fun r => (fderiv ℝ F r) v) q) w = ((fderiv ℝ (fderiv ℝ F) q) w) v
```

#### `SingularityLab.Analysis.fderiv_fderiv_fderiv_apply`

theorem；模块 `SingularityLab.Analysis.Partial`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] {F : ℝ × ℝ → X} {q : ℝ × ℝ},
  DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q →
    ∀ (v w u : ℝ × ℝ),
      (fderiv ℝ (fun r => ((fderiv ℝ (fderiv ℝ F) r) v) w) q) u = (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) q) u) v) w
```

#### `SingularityLab.Geometry.IsLorentzian.negIndex_le_one`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ}
  [FiniteDimensional ℝ E],
  SingularityLab.Geometry.IsLorentzian b →
    ∀ (W : Submodule ℝ E), (∀ w ∈ W, w ≠ 0 → (b w) w < 0) → Module.finrank ℝ ↥W ≤ 1
```

#### `SingularityLab.Geometry.IsLorentzian.injective`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → Function.Injective ⇑b
```

#### `SingularityLab.Geometry.IsLorentzian`

def；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → Prop
```

#### `SingularityLab.Geometry.symm_form_comb`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsSymmForm b →
    ∀ (a c : ℝ) (x y : E), (b (a • x + c • y)) (a • x + c • y) = a ^ 2 * (b x) x + 2 * a * c * (b x) y + c ^ 2 * (b y) y
```

#### `SingularityLab.Geometry.IsLorentzian.eq_zero_of_forall`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {v : E}, (∀ (w : E), (b v) w = 0) → v = 0
```

#### `SingularityLab.Geometry.IsLorentzian.lorentz_index_one`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ (x y : E), (∀ (a c : ℝ), a ≠ 0 ∨ c ≠ 0 → (b (a • x + c • y)) (a • x + c • y) < 0) → False
```

#### `SingularityLab.Geometry.IsLorentzian.nonneg_of_perp_null`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → 0 ≤ (b w) w
```

#### `SingularityLab.Geometry.IsLorentzian.screen_form_well_defined`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {k v w : E}, (b k) k = 0 → (b k) v = 0 → (b k) w = 0 → ∀ (α β : ℝ), (b (v + α • k)) (w + β • k) = (b v) w
```

#### `SingularityLab.Geometry.IsLorentzian.isInvertible`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ}
  [FiniteDimensional ℝ E], SingularityLab.Geometry.IsLorentzian b → b.IsInvertible
```

#### `SingularityLab.Geometry.IsLorentzian.symm`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ (u v : E), (b u) v = (b v) u
```

#### `SingularityLab.Geometry.IsSymmForm`

def；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → Prop
```

#### `SingularityLab.Geometry.IsLorentzian.negIndex_ge_one`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∃ e₀, e₀ ≠ 0 ∧ ∀ (c : ℝ), c ≠ 0 → (b (c • e₀)) (c • e₀) < 0
```

#### `SingularityLab.Geometry.IsLorentzian.pos_of_perp_null_not_mem`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → (∀ (c : ℝ), w ≠ c • k) → 0 < (b w) w
```

#### `SingularityLab.Geometry.IsLorentzian.eq_smul_of_perp_null`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {k w : E}, (b k) k = 0 → k ≠ 0 → (b k) w = 0 → (b w) w = 0 → ∃ c, w = c • k
```

#### `SingularityLab.Geometry.IsLorentzian.pos_of_perp_timelike`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {T w : E}, (b T) T < 0 → (b T) w = 0 → w ≠ 0 → 0 < (b w) w
```

#### `SingularityLab.Geometry.exists_comb_perp`

theorem；模块 `SingularityLab.Geometry.Lorentz`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ) (e x y : E),
  ∃ a c, (a ≠ 0 ∨ c ≠ 0) ∧ (b e) (a • x + c • y) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.Dg_symm`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (z u v : E), (((fderiv ℝ M.g x) z) u) v = (((fderiv ℝ M.g x) z) v) u
```

#### `SingularityLab.Geometry.rot3L_apply`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E),
  (((SingularityLab.Geometry.rot3L D) u) v) w = ((D w) u) v
```

#### `SingularityLab.Geometry.koszulL_apply`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E),
  (((SingularityLab.Geometry.koszulL D) u) v) w = 1 / 2 * (((D u) v) w + ((D v) u) w - ((D w) u) v)
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffAt_fderiv_g`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ContDiffAt ℝ (↑⊤) (fderiv ℝ M.g) x
```

#### `SingularityLab.Geometry.LorentzMetric.U`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → Set E
```

#### `SingularityLab.Geometry.LorentzMetric.Γ_symm`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E],
  x ∈ M.U → ∀ (u v : E), ((M.Γ x) u) v = ((M.Γ x) v) u
```

#### `SingularityLab.Geometry.LorentzMetric.mk.noConfusion`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {P : Sort u} →
        {U : Set E} →
          {isOpen_U : IsOpen U} →
            {g : E → E →L[ℝ] E →L[ℝ] ℝ} →
              {smooth : ContDiffOn ℝ (↑⊤) g U} →
                {lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)} →
                  {U' : Set E} →
                    {isOpen_U' : IsOpen U'} →
                      {g' : E → E →L[ℝ] E →L[ℝ] ℝ} →
                        {smooth' : ContDiffOn ℝ (↑⊤) g' U'} →
                          {lorentz' : ∀ x ∈ U', SingularityLab.Geometry.IsLorentzian (g' x)} →
                            { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz } =
                                { U := U', isOpen_U := isOpen_U', g := g', smooth := smooth', lorentz := lorentz' } →
                              (U ≍ U' → g ≍ g' → P) → P
```

#### `SingularityLab.Geometry.LorentzMetric.casesOn`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {motive : SingularityLab.Geometry.LorentzMetric E → Sort u} →
        (t : SingularityLab.Geometry.LorentzMetric E) →
          ((U : Set E) →
              (isOpen_U : IsOpen U) →
                (g : E → E →L[ℝ] E →L[ℝ] ℝ) →
                  (smooth : ContDiffOn ℝ (↑⊤) g U) →
                    (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)) →
                      motive { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz }) →
            motive t
```

#### `SingularityLab.Geometry.LorentzMetric.g`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.Γ_unique`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E],
  x ∈ M.U →
    ∀ (C : E →L[ℝ] E →L[ℝ] E),
      (∀ (u v : E), (C u) v = (C v) u) →
        (∀ (z v w : E), (((fderiv ℝ M.g x) z) v) w = ((M.g x) ((C z) v)) w + ((M.g x) v) ((C z) w)) → C = M.Γ x
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffAt_Γ`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E], x ∈ M.U → ContDiffAt ℝ (↑⊤) M.Γ x
```

#### `SingularityLab.Geometry.LorentzMetric.smooth`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (self : SingularityLab.Geometry.LorentzMetric E), ContDiffOn ℝ (↑⊤) self.g self.U
```

#### `SingularityLab.Geometry.LorentzMetric.isOpen_U`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (self : SingularityLab.Geometry.LorentzMetric E), IsOpen self.U
```

#### `SingularityLab.Geometry.LorentzMetric.differentiableAt_Γ`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E], x ∈ M.U → DifferentiableAt ℝ M.Γ x
```

#### `SingularityLab.Geometry.koszulL`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.differentiableAt_g`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → DifferentiableAt ℝ M.g x
```

#### `SingularityLab.Geometry.LorentzMetric.ctorIdx`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  {inst : NormedAddCommGroup E} → {inst_1 : NormedSpace ℝ E} → SingularityLab.Geometry.LorentzMetric E → ℕ
```

#### `SingularityLab.Geometry.LorentzMetric.noConfusionType`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_2} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        SingularityLab.Geometry.LorentzMetric E →
          {E' : Type u_2} →
            [inst' : NormedAddCommGroup E'] →
              [inst'_1 : NormedSpace ℝ E'] → SingularityLab.Geometry.LorentzMetric E' → Sort u
```

#### `SingularityLab.Geometry.LorentzMetric.symm`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ∀ (u v : E), ((M.g x) u) v = ((M.g x) v) u
```

#### `SingularityLab.Geometry.LorentzMetric.g_Γ`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E],
  x ∈ M.U →
    ∀ (u v w : E),
      ((M.g x) (((M.Γ x) u) v)) w =
        1 / 2 * ((((fderiv ℝ M.g x) u) v) w + (((fderiv ℝ M.g x) v) u) w - (((fderiv ℝ M.g x) w) u) v)
```

#### `SingularityLab.Geometry.LorentzMetric.mk`

other；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (U : Set E) →
        IsOpen U →
          (g : E → E →L[ℝ] E →L[ℝ] ℝ) →
            ContDiffOn ℝ (↑⊤) g U →
              (∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)) → SingularityLab.Geometry.LorentzMetric E
```

#### `SingularityLab.Geometry.hasFDerivAt_apply₂`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F : Type u_2} {G : Type u_3} {H : Type u_4}
  [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace ℝ G]
  [inst_6 : NormedAddCommGroup H] [inst_7 : NormedSpace ℝ H] {c : E → F →L[ℝ] G →L[ℝ] H}
  {c' : E →L[ℝ] F →L[ℝ] G →L[ℝ] H} {x : E},
  HasFDerivAt c c' x →
    ∀ (u : F) (v : G),
      HasFDerivAt (fun y => ((c y) u) v)
        (((ContinuousLinearMap.apply ℝ H) v ∘SL (ContinuousLinearMap.apply ℝ (G →L[ℝ] H)) u) ∘SL c') x
```

#### `SingularityLab.Geometry.LorentzMetric.isInvertible`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E], x ∈ M.U → (M.g x).IsInvertible
```

#### `SingularityLab.Geometry.LorentzMetric.rec`

other；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {motive : SingularityLab.Geometry.LorentzMetric E → Sort u} →
        ((U : Set E) →
            (isOpen_U : IsOpen U) →
              (g : E → E →L[ℝ] E →L[ℝ] ℝ) →
                (smooth : ContDiffOn ℝ (↑⊤) g U) →
                  (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)) →
                    motive { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz }) →
          (t : SingularityLab.Geometry.LorentzMetric E) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.mk.inj`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {U : Set E} {isOpen_U : IsOpen U}
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {smooth : ContDiffOn ℝ (↑⊤) g U}
  {lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)} {U_1 : Set E} {isOpen_U_1 : IsOpen U_1}
  {g_1 : E → E →L[ℝ] E →L[ℝ] ℝ} {smooth_1 : ContDiffOn ℝ (↑⊤) g_1 U_1}
  {lorentz_1 : ∀ x ∈ U_1, SingularityLab.Geometry.IsLorentzian (g_1 x)},
  { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz } =
      { U := U_1, isOpen_U := isOpen_U_1, g := g_1, smooth := smooth_1, lorentz := lorentz_1 } →
    U = U_1 ∧ g = g_1
```

#### `SingularityLab.Geometry.LorentzMetric.compat`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} [FiniteDimensional ℝ E],
  x ∈ M.U → ∀ (z v w : E), (((fderiv ℝ M.g x) z) v) w = ((M.g x) (((M.Γ x) z) v)) w + ((M.g x) v) (((M.Γ x) z) w)
```

#### `SingularityLab.Geometry.LorentzMetric`

other；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (E : Type u_2) → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Type u_2
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffAt_g`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ContDiffAt ℝ (↑⊤) M.g x
```

#### `SingularityLab.Geometry.LorentzMetric.lorentz`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (self : SingularityLab.Geometry.LorentzMetric E), ∀ x ∈ self.U, SingularityLab.Geometry.IsLorentzian (self.g x)
```

#### `SingularityLab.Geometry.LorentzMetric.Γ`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E →L[ℝ] E →L[ℝ] E
```

#### `SingularityLab.Geometry.LorentzMetric.mk.sizeOf_spec`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : SizeOf E] (U : Set E)
  (isOpen_U : IsOpen U) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (smooth : ContDiffOn ℝ (↑⊤) g U)
  (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)),
  sizeOf { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz } = 1 + sizeOf isOpen_U
```

#### `SingularityLab.Geometry.LorentzMetric.mk.injEq`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (U : Set E) (isOpen_U : IsOpen U)
  (g : E → E →L[ℝ] E →L[ℝ] ℝ) (smooth : ContDiffOn ℝ (↑⊤) g U)
  (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)) (U_1 : Set E) (isOpen_U_1 : IsOpen U_1)
  (g_1 : E → E →L[ℝ] E →L[ℝ] ℝ) (smooth_1 : ContDiffOn ℝ (↑⊤) g_1 U_1)
  (lorentz_1 : ∀ x ∈ U_1, SingularityLab.Geometry.IsLorentzian (g_1 x)),
  ({ U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz } =
      { U := U_1, isOpen_U := isOpen_U_1, g := g_1, smooth := smooth_1, lorentz := lorentz_1 }) =
    (U = U_1 ∧ g = g_1)
```

#### `SingularityLab.Geometry.rot3L.eq_1`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E],
  SingularityLab.Geometry.rot3L =
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)) ↑↑(ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) ∘SL
      ↑↑(ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ))
```

#### `SingularityLab.Geometry.LorentzMetric.noConfusion`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_2} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {t : SingularityLab.Geometry.LorentzMetric E} →
          {E' : Type u_2} →
            {inst' : NormedAddCommGroup E'} →
              {inst'_1 : NormedSpace ℝ E'} →
                {t' : SingularityLab.Geometry.LorentzMetric E'} →
                  E = E' →
                    inst ≍ inst' →
                      inst_1 ≍ inst'_1 → t ≍ t' → SingularityLab.Geometry.LorentzMetric.noConfusionType P t t'
```

#### `SingularityLab.Geometry.LorentzMetric.recOn`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {motive : SingularityLab.Geometry.LorentzMetric E → Sort u} →
        (t : SingularityLab.Geometry.LorentzMetric E) →
          ((U : Set E) →
              (isOpen_U : IsOpen U) →
                (g : E → E →L[ℝ] E →L[ℝ] ℝ) →
                  (smooth : ContDiffOn ℝ (↑⊤) g U) →
                    (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)) →
                      motive { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz }) →
            motive t
```

#### `SingularityLab.Geometry.rot3L`

def；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.Γ.eq_1`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x : E),
  M.Γ x =
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E) (M.g x).inverse ∘SL SingularityLab.Geometry.koszulL (fderiv ℝ M.g x)
```

#### `SingularityLab.Geometry.fderiv_apply₂`

theorem；模块 `SingularityLab.Geometry.LeviCivita`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F : Type u_2} {G : Type u_3} {H : Type u_4}
  [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [inst_4 : NormedAddCommGroup G] [inst_5 : NormedSpace ℝ G]
  [inst_6 : NormedAddCommGroup H] [inst_7 : NormedSpace ℝ H] {c : E → F →L[ℝ] G →L[ℝ] H} {x : E},
  DifferentiableAt ℝ c x → ∀ (u : F) (v : G) (z : E), (fderiv ℝ (fun y => ((c y) u) v) x) z = (((fderiv ℝ c x) z) u) v
```

#### `SingularityLab.Geometry.minSmoothness_two_le_top`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  minSmoothness ℝ 2 ≤ ↑⊤
```

#### `SingularityLab.Geometry.LorentzMetric.nabla.eq_1`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (X Z : E → E) (x : E),
  M.nabla X Z x = (fderiv ℝ Z x) (X x) + ((M.Γ x) (X x)) (Z x)
```

#### `SingularityLab.Geometry.LorentzMetric.compat_deriv`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    ∀ (e a b c : E),
      ((((fderiv ℝ (fderiv ℝ M.g) x) e) a) b) c =
        (((fderiv ℝ M.g x) e) (((M.Γ x) a) b)) c + ((M.g x) ((((fderiv ℝ M.Γ x) e) a) b)) c +
          ((((fderiv ℝ M.g x) e) b) (((M.Γ x) a) c) + ((M.g x) b) ((((fderiv ℝ M.Γ x) e) a) c))
```

#### `SingularityLab.Geometry.LorentzMetric.nabla`

def；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (E → E) → (E → E) → E → E
```

#### `SingularityLab.Geometry.LorentzMetric.riem_self`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (u w : E), M.riem x u u w = 0
```

#### `SingularityLab.Geometry.LorentzMetric.bianchi`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (u v w : E), M.riem x u v w + M.riem x v w u + M.riem x w u v = 0
```

#### `SingularityLab.Geometry.LorentzMetric.Rm_antisymm₁₂`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (u v w z : E), M.Rm x u v w z = -M.Rm x v u w z
```

#### `SingularityLab.Geometry.LorentzMetric.Rm_bianchi`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (u v w z : E), M.Rm x u v w z + M.Rm x v w u z + M.Rm x w u v z = 0
```

#### `SingularityLab.Geometry.LorentzMetric.Rm_antisymm₃₄`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ∀ (u v w z : E), M.Rm x u v w z = -M.Rm x u v z w
```

#### `SingularityLab.Geometry.LorentzMetric.Rm_pair`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ∀ (u v w z : E), M.Rm x u v w z = M.Rm x w z u v
```

#### `SingularityLab.Geometry.LorentzMetric.riem_eq_nabla`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} {X Y Z : E → E},
  x ∈ M.U →
    DifferentiableAt ℝ X x →
      DifferentiableAt ℝ Y x →
        ContDiffAt ℝ 2 Z x →
          M.nabla X (M.nabla Y Z) x - M.nabla Y (M.nabla X Z) x - M.nabla (VectorField.lieBracket ℝ X Y) Z x =
            M.riem x (X x) (Y x) (Z x)
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_nabla`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} {Y Z : E → E},
  x ∈ M.U →
    DifferentiableAt ℝ Y x →
      DifferentiableAt ℝ Z x →
        DifferentiableAt ℝ (fderiv ℝ Z) x →
          ∀ (a : E),
            (fderiv ℝ (M.nabla Y Z) x) a =
              ((fderiv ℝ (fderiv ℝ Z) x) a) (Y x) + (fderiv ℝ Z x) ((fderiv ℝ Y x) a) +
                    (((fderiv ℝ M.Γ x) a) (Y x)) (Z x) +
                  ((M.Γ x) ((fderiv ℝ Y x) a)) (Z x) +
                ((M.Γ x) (Y x)) ((fderiv ℝ Z x) a)
```

#### `SingularityLab.Geometry.LorentzMetric.riem`

def；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E → E
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp`

def；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E →ₗ[ℝ] E
```

#### `SingularityLab.Geometry.LorentzMetric.g_riem_antisymm`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (u v w z : E), ((M.g x) (M.riem x u v w)) z + ((M.g x) w) (M.riem x u v z) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.Rm.eq_1`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x u v w z : E), M.Rm x u v w z = ((M.g x) (M.riem x u v w)) z
```

#### `SingularityLab.Geometry.LorentzMetric.riem.eq_1`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x u v w : E),
  M.riem x u v w =
    (((fderiv ℝ M.Γ x) u) v) w - (((fderiv ℝ M.Γ x) v) u) w + ((M.Γ x) u) (((M.Γ x) v) w) - ((M.Γ x) v) (((M.Γ x) u) w)
```

#### `SingularityLab.Geometry.LorentzMetric.Rm`

def；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E → E → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.DΓ_symm`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U → ∀ (z u v : E), (((fderiv ℝ M.Γ x) z) u) v = (((fderiv ℝ M.Γ x) z) v) u
```

#### `SingularityLab.Geometry.LorentzMetric.ricci`

def；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → ℝ
```

#### `SingularityLab.Geometry.hasDerivAt_line`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F : Type u_2}
  [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] {f : E → F} {x : E},
  DifferentiableAt ℝ f x → ∀ (e : E), HasDerivAt (fun s => f (x + s • e)) ((fderiv ℝ f x) e) 0
```

#### `SingularityLab.Geometry.LorentzMetric.riemOp_apply`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (v w u : E), (M.riemOp x v w) u = M.riem x u v w
```

#### `SingularityLab.Geometry.LorentzMetric.riem_antisymm`

theorem；模块 `SingularityLab.Geometry.Curvature`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E} (u v w : E), M.riem x u v w = -M.riem x v u w
```

#### `SingularityLab.Geometry.LorentzMetric.covD.eq_1`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (γ V : ℝ → E) (t : ℝ),
  M.covD γ V t = deriv V t + ((M.Γ (γ t)) (deriv γ t)) (V t)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.nonempty`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}, M.IsGeodesic γ I → I.Nonempty
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffAt_geodesicField`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {q : E × E}, q.1 ∈ M.U → ContDiffAt ℝ 1 M.geodesicField q
```

#### `SingularityLab.Geometry.LorentzMetric.covD`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → (ℝ → E) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.mk`

other；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  IsOpen I →
    IsPreconnected I →
      I.Nonempty →
        (∀ t ∈ I, γ t ∈ M.U) →
          (∀ t ∈ I, HasDerivAt γ (deriv γ t) t) →
            (∀ t ∈ I, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) → M.IsGeodesic γ I
```

#### `SingularityLab.Geometry.LorentzMetric.geodesicField`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → E × E → E × E
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.casesOn`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {γ : ℝ → E} →
          {I : Set ℝ} →
            {motive : M.IsGeodesic γ I → Sort u} →
              (t : M.IsGeodesic γ I) →
                ((isOpen : IsOpen I) →
                    (isPreconnected : IsPreconnected I) →
                      (nonempty : I.Nonempty) →
                        (mem_U : ∀ t ∈ I, γ t ∈ M.U) →
                          (hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t) →
                            (hasDerivAt_deriv :
                                ∀ t ∈ I, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                              motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.isOpen`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}, M.IsGeodesic γ I → IsOpen I
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt_prod`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ {t : ℝ}, t ∈ I → HasDerivAt (fun s => (γ s, deriv γ s)) (M.geodesicField (γ t, deriv γ t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.hasDerivAt_g_along`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ V W : ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    DifferentiableAt ℝ γ t →
      DifferentiableAt ℝ V t →
        DifferentiableAt ℝ W t →
          HasDerivAt (fun s => ((M.g (γ s)) (V s)) (W s))
            (((M.g (γ t)) (M.covD γ V t)) (W t) + ((M.g (γ t)) (V t)) (M.covD γ W t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.covD_velocity`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ {t : ℝ}, t ∈ I → M.covD γ (deriv γ) t = 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.g_velocity_const`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {s t : ℝ}, s ∈ I → t ∈ I → ((M.g (γ s)) (deriv γ s)) (deriv γ s) = ((M.g (γ t)) (deriv γ t)) (deriv γ t)
```

#### `SingularityLab.Geometry.LorentzMetric.IsMaximalGeodesic`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.eventuallyEq`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ},
  M.IsGeodesic γ₁ I₁ →
    M.IsGeodesic γ₂ I₂ →
      ∀ {t₀ : ℝ},
        t₀ ∈ I₁ →
          t₀ ∈ I₂ →
            (γ₁ t₀, deriv γ₁ t₀) = (γ₂ t₀, deriv γ₂ t₀) →
              (fun s => (γ₁ s, deriv γ₁ s)) =ᶠ[nhds t₀] fun s => (γ₂ s, deriv γ₂ s)
```

#### `SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic.match_1_2`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} (Good : (ℝ → E) × Set ℝ → Prop) (J : Set ℝ) (motive : J ∈ {J | ∃ γ', Good (γ', J)} → Prop)
  (x : J ∈ {J | ∃ γ', Good (γ', J)}), (∀ (γ' : ℝ → E) (hg : Good (γ', J)), motive ⋯) → motive x
```

#### `SingularityLab.Geometry.LorentzMetric.exists_parallel`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {c d t₀ : ℝ},
      c ∈ I →
        d ∈ I →
          t₀ ∈ Set.Icc c d →
            ∀ (v : E), ∃ V, V t₀ = v ∧ ∀ t ∈ Set.Icc c d, HasDerivAt V (-((M.Γ (γ t)) (deriv γ t)) (V t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.recOn`

def；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {γ : ℝ → E} →
          {I : Set ℝ} →
            {motive : M.IsGeodesic γ I → Sort u} →
              (t : M.IsGeodesic γ I) →
                ((isOpen : IsOpen I) →
                    (isPreconnected : IsPreconnected I) →
                      (nonempty : I.Nonempty) →
                        (mem_U : ∀ t ∈ I, γ t ∈ M.U) →
                          (hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t) →
                            (hasDerivAt_deriv :
                                ∀ t ∈ I, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                              motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt_deriv`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ t ∈ I, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t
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

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.rec`

other；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {γ : ℝ → E} →
          {I : Set ℝ} →
            {motive : M.IsGeodesic γ I → Sort u} →
              ((isOpen : IsOpen I) →
                  (isPreconnected : IsPreconnected I) →
                    (nonempty : I.Nonempty) →
                      (mem_U : ∀ t ∈ I, γ t ∈ M.U) →
                        (hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t) →
                          (hasDerivAt_deriv :
                              ∀ t ∈ I, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                            motive ⋯) →
                (t : M.IsGeodesic γ I) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.deriv_ne_zero`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ {t₀ t : ℝ}, t₀ ∈ I → t ∈ I → deriv γ t₀ ≠ 0 → deriv γ t ≠ 0
```

#### `SingularityLab.Geometry.LorentzMetric.exists_geodesic`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E},
  x₀ ∈ M.U → ∀ (v₀ : E) (t₀ : ℝ), ∃ ε > 0, ∃ γ, γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧ M.IsGeodesic γ (Set.Ioo (t₀ - ε) (t₀ + ε))
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic`

other；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → Set ℝ → Prop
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

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.isPreconnected`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}, M.IsGeodesic γ I → IsPreconnected I
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ t ∈ I, HasDerivAt γ (deriv γ t) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.mem_U`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}, M.IsGeodesic γ I → ∀ t ∈ I, γ t ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.covD_eq_zero_of_parallel`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ V : ℝ → E} {t : ℝ},
  HasDerivAt V (-((M.Γ (γ t)) (deriv γ t)) (V t)) t → M.covD γ V t = 0
```

#### `SingularityLab.Geometry.LorentzMetric.g_const_of_covD_zero`

theorem；模块 `SingularityLab.Geometry.Curve`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ V W : ℝ → E} {I : Set ℝ},
  IsOpen I →
    IsPreconnected I →
      (∀ t ∈ I, γ t ∈ M.U) →
        (∀ t ∈ I, DifferentiableAt ℝ γ t) →
          (∀ t ∈ I, DifferentiableAt ℝ V t) →
            (∀ t ∈ I, DifferentiableAt ℝ W t) →
              (∀ t ∈ I, M.covD γ V t = 0) →
                (∀ t ∈ I, M.covD γ W t = 0) →
                  ∀ {s t : ℝ}, s ∈ I → t ∈ I → ((M.g (γ s)) (V s)) (W s) = ((M.g (γ t)) (V t)) (W t)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.casesOn`

def；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsGeodesicVariation F O → Sort u} →
              (t : M.IsGeodesicVariation F O) →
                ((isOpen : IsOpen O) →
                    (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) →
                      (mem_U : ∀ q ∈ O, F q ∈ M.U) →
                        (geodesic :
                            ∀ q ∈ O,
                              HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
                                (-((M.Γ (F q)) (deriv (fun τ' => F (q.1, τ')) q.2)) (deriv (fun τ' => F (q.1, τ')) q.2))
                                q.2) →
                          motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.isOpen`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)}, M.IsGeodesicVariation F O → IsOpen O
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.deriv_snd`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → deriv (fun τ => F (s, τ)) t = (fderiv ℝ F (s, t)) (0, 1)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.isJacobiField`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    M.IsJacobiField (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0) {t | (0, t) ∈ O}
```

#### `SingularityLab.Geometry.LorentzMetric.riemL`

def；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → E →L[ℝ] E
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.covD_variation_symm`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    ∀ {t : ℝ},
      (0, t) ∈ O →
        M.covD (fun τ => F (0, τ)) (fun τ => deriv (fun σ => F (σ, τ)) 0) t =
          M.covD (fun σ => F (σ, t)) (fun σ => deriv (fun τ => F (σ, τ)) t) 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.differentiableAt_fderiv2`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.geodesic`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    ∀ q ∈ O,
      HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
        (-((M.Γ (F q)) (deriv (fun τ' => F (q.1, τ')) q.2)) (deriv (fun τ' => F (q.1, τ')) q.2)) q.2
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.eventually_mem_fst`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → ∀ᶠ (σ : ℝ) in nhds s, (σ, t) ∈ O
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.mk`

other；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  IsOpen O →
    (∀ q ∈ O, ContDiffAt ℝ 3 F q) →
      (∀ q ∈ O, F q ∈ M.U) →
        (∀ q ∈ O,
            HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
              (-((M.Γ (F q)) (deriv (fun τ' => F (q.1, τ')) q.2)) (deriv (fun τ' => F (q.1, τ')) q.2)) q.2) →
          M.IsGeodesicVariation F O
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.mem_U`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ q ∈ O, F q ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.riemL_apply`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x v w u : E), (M.riemL x v w) u = M.riem x u v w
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.contDiffAt`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ q ∈ O, ContDiffAt ℝ 3 F q
```

#### `SingularityLab.Geometry.LorentzMetric.continuousAt_fderiv_Γ`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ContinuousAt (fderiv ℝ M.Γ) x
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.geodesic_fderiv`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    ∀ {s t : ℝ},
      (s, t) ∈ O →
        ((fderiv ℝ (fderiv ℝ F) (s, t)) (0, 1)) (0, 1) =
          -((M.Γ (F (s, t))) ((fderiv ℝ F (s, t)) (0, 1))) ((fderiv ℝ F (s, t)) (0, 1))
```

#### `SingularityLab.Geometry.LorentzMetric.continuousAt_riem_along`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x u v w : ℝ → E} {t : ℝ},
  x t ∈ M.U →
    ContinuousAt x t →
      ContinuousAt u t → ContinuousAt v t → ContinuousAt w t → ContinuousAt (fun s => M.riem (x s) (u s) (v s) (w s)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.deriv_fst`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → deriv (fun σ => F (σ, t)) s = (fderiv ℝ F (s, t)) (1, 0)
```

#### `SingularityLab.Geometry.LorentzMetric.exists_jacobi`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {c d t₀ : ℝ},
      c ∈ I →
        d ∈ I → t₀ ∈ Set.Icc c d → ∀ (j p : E), ∃ J, J t₀ = j ∧ M.covD γ J t₀ = p ∧ M.IsJacobiField γ J (Set.Icc c d)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.differentiableAt_fderiv`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ (fderiv ℝ F) q
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.eventually_mem_snd`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → ∀ᶠ (τ : ℝ) in nhds t, (s, τ) ∈ O
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.recOn`

def；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsGeodesicVariation F O → Sort u} →
              (t : M.IsGeodesicVariation F O) →
                ((isOpen : IsOpen O) →
                    (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) →
                      (mem_U : ∀ q ∈ O, F q ∈ M.U) →
                        (geodesic :
                            ∀ q ∈ O,
                              HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
                                (-((M.Γ (F q)) (deriv (fun τ' => F (q.1, τ')) q.2)) (deriv (fun τ' => F (q.1, τ')) q.2))
                                q.2) →
                          motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.differentiableAt`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ F q
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.jacobi`

theorem；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    ∀ {t : ℝ},
      (0, t) ∈ O →
        DifferentiableAt ℝ (fun τ => deriv (fun σ => F (σ, τ)) 0) t ∧
          DifferentiableAt ℝ (M.covD (fun τ => F (0, τ)) fun τ => deriv (fun σ => F (σ, τ)) 0) t ∧
            M.covD (fun τ => F (0, τ)) (M.covD (fun τ => F (0, τ)) fun τ => deriv (fun σ => F (σ, τ)) 0) t +
                M.riem (F (0, t)) (deriv (fun σ => F (σ, t)) 0) (deriv (fun τ => F (0, τ)) t)
                  (deriv (fun τ => F (0, τ)) t) =
              0
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation.rec`

other；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsGeodesicVariation F O → Sort u} →
              ((isOpen : IsOpen O) →
                  (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) →
                    (mem_U : ∀ q ∈ O, F q ∈ M.U) →
                      (geodesic :
                          ∀ q ∈ O,
                            HasDerivAt (fun τ => deriv (fun τ' => F (q.1, τ')) τ)
                              (-((M.Γ (F q)) (deriv (fun τ' => F (q.1, τ')) q.2)) (deriv (fun τ' => F (q.1, τ')) q.2))
                              q.2) →
                        motive ⋯) →
                (t : M.IsGeodesicVariation F O) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField`

def；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation`

other；模块 `SingularityLab.Geometry.Jacobi`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ × ℝ → E) → Set (ℝ × ℝ) → Prop
```

#### `SingularityLab.MatrixODE.HasMDerivAt.det`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.inv`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    (A t).det ≠ 0 → SingularityLab.MatrixODE.HasMDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.mul`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [DecidableEq n] {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    SingularityLab.MatrixODE.HasMDerivAt B B' t →
      SingularityLab.MatrixODE.HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.hasDerivAt_prod_perm`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    ∀ (σ : Equiv.Perm n),
      HasDerivAt (fun s => ∏ i, A s (σ i) i) (∑ i, (∏ j ∈ Finset.univ.erase i, A t (σ j) j) * A' (σ i) i) t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.updateRow_const`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [inst : DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    ∀ (j : n) (c : n → ℝ), SingularityLab.MatrixODE.HasMDerivAt (fun s => (A s).updateRow j c) (A'.updateRow j 0) t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.unique`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ} {X : Matrix n n ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → SingularityLab.MatrixODE.HasMDerivAt A X t → A' = X
```

#### `SingularityLab.MatrixODE.HasMDerivAt.sub`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    SingularityLab.MatrixODE.HasMDerivAt B B' t → SingularityLab.MatrixODE.HasMDerivAt (fun s => A s - B s) (A' - B') t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.continuousAt`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → ∀ (i j : n), ContinuousAt (fun s => A s i j) t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.const`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] (C : Matrix n n ℝ) (t : ℝ),
  SingularityLab.MatrixODE.HasMDerivAt (fun x => C) 0 t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.add`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    SingularityLab.MatrixODE.HasMDerivAt B B' t → SingularityLab.MatrixODE.HasMDerivAt (fun s => A s + B s) (A' + B') t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.neg`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → SingularityLab.MatrixODE.HasMDerivAt (fun s => -A s) (-A') t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.transpose`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    SingularityLab.MatrixODE.HasMDerivAt (fun s => (A s).transpose) A'.transpose t
```

#### `SingularityLab.MatrixODE.HasMDerivAt.congr_of_eventuallyEq`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [Fintype n] [DecidableEq n] {A B : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → B =ᶠ[nhds t] A → SingularityLab.MatrixODE.HasMDerivAt B A' t
```

#### `SingularityLab.MatrixODE.HasMDerivAt`

def；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {n : Type u_1} → (ℝ → Matrix n n ℝ) → Matrix n n ℝ → ℝ → Prop
```

#### `SingularityLab.MatrixODE.HasMDerivAt.det_updateCol_eq`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [inst_1 : DecidableEq n] (M : Matrix n n ℝ) (i : n) (c : n → ℝ),
  (M.updateCol i c).det = ∑ σ, ↑↑(Equiv.Perm.sign σ) * (c (σ i) * ∏ j ∈ Finset.univ.erase i, M (σ j) j)
```

#### `SingularityLab.MatrixODE.HasMDerivAt.trace`

theorem；模块 `SingularityLab.MatrixODE.Calculus`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : Type u_1} [inst : Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → HasDerivAt (fun s => (A s).trace) A'.trace t
```

#### `SingularityLab.MatrixODE.theta`

def；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ
```

#### `SingularityLab.MatrixODE.HasMDerivAt.congr_deriv`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ} {n : Type u_1} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ} {X Y : Matrix n n ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A X t → X = Y → SingularityLab.MatrixODE.HasMDerivAt A Y t
```

#### `SingularityLab.MatrixODE.trace_sq_eq`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ},
  ↑d ≠ 0 →
    ∀ {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
      (SingularityLab.MatrixODE.expTensor A₀ P₀).transpose = SingularityLab.MatrixODE.expTensor A₀ P₀ →
        (SingularityLab.MatrixODE.expTensor A₀ P₀ * SingularityLab.MatrixODE.expTensor A₀ P₀).trace =
          SingularityLab.MatrixODE.theta A₀ P₀ ^ 2 / ↑d +
            SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear A₀ P₀)
```

#### `SingularityLab.MatrixODE.trace_shear`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ}, ↑d ≠ 0 → ∀ (A₀ P₀ : Matrix (Fin d) (Fin d) ℝ), (SingularityLab.MatrixODE.shear A₀ P₀).trace = 0
```

#### `SingularityLab.MatrixODE.theta.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ),
  SingularityLab.MatrixODE.theta A P = (SingularityLab.MatrixODE.expTensor A P).trace
```

#### `SingularityLab.MatrixODE.raychaudhuri`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ},
  ↑d ≠ 0 →
    SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
      SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
        (A t).det ≠ 0 →
          (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose = SingularityLab.MatrixODE.expTensor (A t) (P t) →
            HasDerivAt (fun s => SingularityLab.MatrixODE.theta (A s) (P s))
              (-(SingularityLab.MatrixODE.theta (A t) (P t) ^ 2 / ↑d) -
                  SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (A t) (P t)) -
                (K t).trace)
              t
```

#### `SingularityLab.MatrixODE.expTensor_frame_change`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
  O.transpose * O = 1 →
    A₀.det ≠ 0 →
      SingularityLab.MatrixODE.expTensor (O * A₀) (O * P₀) = O * SingularityLab.MatrixODE.expTensor A₀ P₀ * O.transpose
```

#### `SingularityLab.MatrixODE.frobSq_nonneg`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ), 0 ≤ SingularityLab.MatrixODE.frobSq S
```

#### `SingularityLab.MatrixODE.wronskian_hasMDerivAt`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
    SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
      (K t).transpose = K t →
        SingularityLab.MatrixODE.HasMDerivAt (fun s => SingularityLab.MatrixODE.wronskian (A s) (P s)) 0 t
```

#### `SingularityLab.MatrixODE.expTensor`

def；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.MatrixODE.riccati`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
    SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
      (A t).det ≠ 0 →
        SingularityLab.MatrixODE.HasMDerivAt (fun s => SingularityLab.MatrixODE.expTensor (A s) (P s))
          (-K t - SingularityLab.MatrixODE.expTensor (A t) (P t) * SingularityLab.MatrixODE.expTensor (A t) (P t)) t
```

#### `SingularityLab.MatrixODE.frobSq`

def；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → ℝ
```

#### `SingularityLab.MatrixODE.orth_comm`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}, O.transpose * O = 1 → O * O.transpose = 1
```

#### `SingularityLab.MatrixODE.frobSq_eq_trace`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.frobSq S = (S * S.transpose).trace
```

#### `SingularityLab.MatrixODE.shear_frame_change`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
  O.transpose * O = 1 →
    A₀.det ≠ 0 →
      SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (O * A₀) (O * P₀)) =
        SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear A₀ P₀)
```

#### `SingularityLab.MatrixODE.wronskian_const`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
        (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
          (∀ t ∈ S, (K t).transpose = K t) →
            ∀ {s u : ℝ},
              s ∈ S →
                u ∈ S → SingularityLab.MatrixODE.wronskian (A s) (P s) = SingularityLab.MatrixODE.wronskian (A u) (P u)
```

#### `SingularityLab.MatrixODE.shear`

def；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.MatrixODE.theta_frame_change`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
  O.transpose * O = 1 →
    A₀.det ≠ 0 → SingularityLab.MatrixODE.theta (O * A₀) (O * P₀) = SingularityLab.MatrixODE.theta A₀ P₀
```

#### `SingularityLab.MatrixODE.wronskian`

def；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.MatrixODE.shear.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ),
  SingularityLab.MatrixODE.shear A P =
    SingularityLab.MatrixODE.expTensor A P - (SingularityLab.MatrixODE.theta A P / ↑d) • 1
```

#### `SingularityLab.MatrixODE.frobSq.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.frobSq S = ∑ i, ∑ j, S i j ^ 2
```

#### `SingularityLab.MatrixODE.expTensor.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.expTensor A P = P * A⁻¹
```

#### `SingularityLab.MatrixODE.B_symm`

theorem；模块 `SingularityLab.MatrixODE.Riccati`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ},
  SingularityLab.MatrixODE.wronskian A₀ P₀ = 0 →
    A₀.det ≠ 0 → (SingularityLab.MatrixODE.expTensor A₀ P₀).transpose = SingularityLab.MatrixODE.expTensor A₀ P₀
```

#### `SingularityLab.Geometry.LorentzMetric.null_dual`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x k l : E} {e : Fin d → E},
  x ∈ M.U →
    ((M.g x) k) k = 0 →
      ((M.g x) l) l = 0 →
        ((M.g x) k) l = -1 →
          (∀ (i : Fin d), ((M.g x) k) (e i) = 0) →
            (∀ (i : Fin d), ((M.g x) l) (e i) = 0) →
              (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
                ∀ (a c : Fin (d + 1 + 1)),
                  ((M.g x) (Fin.cons (-l) (Fin.cons (-k) e) a)) (Fin.cons k (Fin.cons l e) c) = if a = c then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E → {d : ℕ} → (ℝ → E) → (ℝ → E) → (Fin d → ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.recOn`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ l : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsNullFrame γ l e S → Sort u} →
                  (t : M.IsNullFrame γ l e S) →
                    ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                        (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                          (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                            (parallel_l : ∀ t ∈ S, HasDerivAt l (-((M.Γ (γ t)) (deriv γ t)) (l t)) t) →
                              (parallel :
                                  ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                                (null : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = 0) →
                                  (null_l : ∀ t ∈ S, ((M.g (γ t)) (l t)) (l t) = 0) →
                                    (cross : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (l t) = -1) →
                                      (perp_k : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                        (perp_l : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (l t)) (e i t) = 0) →
                                          (orthonormal :
                                              ∀ t ∈ S,
                                                ∀ (i j : Fin d),
                                                  ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                            motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.dual_trace`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E},
  (∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) →
    Module.finrank ℝ E = m + 1 → ∀ (f : E →ₗ[ℝ] E), (LinearMap.trace ℝ E) f = ∑ a, (B (b' a)) (f (b a))
```

#### `SingularityLab.Geometry.dualBasis`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {B : E →L[ℝ] E →L[ℝ] ℝ} →
          {m : ℕ} →
            {b b' : Fin (m + 1) → E} →
              (∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) →
                Module.finrank ℝ E = m + 1 → Module.Basis (Fin (m + 1)) ℝ E
```

#### `SingularityLab.Geometry.LorentzMetric.jacobi_matrix_null`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    Module.finrank ℝ E = d + 1 + 1 →
      (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
        (∀ (j : Fin d), ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
          ∀ {t : ℝ},
            t ∈ S →
              SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
                SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t
```

#### `SingularityLab.Geometry.dual_repr`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}
  (hdual : ∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) (hdim : Module.finrank ℝ E = m + 1) (v : E)
  (a : Fin (m + 1)), ((SingularityLab.Geometry.dualBasis hdual hdim).repr v) a = (B (b' a)) v
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiMat.eq_1`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e J : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  M.jacobiMat γ e J t i j = ((M.g (γ t)) (e i t)) (J j t)
```

#### `SingularityLab.Geometry.LorentzMetric.timelike_expand`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x T : E} {e : Fin d → E},
  x ∈ M.U →
    ((M.g x) T) T = -1 →
      (∀ (i : Fin d), ((M.g x) T) (e i) = 0) →
        (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
          Module.finrank ℝ E = d + 1 → ∀ {v : E}, ((M.g x) T) v = 0 → v = ∑ i, ((M.g x) (e i)) v • e i
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiMat`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E →
        {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.riem_sum`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x T : E) {ι : Type u_2} (s : Finset ι) (c : ι → ℝ) (v : ι → E),
  M.riem x (∑ j ∈ s, c j • v j) T T = ∑ j ∈ s, c j • M.riem x (v j) T T
```

#### `SingularityLab.Geometry.dualBasis_apply`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}
  (hdual : ∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) (hdim : Module.finrank ℝ E = m + 1)
  (a : Fin (m + 1)), (SingularityLab.Geometry.dualBasis hdual hdim) a = b a
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.mk`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  (∀ t ∈ S, γ t ∈ M.U) →
    (∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
      (∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
        (∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
          (∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = -1) →
            (∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
              (∀ t ∈ S, ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                M.IsTimelikeFrame γ e S
```

#### `SingularityLab.Geometry.dualBasis.congr_simp`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {B B_1 : E →L[ℝ] E →L[ℝ] ℝ} (e_B : B = B_1) {m : ℕ} {b b_1 : Fin (m + 1) → E} (e_b : b = b_1)
  {b' b'_1 : Fin (m + 1) → E} (e_b' : b' = b'_1)
  (hdual : ∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) (hdim : Module.finrank ℝ E = m + 1),
  SingularityLab.Geometry.dualBasis hdual hdim = SingularityLab.Geometry.dualBasis ⋯ hdim
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.casesOn`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsTimelikeFrame γ e S → Sort u} →
                  (t : M.IsTimelikeFrame γ e S) →
                    ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                        (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                          (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                            (parallel :
                                ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                              (unit : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = -1) →
                                (perp : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                  (orthonormal :
                                      ∀ t ∈ S,
                                        ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                    motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.unit`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = -1
```

#### `SingularityLab.Geometry.dual_expand`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E},
  (∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) →
    Module.finrank ℝ E = m + 1 → ∀ (v : E), v = ∑ a, (B (b' a)) v • b a
```

#### `SingularityLab.Geometry.LorentzMetric.null_expand`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x k l : E} {e : Fin d → E},
  x ∈ M.U →
    ((M.g x) k) k = 0 →
      ((M.g x) l) l = 0 →
        ((M.g x) k) l = -1 →
          (∀ (i : Fin d), ((M.g x) k) (e i) = 0) →
            (∀ (i : Fin d), ((M.g x) l) (e i) = 0) →
              (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
                Module.finrank ℝ E = d + 1 + 1 →
                  ∀ {v : E}, ((M.g x) k) v = 0 → v = -((M.g x) l) v • k + ∑ i, ((M.g x) (e i)) v • e i
```

#### `SingularityLab.Geometry.LorentzMetric.riem_null_well_defined`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x k : E},
  x ∈ M.U → ∀ (v w : E) (c c' : ℝ), ((M.g x) (w + c' • k)) (M.riem x (v + c • k) k k) = ((M.g x) w) (M.riem x v k k)
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_timelike`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x T : E} {e : Fin d → E},
  x ∈ M.U →
    ((M.g x) T) T = -1 →
      (∀ (i : Fin d), ((M.g x) T) (e i) = 0) →
        (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
          Module.finrank ℝ E = d + 1 → M.ricci x T T = ∑ i, ((M.g x) (e i)) (M.riem x (e i) T T)
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.geodesic`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.orthonormal`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.null`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.tidal_trace_timelike`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 → ∀ {t : ℝ}, t ∈ S → (M.tidal γ e t).trace = M.ricci (γ t) (deriv γ t) (deriv γ t)
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.casesOn`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ l : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsNullFrame γ l e S → Sort u} →
                  (t : M.IsNullFrame γ l e S) →
                    ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                        (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                          (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                            (parallel_l : ∀ t ∈ S, HasDerivAt l (-((M.Γ (γ t)) (deriv γ t)) (l t)) t) →
                              (parallel :
                                  ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                                (null : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = 0) →
                                  (null_l : ∀ t ∈ S, ((M.g (γ t)) (l t)) (l t) = 0) →
                                    (cross : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (l t) = -1) →
                                      (perp_k : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                        (perp_l : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (l t)) (e i t) = 0) →
                                          (orthonormal :
                                              ∀ t ∈ S,
                                                ∀ (i j : Fin d),
                                                  ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                            motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.LorentzMetric.jacobi_matrix_core`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    HasDerivAt γ (deriv γ t) t →
      (∀ (i : Fin d), HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
        (∀ (j : Fin d),
            DifferentiableAt ℝ (J j) t ∧
              DifferentiableAt ℝ (M.covD γ (J j)) t ∧
                M.covD γ (M.covD γ (J j)) t + M.riem (γ t) (J j t) (deriv γ t) (deriv γ t) = 0) →
          (∀ (i j : Fin d),
              ((M.g (γ t)) (e i t)) (M.riem (γ t) (J j t) (deriv γ t) (deriv γ t)) =
                ∑ k, M.jacobiMat γ e J t k j * M.tidal γ e t i k) →
            SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
              SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.mk`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  (∀ t ∈ S, γ t ∈ M.U) →
    (∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
      (∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
        (∀ t ∈ S, HasDerivAt l (-((M.Γ (γ t)) (deriv γ t)) (l t)) t) →
          (∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
            (∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = 0) →
              (∀ t ∈ S, ((M.g (γ t)) (l t)) (l t) = 0) →
                (∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (l t) = -1) →
                  (∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                    (∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (l t)) (e i t) = 0) →
                      (∀ t ∈ S, ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                        M.IsNullFrame γ l e S
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.parallel`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.tidal_trace_null`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    Module.finrank ℝ E = d + 1 + 1 → ∀ {t : ℝ}, t ∈ S → (M.tidal γ e t).trace = M.ricci (γ t) (deriv γ t) (deriv γ t)
```

#### `SingularityLab.Geometry.LorentzMetric.g_riem_tangent`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E}, x ∈ M.U → ∀ (v T : E), ((M.g x) T) (M.riem x v T T) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.perp`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.rec`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ l : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsNullFrame γ l e S → Sort u} →
                  ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                      (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                        (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                          (parallel_l : ∀ t ∈ S, HasDerivAt l (-((M.Γ (γ t)) (deriv γ t)) (l t)) t) →
                            (parallel :
                                ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                              (null : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = 0) →
                                (null_l : ∀ t ∈ S, ((M.g (γ t)) (l t)) (l t) = 0) →
                                  (cross : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (l t) = -1) →
                                    (perp_k : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                      (perp_l : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (l t)) (e i t) = 0) →
                                        (orthonormal :
                                            ∀ t ∈ S,
                                              ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                          motive ⋯) →
                    (t : M.IsNullFrame γ l e S) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.ricci.eq_1`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x v w : E), M.ricci x v w = (LinearMap.trace ℝ E) (M.riemOp x v w)
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.parallel_l`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, HasDerivAt l (-((M.Γ (γ t)) (deriv γ t)) (l t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.recOn`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsTimelikeFrame γ e S → Sort u} →
                  (t : M.IsTimelikeFrame γ e S) →
                    ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                        (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                          (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                            (parallel :
                                ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                              (unit : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = -1) →
                                (perp : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                  (orthonormal :
                                      ∀ t ∈ S,
                                        ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                    motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.rec`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {d : ℕ} →
          {γ : ℝ → E} →
            {e : Fin d → ℝ → E} →
              {S : Set ℝ} →
                {motive : M.IsTimelikeFrame γ e S → Sort u} →
                  ((mem_U : ∀ t ∈ S, γ t ∈ M.U) →
                      (hasDerivAt_γ : ∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
                        (geodesic : ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
                          (parallel : ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
                            (unit : ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (deriv γ t) = -1) →
                              (perp : ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0) →
                                (orthonormal :
                                    ∀ t ∈ S, ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0) →
                                  motive ⋯) →
                    (t : M.IsTimelikeFrame γ e S) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.tidal.eq_1`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  M.tidal γ e t i j = ((M.g (γ t)) (e i t)) (M.riem (γ t) (e j t) (deriv γ t) (deriv γ t))
```

#### `SingularityLab.Geometry.LorentzMetric.ricci_null`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x k l : E} {e : Fin d → E},
  x ∈ M.U →
    ((M.g x) k) k = 0 →
      ((M.g x) l) l = 0 →
        ((M.g x) k) l = -1 →
          (∀ (i : Fin d), ((M.g x) k) (e i) = 0) →
            (∀ (i : Fin d), ((M.g x) l) (e i) = 0) →
              (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
                Module.finrank ℝ E = d + 1 + 1 → M.ricci x k k = ∑ i, ((M.g x) (e i)) (M.riem x (e i) k k)
```

#### `SingularityLab.Geometry.LorentzMetric.jacobi_perp`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ J : ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      (∀ t ∈ S, γ t ∈ M.U) →
        (∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
          (∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
            M.IsJacobiField γ J S →
              ∀ {t₀ : ℝ},
                t₀ ∈ S →
                  ((M.g (γ t₀)) (deriv γ t₀)) (J t₀) = 0 →
                    ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ J t₀) = 0 →
                      ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (J t) = 0 ∧ ((M.g (γ t)) (deriv γ t)) (M.covD γ J t) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.parallel`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.tidal`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E → {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.cross`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (l t) = -1
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame`

other；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E → {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.mem_U`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, γ t ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.timelike_dual`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x T : E} {e : Fin d → E},
  ((M.g x) T) T = -1 →
    (∀ (i : Fin d), ((M.g x) T) (e i) = 0) →
      (∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0) →
        x ∈ M.U → ∀ (a c : Fin (d + 1)), ((M.g x) (Fin.cons (-T) e a)) (Fin.cons T e c) = if a = c then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.jacobi_matrix_timelike`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 →
      (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
        (∀ (j : Fin d), ∀ t ∈ S, ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
          ∀ {t : ℝ},
            t ∈ S →
              SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t ∧
                SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat' γ e J) (-(M.tidal γ e t * M.jacobiMat γ e J t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.hasDerivAt_γ`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, HasDerivAt γ (deriv γ t) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.orthonormal`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ∀ (i j : Fin d), ((M.g (γ t)) (e i t)) (e j t) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiMat'`

def；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E →
        {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.dualBasis.eq_1`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E}
  (hdual : ∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) (hdim : Module.finrank ℝ E = m + 1),
  SingularityLab.Geometry.dualBasis hdual hdim = basisOfLinearIndependentOfCardEqFinrank ⋯ ⋯
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.geodesic`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t
```

#### `SingularityLab.Geometry.dual_linearIndependent`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {m : ℕ} {b b' : Fin (m + 1) → E},
  (∀ (a c : Fin (m + 1)), (B (b' a)) (b c) = if a = c then 1 else 0) → LinearIndependent ℝ b
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.hasDerivAt_γ`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, HasDerivAt γ (deriv γ t) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.null_l`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ((M.g (γ t)) (l t)) (l t) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.hasDerivAt_g_parallel`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ V W : ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    HasDerivAt γ (deriv γ t) t →
      HasDerivAt V (-((M.Γ (γ t)) (deriv γ t)) (V t)) t →
        DifferentiableAt ℝ W t → HasDerivAt (fun s => ((M.g (γ s)) (V s)) (W s)) (((M.g (γ t)) (V t)) (M.covD γ W t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.perp_k`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (deriv γ t)) (e i t) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.tidal_symm`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {t : ℝ},
  γ t ∈ M.U → (M.tidal γ e t).transpose = M.tidal γ e t
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.mem_U`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → ∀ t ∈ S, γ t ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.perp_l`

theorem；模块 `SingularityLab.Geometry.Frame`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → ∀ t ∈ S, ∀ (i : Fin d), ((M.g (γ t)) (l t)) (e i t) = 0
```

#### `SingularityLab.Geometry.eq_of_hasDerivAt_zero_Icc`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {f : ℝ → ℝ} {c d : ℝ},
  (∀ t ∈ Set.Icc c d, HasDerivAt f 0 t) → ∀ {s t : ℝ}, s ∈ Set.Icc c d → t ∈ Set.Icc c d → f s = f t
```

#### `SingularityLab.Geometry.LorentzMetric.exists_orthonormal_perp_timelike`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x T : E},
  x ∈ M.U →
    ((M.g x) T) T = -1 →
      ∀ {d : ℕ},
        Module.finrank ℝ E = d + 1 →
          ∃ e, (∀ (i : Fin d), ((M.g x) T) (e i) = 0) ∧ ∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.exists_null_frame_at`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x k : E},
  x ∈ M.U →
    ((M.g x) k) k = 0 →
      k ≠ 0 →
        ∀ {d : ℕ},
          Module.finrank ℝ E = d + 1 + 1 →
            ∃ l e,
              ((M.g x) l) l = 0 ∧
                ((M.g x) k) l = -1 ∧
                  (∀ (i : Fin d), ((M.g x) k) (e i) = 0) ∧
                    (∀ (i : Fin d), ((M.g x) l) (e i) = 0) ∧
                      ∀ (i j : Fin d), ((M.g x) (e i)) (e j) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.mono`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S S' : Set ℝ},
  M.IsTimelikeFrame γ e S → S' ⊆ S → M.IsTimelikeFrame γ e S'
```

#### `SingularityLab.Geometry.LorentzMetric.exists_timelike_frame`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {c d t₀ : ℝ},
      c ∈ I →
        d ∈ I →
          t₀ ∈ Set.Icc c d →
            ∀ {n : ℕ} (e₀ : Fin n → E),
              ((M.g (γ t₀)) (deriv γ t₀)) (deriv γ t₀) = -1 →
                (∀ (i : Fin n), ((M.g (γ t₀)) (deriv γ t₀)) (e₀ i) = 0) →
                  (∀ (i j : Fin n), ((M.g (γ t₀)) (e₀ i)) (e₀ j) = if i = j then 1 else 0) →
                    ∃ e, (∀ (i : Fin n), e i t₀ = e₀ i) ∧ M.IsTimelikeFrame γ e (Set.Icc c d)
```

#### `SingularityLab.Geometry.LorentzMetric.exists_orthonormal_of_posDef`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {x : E},
  x ∈ M.U →
    ∀ (W : Submodule ℝ E),
      (∀ w ∈ W, w ≠ 0 → 0 < ((M.g x) w) w) →
        ∀ {n : ℕ},
          Module.finrank ℝ ↥W = n →
            ∃ e, (∀ (i : Fin n), e i ∈ W) ∧ ∀ (i j : Fin n), ((M.g x) (e i)) (e j) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzMetric.g_parallel_const`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ V W : ℝ → E} {c d : ℝ},
  (∀ t ∈ Set.Icc c d, γ t ∈ M.U) →
    (∀ t ∈ Set.Icc c d, HasDerivAt γ (deriv γ t) t) →
      (∀ t ∈ Set.Icc c d, HasDerivAt V (-((M.Γ (γ t)) (deriv γ t)) (V t)) t) →
        (∀ t ∈ Set.Icc c d, HasDerivAt W (-((M.Γ (γ t)) (deriv γ t)) (W t)) t) →
          ∀ {s t : ℝ}, s ∈ Set.Icc c d → t ∈ Set.Icc c d → ((M.g (γ s)) (V s)) (W s) = ((M.g (γ t)) (V t)) (W t)
```

#### `SingularityLab.Geometry.LorentzMetric.exists_null_frame`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {c d t₀ : ℝ},
      c ∈ I →
        d ∈ I →
          t₀ ∈ Set.Icc c d →
            ∀ {n : ℕ} (l₀ : E) (e₀ : Fin n → E),
              ((M.g (γ t₀)) (deriv γ t₀)) (deriv γ t₀) = 0 →
                ((M.g (γ t₀)) l₀) l₀ = 0 →
                  ((M.g (γ t₀)) (deriv γ t₀)) l₀ = -1 →
                    (∀ (i : Fin n), ((M.g (γ t₀)) (deriv γ t₀)) (e₀ i) = 0) →
                      (∀ (i : Fin n), ((M.g (γ t₀)) l₀) (e₀ i) = 0) →
                        (∀ (i j : Fin n), ((M.g (γ t₀)) (e₀ i)) (e₀ j) = if i = j then 1 else 0) →
                          ∃ l e, l t₀ = l₀ ∧ (∀ (i : Fin n), e i t₀ = e₀ i) ∧ M.IsNullFrame γ l e (Set.Icc c d)
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.mono`

theorem；模块 `SingularityLab.Geometry.FrameExist`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S S' : Set ℝ},
  M.IsNullFrame γ l e S → S' ⊆ S → M.IsNullFrame γ l e S'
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

#### `SingularityLab.Scalar.antitoneOn_of_within`

theorem；模块 `SingularityLab.Scalar.LocalBudget`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W W' : ℝ → ℝ} {t₀ t₁ τ : ℝ},
  τ ≤ t₁ →
    (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt W (W' t) (Set.Icc t₀ t₁) t) →
      (∀ t ∈ Set.Ioo t₀ τ, W' t ≤ 0) → AntitoneOn W (Set.Icc t₀ τ)
```

#### `SingularityLab.Scalar.ftc_within`

theorem；模块 `SingularityLab.Scalar.LocalBudget`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t₀ t₁ : ℝ} {f f' : ℝ → ℝ},
  (∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt f (f' t) (Set.Icc t₀ t₁) t) →
    ContinuousOn f' (Set.Icc t₀ t₁) → ∀ {u v : ℝ}, t₀ ≤ u → u ≤ v → v ≤ t₁ → ∫ (s : ℝ) in u..v, f' s = f v - f u
```

#### `SingularityLab.MatrixODE.amplitude.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (d : ℕ) (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ),
  SingularityLab.MatrixODE.amplitude d A t₀ t = Real.exp (Real.log (SingularityLab.MatrixODE.detRatio A t₀ t) / ↑d)
```

#### `SingularityLab.MatrixODE.continuousAt_frobSq_shear`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ} {X : Matrix (Fin d) (Fin d) ℝ},
  SingularityLab.MatrixODE.HasMDerivAt (fun s => SingularityLab.MatrixODE.expTensor (A s) (P s)) X t →
    ContinuousAt (fun s => SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (A s) (P s))) t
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

#### `SingularityLab.MatrixODE.hasDerivAt_det_theta`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
    (A t).det ≠ 0 → HasDerivAt (fun s => (A s).det) ((A t).det * SingularityLab.MatrixODE.theta (A t) (P t)) t
```

#### `SingularityLab.MatrixODE.hasDerivAt_amplitude_deriv`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
  d ≠ 0 →
    SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
      SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
        (A t₀).det ≠ 0 →
          0 < SingularityLab.MatrixODE.detRatio A t₀ t →
            (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose =
                SingularityLab.MatrixODE.expTensor (A t) (P t) →
              HasDerivAt
                (fun s => SingularityLab.MatrixODE.amplitude d A t₀ s * SingularityLab.MatrixODE.theta (A s) (P s) / ↑d)
                (-((K t).trace + SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (A t) (P t))) *
                    SingularityLab.MatrixODE.amplitude d A t₀ t /
                  ↑d)
                t
```

#### `SingularityLab.MatrixODE.amplitude_eq_rpow`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
  0 < SingularityLab.MatrixODE.detRatio A t₀ t →
    SingularityLab.MatrixODE.amplitude d A t₀ t = SingularityLab.MatrixODE.detRatio A t₀ t ^ (1 / ↑d)
```

#### `SingularityLab.MatrixODE.amplitude_pow`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
  d ≠ 0 →
    0 < SingularityLab.MatrixODE.detRatio A t₀ t →
      SingularityLab.MatrixODE.amplitude d A t₀ t ^ d = SingularityLab.MatrixODE.detRatio A t₀ t
```

#### `SingularityLab.MatrixODE.amplitude`

def；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (d : ℕ) → (ℝ → Matrix (Fin d) (Fin d) ℝ) → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.theta_eq_amplitude`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
  d ≠ 0 →
    SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
      (A t₀).det ≠ 0 →
        0 < SingularityLab.MatrixODE.detRatio A t₀ t →
          SingularityLab.MatrixODE.theta (A t) (P t) =
            ↑d * deriv (SingularityLab.MatrixODE.amplitude d A t₀) t / SingularityLab.MatrixODE.amplitude d A t₀ t
```

#### `SingularityLab.MatrixODE.hasDerivAt_amplitude`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
    (A t₀).det ≠ 0 →
      0 < SingularityLab.MatrixODE.detRatio A t₀ t →
        HasDerivAt (SingularityLab.MatrixODE.amplitude d A t₀)
          (SingularityLab.MatrixODE.amplitude d A t₀ t * SingularityLab.MatrixODE.theta (A t) (P t) / ↑d) t
```

#### `SingularityLab.MatrixODE.detRatio.eq_1`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ t : ℝ),
  SingularityLab.MatrixODE.detRatio A t₀ t = (A t).det / (A t₀).det
```

#### `SingularityLab.MatrixODE.amplitude_pos`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ}, 0 < SingularityLab.MatrixODE.amplitude d A t₀ t
```

#### `SingularityLab.MatrixODE.amplitude_self`

theorem；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ},
  (A t₀).det ≠ 0 → SingularityLab.MatrixODE.amplitude d A t₀ t₀ = 1
```

#### `SingularityLab.MatrixODE.detRatio`

def；模块 `SingularityLab.MatrixODE.Amplitude`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → (ℝ → Matrix (Fin d) (Fin d) ℝ) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.degenerate_timelike`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 →
      ∀ {t₀ t : ℝ},
        t ∈ S →
          (M.jacobiMat γ e J t₀).det ≠ 0 →
            (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
              (M.jacobiMat γ e J t).det = 0 → ∃ c, c ≠ 0 ∧ ∑ j, c j • J j t = 0 ∧ ∑ j, c j • J j t₀ ≠ 0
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

#### `SingularityLab.Geometry.LorentzMetric.raychaudhuri_timelike`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          d ≠ 0 →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {t₀ : ℝ},
                t₀ ∈ S →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                    (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                      SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                        ∀ {t : ℝ},
                          t ∈ S →
                            (M.jacobiMat γ e J t).det ≠ 0 →
                              HasDerivAt
                                (fun s => SingularityLab.MatrixODE.theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
                                (-(SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 /
                                        ↑d) -
                                    SingularityLab.MatrixODE.frobSq
                                      (SingularityLab.MatrixODE.shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
                                  M.ricci (γ t) (deriv γ t) (deriv γ t))
                                t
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

#### `SingularityLab.Geometry.LorentzMetric.null_matrix_data`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            ∀ {t₀ : ℝ},
              t₀ ∈ S →
                (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                    (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t) ∧
                      (∀ t ∈ S,
                          SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat' γ e J)
                            (-(M.tidal γ e t * M.jacobiMat γ e J t)) t) ∧
                        ∀ t ∈ S, (M.tidal γ e t).transpose = M.tidal γ e t
```

#### `SingularityLab.Geometry.LorentzMetric.scalar_bridge_timelike`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          d ≠ 0 →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {t₀ : ℝ},
                t₀ ∈ S →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                    (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                      (M.jacobiMat γ e J t₀).det ≠ 0 →
                        SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                          ∀ {t : ℝ},
                            t ∈ S →
                              0 < SingularityLab.MatrixODE.detRatio (M.jacobiMat γ e J) t₀ t →
                                have W := SingularityLab.MatrixODE.amplitude d (M.jacobiMat γ e J) t₀;
                                have W' := fun s =>
                                  W s * SingularityLab.MatrixODE.theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s) /
                                    ↑d;
                                SingularityLab.Scalar.expansion (↑d) W W' t =
                                    SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ∧
                                  deriv (SingularityLab.Scalar.expansion (↑d) W W') t =
                                    -(SingularityLab.Scalar.expansion (↑d) W W' t ^ 2 / ↑d) -
                                        SingularityLab.MatrixODE.frobSq
                                          (SingularityLab.MatrixODE.shear (M.jacobiMat γ e J t)
                                            (M.jacobiMat' γ e J t)) -
                                      M.ricci (γ t) (deriv γ t) (deriv γ t)
```

#### `SingularityLab.Geometry.LorentzMetric.raychaudhuri_timelike_four`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {S : Set ℝ} {e J : Fin 3 → ℝ → E},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = 4 →
          (∀ (j : Fin 3), M.IsJacobiField γ (J j) S) →
            ∀ {t₀ : ℝ},
              t₀ ∈ S →
                (∀ (j : Fin 3), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                  (∀ (j : Fin 3), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                    SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                      ∀ {t : ℝ},
                        t ∈ S →
                          (M.jacobiMat γ e J t).det ≠ 0 →
                            HasDerivAt
                              (fun s => SingularityLab.MatrixODE.theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
                              (-(SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / 3) -
                                  SingularityLab.MatrixODE.frobSq
                                    (SingularityLab.MatrixODE.shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
                                M.ricci (γ t) (deriv γ t) (deriv γ t))
                              t
```

#### `SingularityLab.Geometry.LorentzMetric.raychaudhuri_null_four`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ l : ℝ → E} {S : Set ℝ} {e J : Fin 2 → ℝ → E},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = 4 →
          (∀ (j : Fin 2), M.IsJacobiField γ (J j) S) →
            ∀ {t₀ : ℝ},
              t₀ ∈ S →
                (∀ (j : Fin 2), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                  (∀ (j : Fin 2), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                    SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                      ∀ {t : ℝ},
                        t ∈ S →
                          (M.jacobiMat γ e J t).det ≠ 0 →
                            HasDerivAt
                              (fun s => SingularityLab.MatrixODE.theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
                              (-(SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 / 2) -
                                  SingularityLab.MatrixODE.frobSq
                                    (SingularityLab.MatrixODE.shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
                                M.ricci (γ t) (deriv γ t) (deriv γ t))
                              t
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

#### `SingularityLab.Geometry.LorentzMetric.timelike_matrix_data`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsTimelikeFrame γ e S →
        Module.finrank ℝ E = d + 1 →
          (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
            ∀ {t₀ : ℝ},
              t₀ ∈ S →
                (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                    (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat γ e J) (M.jacobiMat' γ e J t) t) ∧
                      (∀ t ∈ S,
                          SingularityLab.MatrixODE.HasMDerivAt (M.jacobiMat' γ e J)
                            (-(M.tidal γ e t * M.jacobiMat γ e J t)) t) ∧
                        ∀ t ∈ S, (M.tidal γ e t).transpose = M.tidal γ e t
```

#### `SingularityLab.Geometry.LorentzMetric.raychaudhuri_null`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      M.IsNullFrame γ l e S →
        Module.finrank ℝ E = d + 1 + 1 →
          d ≠ 0 →
            (∀ (j : Fin d), M.IsJacobiField γ (J j) S) →
              ∀ {t₀ : ℝ},
                t₀ ∈ S →
                  (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (J j t₀) = 0) →
                    (∀ (j : Fin d), ((M.g (γ t₀)) (deriv γ t₀)) (M.covD γ (J j) t₀) = 0) →
                      SingularityLab.MatrixODE.wronskian (M.jacobiMat γ e J t₀) (M.jacobiMat' γ e J t₀) = 0 →
                        ∀ {t : ℝ},
                          t ∈ S →
                            (M.jacobiMat γ e J t).det ≠ 0 →
                              HasDerivAt
                                (fun s => SingularityLab.MatrixODE.theta (M.jacobiMat γ e J s) (M.jacobiMat' γ e J s))
                                (-(SingularityLab.MatrixODE.theta (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t) ^ 2 /
                                        ↑d) -
                                    SingularityLab.MatrixODE.frobSq
                                      (SingularityLab.MatrixODE.shear (M.jacobiMat γ e J t) (M.jacobiMat' γ e J t)) -
                                  M.ricci (γ t) (deriv γ t) (deriv γ t))
                                t
```

#### `SingularityLab.Geometry.LorentzMetric.continuousAt_tidal`

theorem；模块 `SingularityLab.Geometry.Raychaudhuri`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    HasDerivAt γ (deriv γ t) t →
      ContinuousAt (deriv γ) t →
        (∀ (i : Fin d), ContinuousAt (e i) t) → ∀ (i j : Fin d), ContinuousAt (fun s => M.tidal γ e s i j) t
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

#### `SingularityLab.Geometry.LorentzMetric.covD_sum`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {ι : Type u_2} (s : Finset ι) (c : ι → ℝ) (J : ι → ℝ → E)
  {t : ℝ},
  (∀ j ∈ s, DifferentiableAt ℝ (J j) t) → M.covD γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • M.covD γ (J j) t
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiMat'.eq_1`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e J : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  M.jacobiMat' γ e J t i j = ((M.g (γ t)) (e i t)) (M.covD γ (J j) t)
```

#### `SingularityLab.Geometry.LorentzMetric.IsNullFrame.isGeodesic`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S → IsOpen S → IsPreconnected S → S.Nonempty → M.IsGeodesic γ S
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.sum`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {S : Set ℝ},
  IsOpen S →
    ∀ {ι : Type u_2} (s : Finset ι) (c : ι → ℝ) {J : ι → ℝ → E},
      (∀ j ∈ s, M.IsJacobiField γ (J j) S) → M.IsJacobiField γ (fun τ => ∑ j ∈ s, c j • J j τ) S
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

#### `SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame.isGeodesic`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S → IsOpen S → IsPreconnected S → S.Nonempty → M.IsGeodesic γ S
```

#### `SingularityLab.Geometry.LorentzMetric.IsConjugate`

def；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → Set ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.MatrixODE.wronskian.eq_1`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.wronskian A P = A.transpose * P - P.transpose * A
```

#### `SingularityLab.Geometry.LorentzMetric.point_source_matrices`

theorem；模块 `SingularityLab.Geometry.Conjugate`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    ∀ {a : ℝ},
      a ∈ S →
        (∀ (j : Fin d), J j a = 0) →
          (∀ (j : Fin d), M.covD γ (J j) a = e j a) → M.jacobiMat γ e J a = 0 ∧ M.jacobiMat' γ e J a = 1
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.codim_one`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), Module.finrank ℝ Fs + 1 = Module.finrank ℝ E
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

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.noConfusion`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {Fs : Type u_3} →
            {inst_2 : NormedAddCommGroup Fs} →
              {inst_3 : NormedSpace ℝ Fs} →
                {t : M.HypersurfacePatch Fs} →
                  {E' : Type u_1} →
                    {inst' : NormedAddCommGroup E'} →
                      {inst'_1 : NormedSpace ℝ E'} →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} →
                          {Fs' : Type u_3} →
                            {inst'_2 : NormedAddCommGroup Fs'} →
                              {inst'_3 : NormedSpace ℝ Fs'} →
                                {t' : M'.HypersurfacePatch Fs'} →
                                  E = E' →
                                    inst ≍ inst' →
                                      inst_1 ≍ inst'_1 →
                                        M ≍ M' →
                                          Fs = Fs' →
                                            inst_2 ≍ inst'_2 →
                                              inst_3 ≍ inst'_3 →
                                                t ≍ t' →
                                                  SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.noConfusionType
                                                    P t t'
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.smooth_φ`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), ∀ y ∈ self.V, ContDiffAt ℝ 2 self.φ y
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.casesOn`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] →
            [inst_3 : NormedSpace ℝ Fs] →
              {motive : M.HypersurfacePatch Fs → Sort u} →
                (t : M.HypersurfacePatch Fs) →
                  ((V : Set Fs) →
                      (isOpen_V : IsOpen V) →
                        (φ N : Fs → E) →
                          (smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y) →
                            (smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y) →
                              (finiteDimensional : FiniteDimensional ℝ Fs) →
                                (codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E) →
                                  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                    (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                      (normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0) →
                                        (unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1) →
                                          motive
                                            { V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ,
                                              smooth_N := smooth_N, finiteDimensional := finiteDimensional,
                                              codim_one := codim_one, immersion := immersion, mem_U := mem_U,
                                              normal := normal, unit := unit }) →
                    motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} →
              {d : ℕ} → M.HypersurfacePatch Fs → (ℝ → E) → (Fin d → ℝ → E) → ℝ → Fs → (Fin d → Fs) → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.mk`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  y₀ ∈ Hs.V →
    γ t₀ = Hs.φ y₀ →
      deriv γ t₀ = Hs.N y₀ →
        (∀ (j : Fin d), J j t₀ = (fderiv ℝ Hs.φ y₀) (u j)) →
          (∀ (j : Fin d), M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)) →
            SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten.eq_1`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  (Hs : M.HypersurfacePatch Fs) (y u : Fs),
  Hs.weingarten y u = (fderiv ℝ Hs.N y) u + ((M.Γ (Hs.φ y)) ((fderiv ℝ Hs.φ y) u)) (Hs.N y)
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.unit`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs),
  ∀ y ∈ self.V, ((M.g (self.φ y)) (self.N y)) (self.N y) = -1
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_symm`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs},
  y ∈ Hs.V →
    ∀ (u v : Fs),
      ((M.g (Hs.φ y)) (Hs.weingarten y u)) ((fderiv ℝ Hs.φ y) v) =
        ((M.g (Hs.φ y)) (Hs.weingarten y v)) ((fderiv ℝ Hs.φ y) u)
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.φ`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] → [inst_3 : NormedSpace ℝ Fs] → M.HypersurfacePatch Fs → Fs → E
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.secondFF.eq_1`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  (Hs : M.HypersurfacePatch Fs) (y u v : Fs),
  Hs.secondFF y u v =
    ((M.g (Hs.φ y)) (Hs.N y))
      (((fderiv ℝ (fderiv ℝ Hs.φ) y) u) v + ((M.Γ (Hs.φ y)) ((fderiv ℝ Hs.φ y) u)) ((fderiv ℝ Hs.φ y) v))
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk.noConfusion`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          {inst_2 : NormedAddCommGroup Fs} →
            {inst_3 : NormedSpace ℝ Fs} →
              {P : Sort u} →
                {V : Set Fs} →
                  {isOpen_V : IsOpen V} →
                    {φ N : Fs → E} →
                      {smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y} →
                        {smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y} →
                          {finiteDimensional : FiniteDimensional ℝ Fs} →
                            {codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E} →
                              {immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)} →
                                {mem_U : ∀ y ∈ V, φ y ∈ M.U} →
                                  {normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0} →
                                    {unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1} →
                                      {V' : Set Fs} →
                                        {isOpen_V' : IsOpen V'} →
                                          {φ' N' : Fs → E} →
                                            {smooth_φ' : ∀ y ∈ V', ContDiffAt ℝ 2 φ' y} →
                                              {smooth_N' : ∀ y ∈ V', ContDiffAt ℝ 1 N' y} →
                                                {finiteDimensional' : FiniteDimensional ℝ Fs} →
                                                  {codim_one' : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E} →
                                                    {immersion' : ∀ y ∈ V', Function.Injective ⇑(fderiv ℝ φ' y)} →
                                                      {mem_U' : ∀ y ∈ V', φ' y ∈ M.U} →
                                                        {normal' :
                                                            ∀ y ∈ V',
                                                              ∀ (u : Fs),
                                                                ((M.g (φ' y)) (N' y)) ((fderiv ℝ φ' y) u) = 0} →
                                                          {unit' : ∀ y ∈ V', ((M.g (φ' y)) (N' y)) (N' y) = -1} →
                                                            { V := V, isOpen_V := isOpen_V, φ := φ, N := N,
                                                                  smooth_φ := smooth_φ, smooth_N := smooth_N,
                                                                  finiteDimensional := finiteDimensional,
                                                                  codim_one := codim_one, immersion := immersion,
                                                                  mem_U := mem_U, normal := normal, unit := unit } =
                                                                { V := V', isOpen_V := isOpen_V', φ := φ', N := N',
                                                                  smooth_φ := smooth_φ', smooth_N := smooth_N',
                                                                  finiteDimensional := finiteDimensional',
                                                                  codim_one := codim_one', immersion := immersion',
                                                                  mem_U := mem_U', normal := normal', unit := unit' } →
                                                              (V ≍ V' → φ ≍ φ' → N ≍ N' → P) → P
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.smooth_N`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), ∀ y ∈ self.V, ContDiffAt ℝ 1 self.N y
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.secondFF`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.HypersurfacePatch Fs → Fs → Fs → Fs → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.init`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → ∀ (j : Fin d), J j t₀ = (fderiv ℝ Hs.φ y₀) (u j)
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.ctorIdx`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} → {inst_2 : NormedAddCommGroup Fs} → {inst_3 : NormedSpace ℝ Fs} → M.HypersurfacePatch Fs → ℕ
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E →
        (Fs : Type u_3) → [inst : NormedAddCommGroup Fs] → [NormedSpace ℝ Fs] → Type (max u_1 u_3)
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.noConfusionType`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_1} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {Fs : Type u_3} →
            [inst_2 : NormedAddCommGroup Fs] →
              [inst_3 : NormedSpace ℝ Fs] →
                M.HypersurfacePatch Fs →
                  {E' : Type u_1} →
                    [inst' : NormedAddCommGroup E'] →
                      [inst'_1 : NormedSpace ℝ E'] →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} →
                          {Fs' : Type u_3} →
                            [inst'_2 : NormedAddCommGroup Fs'] →
                              [inst'_3 : NormedSpace ℝ Fs'] → M'.HypersurfacePatch Fs' → Sort u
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

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_sum`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs} {ι : Type u_3} (s : Finset ι) (c : ι → ℝ) (u : ι → Fs),
  Hs.weingarten y (∑ j ∈ s, c j • u j) = ∑ j ∈ s, c j • Hs.weingarten y (u j)
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.vel`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → deriv γ t₀ = Hs.N y₀
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk.sizeOf_spec`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] [inst_4 : SizeOf E] [inst_5 : SizeOf Fs] (V : Set Fs) (isOpen_V : IsOpen V) (φ N : Fs → E)
  (smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y) (smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y)
  (finiteDimensional : FiniteDimensional ℝ Fs) (codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E)
  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) (mem_U : ∀ y ∈ V, φ y ∈ M.U)
  (normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0)
  (unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1),
  sizeOf
      { V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ, smooth_N := smooth_N,
        finiteDimensional := finiteDimensional, codim_one := codim_one, immersion := immersion, mem_U := mem_U,
        normal := normal, unit := unit } =
    1 + sizeOf isOpen_V + sizeOf finiteDimensional + sizeOf codim_one
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] →
            [inst_3 : NormedSpace ℝ Fs] →
              (V : Set Fs) →
                IsOpen V →
                  (φ N : Fs → E) →
                    (∀ y ∈ V, ContDiffAt ℝ 2 φ y) →
                      (∀ y ∈ V, ContDiffAt ℝ 1 N y) →
                        FiniteDimensional ℝ Fs →
                          Module.finrank ℝ Fs + 1 = Module.finrank ℝ E →
                            (∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                              (∀ y ∈ V, φ y ∈ M.U) →
                                (∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0) →
                                  (∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1) → M.HypersurfacePatch Fs
```

#### `SingularityLab.Geometry.LorentzMetric.focal_of_budget_secondFF`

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
                  (∀ (j : Fin d), (fderiv ℝ Hs.φ y₀) (u j) = e j t₀) →
                    ∑ j, Hs.secondFF y₀ (u j) (u j) = ↑d * κ →
                      ContinuousOn α (Set.Icc t₀ t₁) →
                        (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ α t) →
                          (∀ t ∈ Set.Icc t₀ t₁, -(↑d * α t) ≤ M.ricci (γ t) (deriv γ t) (deriv γ t)) →
                            ∫ (t : ℝ) in t₀..t₁, α t < κ →
                              1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, α t) * (t₁ - t₀) →
                                ∃ b ∈ Set.Ioc t₀ t₁, SingularityLab.Geometry.LorentzMetric.IsFocal Hs γ S t₀ y₀ b
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.casesOn`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} →
              {d : ℕ} →
                {Hs : M.HypersurfacePatch Fs} →
                  {γ : ℝ → E} →
                    {J : Fin d → ℝ → E} →
                      {t₀ : ℝ} →
                        {y₀ : Fs} →
                          {u : Fin d → Fs} →
                            {motive : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → Sort u} →
                              (t : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u) →
                                ((mem : y₀ ∈ Hs.V) →
                                    (pos : γ t₀ = Hs.φ y₀) →
                                      (vel : deriv γ t₀ = Hs.N y₀) →
                                        (init : ∀ (j : Fin d), J j t₀ = (fderiv ℝ Hs.φ y₀) (u j)) →
                                          (init' : ∀ (j : Fin d), M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)) →
                                            motive ⋯) →
                                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.HypersurfacePatch Fs → Fs → Fs → E
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.rec`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] →
            [inst_3 : NormedSpace ℝ Fs] →
              {motive : M.HypersurfacePatch Fs → Sort u} →
                ((V : Set Fs) →
                    (isOpen_V : IsOpen V) →
                      (φ N : Fs → E) →
                        (smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y) →
                          (smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y) →
                            (finiteDimensional : FiniteDimensional ℝ Fs) →
                              (codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E) →
                                (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                  (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                    (normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0) →
                                      (unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1) →
                                        motive
                                          { V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ,
                                            smooth_N := smooth_N, finiteDimensional := finiteDimensional,
                                            codim_one := codim_one, immersion := immersion, mem_U := mem_U,
                                            normal := normal, unit := unit }) →
                  (t : M.HypersurfacePatch Fs) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.secondFF_symm`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs}, y ∈ Hs.V → ∀ (u v : Fs), Hs.secondFF y u v = Hs.secondFF y v u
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

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_smul`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs} (c : ℝ) (u : Fs), Hs.weingarten y (c • u) = c • Hs.weingarten y u
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.rec`

other；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} →
              {d : ℕ} →
                {Hs : M.HypersurfacePatch Fs} →
                  {γ : ℝ → E} →
                    {J : Fin d → ℝ → E} →
                      {t₀ : ℝ} →
                        {y₀ : Fs} →
                          {u : Fin d → Fs} →
                            {motive : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → Sort u} →
                              ((mem : y₀ ∈ Hs.V) →
                                  (pos : γ t₀ = Hs.φ y₀) →
                                    (vel : deriv γ t₀ = Hs.N y₀) →
                                      (init : ∀ (j : Fin d), J j t₀ = (fderiv ℝ Hs.φ y₀) (u j)) →
                                        (init' : ∀ (j : Fin d), M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)) →
                                          motive ⋯) →
                                (t : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.hasFDerivAt_g_comp`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs} {X Y : Fs → E},
  y ∈ Hs.V →
    DifferentiableAt ℝ X y →
      DifferentiableAt ℝ Y y →
        ∀ (u : Fs),
          HasDerivAt (fun s => ((M.g (Hs.φ (y + s • u))) (X (y + s • u))) (Y (y + s • u)))
            (((M.g (Hs.φ y)) (((M.Γ (Hs.φ y)) ((fderiv ℝ Hs.φ y) u)) (X y))) (Y y) +
                  ((M.g (Hs.φ y)) (X y)) (((M.Γ (Hs.φ y)) ((fderiv ℝ Hs.φ y) u)) (Y y)) +
                ((M.g (Hs.φ y)) ((fderiv ℝ X y) u)) (Y y) +
              ((M.g (Hs.φ y)) (X y)) ((fderiv ℝ Y y) u))
            0
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.immersion`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), ∀ y ∈ self.V, Function.Injective ⇑(fderiv ℝ self.φ y)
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

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_perp`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs}, y ∈ Hs.V → ∀ (u : Fs), ((M.g (Hs.φ y)) (Hs.N y)) (Hs.weingarten y u) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.pos`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → γ t₀ = Hs.φ y₀
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_add`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs} (u v : Fs), Hs.weingarten y (u + v) = Hs.weingarten y u + Hs.weingarten y v
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.init'`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u →
    ∀ (j : Fin d), M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.normal`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs),
  ∀ y ∈ self.V, ∀ (u : Fs), ((M.g (self.φ y)) (self.N y)) ((fderiv ℝ self.φ y) u) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.V`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] → [inst_3 : NormedSpace ℝ Fs] → M.HypersurfacePatch Fs → Set Fs
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.finiteDimensional`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), FiniteDimensional ℝ Fs
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.weingarten_secondFF`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {Fs : Type u_2}
  [inst_3 : NormedAddCommGroup Fs] [inst_4 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E}
  {Hs : M.HypersurfacePatch Fs} {y : Fs},
  y ∈ Hs.V → ∀ (u v : Fs), ((M.g (Hs.φ y)) (Hs.weingarten y u)) ((fderiv ℝ Hs.φ y) v) = -Hs.secondFF y u v
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.recOn`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {Fs : Type u_2} →
        [inst_2 : NormedAddCommGroup Fs] →
          [inst_3 : NormedSpace ℝ Fs] →
            {M : SingularityLab.Geometry.LorentzMetric E} →
              {d : ℕ} →
                {Hs : M.HypersurfacePatch Fs} →
                  {γ : ℝ → E} →
                    {J : Fin d → ℝ → E} →
                      {t₀ : ℝ} →
                        {y₀ : Fs} →
                          {u : Fin d → Fs} →
                            {motive : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → Sort u} →
                              (t : SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u) →
                                ((mem : y₀ ∈ Hs.V) →
                                    (pos : γ t₀ = Hs.φ y₀) →
                                      (vel : deriv γ t₀ = Hs.N y₀) →
                                        (init : ∀ (j : Fin d), J j t₀ = (fderiv ℝ Hs.φ y₀) (u j)) →
                                          (init' : ∀ (j : Fin d), M.covD γ (J j) t₀ = Hs.weingarten y₀ (u j)) →
                                            motive ⋯) →
                                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk.inj`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E}
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} {inst_2 : NormedAddCommGroup Fs}
  {inst_3 : NormedSpace ℝ Fs} {V : Set Fs} {isOpen_V : IsOpen V} {φ N : Fs → E} {smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y}
  {smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y} {finiteDimensional : FiniteDimensional ℝ Fs}
  {codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E} {immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)}
  {mem_U : ∀ y ∈ V, φ y ∈ M.U} {normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0}
  {unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1} {V_1 : Set Fs} {isOpen_V_1 : IsOpen V_1} {φ_1 N_1 : Fs → E}
  {smooth_φ_1 : ∀ y ∈ V_1, ContDiffAt ℝ 2 φ_1 y} {smooth_N_1 : ∀ y ∈ V_1, ContDiffAt ℝ 1 N_1 y}
  {finiteDimensional_1 : FiniteDimensional ℝ Fs} {codim_one_1 : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E}
  {immersion_1 : ∀ y ∈ V_1, Function.Injective ⇑(fderiv ℝ φ_1 y)} {mem_U_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U}
  {normal_1 : ∀ y ∈ V_1, ∀ (u : Fs), ((M.g (φ_1 y)) (N_1 y)) ((fderiv ℝ φ_1 y) u) = 0}
  {unit_1 : ∀ y ∈ V_1, ((M.g (φ_1 y)) (N_1 y)) (N_1 y) = -1},
  { V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ, smooth_N := smooth_N,
        finiteDimensional := finiteDimensional, codim_one := codim_one, immersion := immersion, mem_U := mem_U,
        normal := normal, unit := unit } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, N := N_1, smooth_φ := smooth_φ_1, smooth_N := smooth_N_1,
        finiteDimensional := finiteDimensional_1, codim_one := codim_one_1, immersion := immersion_1, mem_U := mem_U_1,
        normal := normal_1, unit := unit_1 } →
    V = V_1 ∧ φ = φ_1 ∧ N = N_1
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.recOn`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] →
            [inst_3 : NormedSpace ℝ Fs] →
              {motive : M.HypersurfacePatch Fs → Sort u} →
                (t : M.HypersurfacePatch Fs) →
                  ((V : Set Fs) →
                      (isOpen_V : IsOpen V) →
                        (φ N : Fs → E) →
                          (smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y) →
                            (smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y) →
                              (finiteDimensional : FiniteDimensional ℝ Fs) →
                                (codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E) →
                                  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                    (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                      (normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0) →
                                        (unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1) →
                                          motive
                                            { V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ,
                                              smooth_N := smooth_N, finiteDimensional := finiteDimensional,
                                              codim_one := codim_one, immersion := immersion, mem_U := mem_U,
                                              normal := normal, unit := unit }) →
                    motive t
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

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mem_U`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), ∀ y ∈ self.V, self.φ y ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.parseval_timelike`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ} {x T : E} {f : Fin d → E},
  x ∈ M.U →
    ((M.g x) T) T = -1 →
      (∀ (i : Fin d), ((M.g x) T) (f i) = 0) →
        (∀ (i j : Fin d), ((M.g x) (f i)) (f j) = if i = j then 1 else 0) →
          Module.finrank ℝ E = d + 1 →
            ∀ {X Y : E}, ((M.g x) T) X = 0 → ((M.g x) X) Y = ∑ k, ((M.g x) (f k)) X * ((M.g x) (f k)) Y
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk.injEq`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (V : Set Fs) (isOpen_V : IsOpen V) (φ N : Fs → E) (smooth_φ : ∀ y ∈ V, ContDiffAt ℝ 2 φ y)
  (smooth_N : ∀ y ∈ V, ContDiffAt ℝ 1 N y) (finiteDimensional : FiniteDimensional ℝ Fs)
  (codim_one : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E) (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y))
  (mem_U : ∀ y ∈ V, φ y ∈ M.U) (normal : ∀ y ∈ V, ∀ (u : Fs), ((M.g (φ y)) (N y)) ((fderiv ℝ φ y) u) = 0)
  (unit : ∀ y ∈ V, ((M.g (φ y)) (N y)) (N y) = -1) (V_1 : Set Fs) (isOpen_V_1 : IsOpen V_1) (φ_1 N_1 : Fs → E)
  (smooth_φ_1 : ∀ y ∈ V_1, ContDiffAt ℝ 2 φ_1 y) (smooth_N_1 : ∀ y ∈ V_1, ContDiffAt ℝ 1 N_1 y)
  (finiteDimensional_1 : FiniteDimensional ℝ Fs) (codim_one_1 : Module.finrank ℝ Fs + 1 = Module.finrank ℝ E)
  (immersion_1 : ∀ y ∈ V_1, Function.Injective ⇑(fderiv ℝ φ_1 y)) (mem_U_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U)
  (normal_1 : ∀ y ∈ V_1, ∀ (u : Fs), ((M.g (φ_1 y)) (N_1 y)) ((fderiv ℝ φ_1 y) u) = 0)
  (unit_1 : ∀ y ∈ V_1, ((M.g (φ_1 y)) (N_1 y)) (N_1 y) = -1),
  ({ V := V, isOpen_V := isOpen_V, φ := φ, N := N, smooth_φ := smooth_φ, smooth_N := smooth_N,
        finiteDimensional := finiteDimensional, codim_one := codim_one, immersion := immersion, mem_U := mem_U,
        normal := normal, unit := unit } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, N := N_1, smooth_φ := smooth_φ_1, smooth_N := smooth_N_1,
        finiteDimensional := finiteDimensional_1, codim_one := codim_one_1, immersion := immersion_1, mem_U := mem_U_1,
        normal := normal_1, unit := unit_1 }) =
    (V = V_1 ∧ φ = φ_1 ∧ N = N_1)
```

#### `SingularityLab.Geometry.LorentzMetric.IsFocalTensor.mem`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {Fs : Type u_2}
  [inst_2 : NormedAddCommGroup Fs] [inst_3 : NormedSpace ℝ Fs] {M : SingularityLab.Geometry.LorentzMetric E} {d : ℕ}
  {Hs : M.HypersurfacePatch Fs} {γ : ℝ → E} {J : Fin d → ℝ → E} {t₀ : ℝ} {y₀ : Fs} {u : Fin d → Fs},
  SingularityLab.Geometry.LorentzMetric.IsFocalTensor Hs γ J t₀ y₀ u → y₀ ∈ Hs.V
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.N`

def；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {Fs : Type u_3} →
          [inst_2 : NormedAddCommGroup Fs] → [inst_3 : NormedSpace ℝ Fs] → M.HypersurfacePatch Fs → Fs → E
```

#### `SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.isOpen_V`

theorem；模块 `SingularityLab.Geometry.Focal`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {Fs : Type u_3} [inst_2 : NormedAddCommGroup Fs]
  [inst_3 : NormedSpace ℝ Fs] (self : M.HypersurfacePatch Fs), IsOpen self.V
```

#### `SingularityLab.Geometry.LorentzMetric.det_zero_iff_of_frameChange`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O A A' : Matrix (Fin d) (Fin d) ℝ}, O * O.transpose = 1 → A' = O * A → (A'.det = 0 ↔ A.det = 0)
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange.eq_1`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e e' : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  M.frameChange γ e e' t i j = ((M.g (γ t)) (e' i t)) (e j t)
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange_timelike`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e e' J : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    M.IsTimelikeFrame γ e' S →
      Module.finrank ℝ E = d + 1 →
        ∀ {t : ℝ},
          t ∈ S →
            (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
              (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (M.covD γ (J j) t) = 0) →
                M.frameChange γ e e' t * (M.frameChange γ e e' t).transpose = 1 ∧
                  M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
                    M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
                      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t).transpose
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange`

def；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E →
        {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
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

#### `SingularityLab.Geometry.LorentzMetric.invariants_of_frameChange`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ},
  O * O.transpose = 1 →
    ∀ {A A' P P' : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ t : ℝ},
      A' t = O * A t →
        A' t₀ = O * A t₀ →
          P' t = O * P t →
            (A t).det ≠ 0 →
              (A t₀).det ≠ 0 →
                SingularityLab.MatrixODE.theta (A' t) (P' t) = SingularityLab.MatrixODE.theta (A t) (P t) ∧
                  SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (A' t) (P' t)) =
                      SingularityLab.MatrixODE.frobSq (SingularityLab.MatrixODE.shear (A t) (P t)) ∧
                    SingularityLab.MatrixODE.detRatio A' t₀ t = SingularityLab.MatrixODE.detRatio A t₀ t
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange_core`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e e' J : Fin d → ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    (∀ (i : Fin d) (Y : E),
        ((M.g (γ t)) (deriv γ t)) Y = 0 →
          ((M.g (γ t)) (e' i t)) Y = ∑ k, M.frameChange γ e e' t i k * ((M.g (γ t)) (e k t)) Y) →
      (∀ (j : Fin d),
          M.riem (γ t) (e' j t) (deriv γ t) (deriv γ t) =
            ∑ l, M.frameChange γ e e' t j l • M.riem (γ t) (e l t) (deriv γ t) (deriv γ t)) →
        (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (e' j t) = 0) →
          (∀ (i j : Fin d), ((M.g (γ t)) (e' i t)) (e' j t) = if i = j then 1 else 0) →
            (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (J j t) = 0) →
              (∀ (j : Fin d), ((M.g (γ t)) (deriv γ t)) (M.covD γ (J j) t) = 0) →
                M.frameChange γ e e' t * (M.frameChange γ e e' t).transpose = 1 ∧
                  M.jacobiMat γ e' J t = M.frameChange γ e e' t * M.jacobiMat γ e J t ∧
                    M.jacobiMat' γ e' J t = M.frameChange γ e e' t * M.jacobiMat' γ e J t ∧
                      M.tidal γ e' t = M.frameChange γ e e' t * M.tidal γ e t * (M.frameChange γ e e' t).transpose
```

#### `SingularityLab.Geometry.LorentzMetric.frameChange_const`

theorem；模块 `SingularityLab.Geometry.FrameChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ : ℝ → E} {e e' : Fin d → ℝ → E} {S : Set ℝ},
  IsOpen S →
    IsPreconnected S →
      (∀ t ∈ S, γ t ∈ M.U) →
        (∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
          (∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e i) (-((M.Γ (γ t)) (deriv γ t)) (e i t)) t) →
            (∀ (i : Fin d), ∀ t ∈ S, HasDerivAt (e' i) (-((M.Γ (γ t)) (deriv γ t)) (e' i t)) t) →
              ∀ {s t : ℝ}, s ∈ S → t ∈ S → M.frameChange γ e e' s = M.frameChange γ e e' t
```

#### `SingularityLab.MatrixODE.HasVDerivAt`

def；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → (ℝ → Fin d → ℝ) → (Fin d → ℝ) → ℝ → Prop
```

#### `SingularityLab.MatrixODE.HasMDerivAt.continuousAt'`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {t : ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {A' : Matrix (Fin d) (Fin d) ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t → ContinuousAt A t
```

#### `SingularityLab.MatrixODE.indexForm`

def；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → (ℝ → Matrix (Fin d) (Fin d) ℝ) → (ℝ → Fin d → ℝ) → (ℝ → Fin d → ℝ) → ℝ → ℝ → ℝ
```

#### `SingularityLab.MatrixODE.index_nonneg_regular`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
  a ≤ b →
    Set.Icc a b ⊆ S →
      (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
        (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
          (∀ t ∈ Set.Icc a b, ContinuousAt K t) →
            (∀ t ∈ Set.Icc a b,
                (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose =
                  SingularityLab.MatrixODE.expTensor (A t) (P t)) →
              (∀ t ∈ Set.Icc a b, (A t).det ≠ 0) →
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V a = 0 → V b = 0 → 0 ≤ SingularityLab.MatrixODE.indexForm K V V' a b
```

#### `SingularityLab.MatrixODE.continuousAt_mulVec`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {t : ℝ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ},
  ContinuousAt M t → ContinuousAt V t → ContinuousAt (fun s => (M s).mulVec (V s)) t
```

#### `SingularityLab.MatrixODE.HasVDerivAt.continuousAt`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {V' : Fin d → ℝ} {t : ℝ}, SingularityLab.MatrixODE.HasVDerivAt V V' t → ContinuousAt V t
```

#### `SingularityLab.MatrixODE.det_zero_of_index_neg`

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
                      (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                        (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                          V a = 0 →
                            V b = 0 →
                              SingularityLab.MatrixODE.indexForm K V V' a b < 0 → ∃ t ∈ Set.Ioc a b, (A t).det = 0
```

#### `SingularityLab.MatrixODE.indexIntegrand.eq_1`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (V V' : Fin d → ℝ),
  SingularityLab.MatrixODE.indexIntegrand K V V' = V' ⬝ᵥ V' - K.mulVec V ⬝ᵥ V
```

#### `SingularityLab.MatrixODE.dot_self_nonneg`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (x : Fin d → ℝ), 0 ≤ x ⬝ᵥ x
```

#### `SingularityLab.MatrixODE.tendsto_q_point_source`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
  a < b →
    Set.Icc a b ⊆ S →
      (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
        (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
          A a = 0 →
            P a = 1 →
              (∀ t ∈ Set.Ioc a b, (A t).det ≠ 0) →
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  V a = 0 →
                    Filter.Tendsto (fun t => (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t) ⬝ᵥ V t)
                      (nhdsWithin a (Set.Ioi a)) (nhds 0)
```

#### `SingularityLab.MatrixODE.indexForm.eq_1`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (V V' : ℝ → Fin d → ℝ) (a b : ℝ),
  SingularityLab.MatrixODE.indexForm K V V' a b =
    ∫ (t : ℝ) in a..b, SingularityLab.MatrixODE.indexIntegrand (K t) (V t) (V' t)
```

#### `SingularityLab.MatrixODE.HasVDerivAt.dotProduct`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasVDerivAt V V' t →
    SingularityLab.MatrixODE.HasVDerivAt W W' t → HasDerivAt (fun s => V s ⬝ᵥ W s) (V' ⬝ᵥ W t + V t ⬝ᵥ W') t
```

#### `SingularityLab.MatrixODE.indexIntegrand`

def；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {d : ℕ} → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
```

#### `SingularityLab.MatrixODE.symm_dot`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}, B.transpose = B → ∀ (x y : Fin d → ℝ), B.mulVec x ⬝ᵥ y = x ⬝ᵥ B.mulVec y
```

#### `SingularityLab.MatrixODE.picone`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {t : ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {V' : ℝ → Fin d → ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
    SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
      (A t).det ≠ 0 →
        (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose = SingularityLab.MatrixODE.expTensor (A t) (P t) →
          SingularityLab.MatrixODE.HasVDerivAt V (V' t) t →
            HasDerivAt (fun s => (SingularityLab.MatrixODE.expTensor (A s) (P s)).mulVec (V s) ⬝ᵥ V s)
              (SingularityLab.MatrixODE.indexIntegrand (K t) (V t) (V' t) -
                (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)) ⬝ᵥ
                  (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)))
              t
```

#### `SingularityLab.MatrixODE.continuousAt_dot`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V W : ℝ → Fin d → ℝ} {t : ℝ}, ContinuousAt V t → ContinuousAt W t → ContinuousAt (fun s => V s ⬝ᵥ W s) t
```

#### `SingularityLab.MatrixODE.HasVDerivAt.sub`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ},
  SingularityLab.MatrixODE.HasVDerivAt V V' t →
    SingularityLab.MatrixODE.HasVDerivAt W W' t → SingularityLab.MatrixODE.HasVDerivAt (fun s => V s - W s) (V' - W') t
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

#### `SingularityLab.MatrixODE.index_eq_picone`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ},
  a ≤ b →
    Set.Icc a b ⊆ S →
      (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
        (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
          (∀ t ∈ Set.Icc a b, ContinuousAt K t) →
            (∀ t ∈ Set.Icc a b,
                (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose =
                  SingularityLab.MatrixODE.expTensor (A t) (P t)) →
              (∀ t ∈ Set.Icc a b, (A t).det ≠ 0) →
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    SingularityLab.MatrixODE.indexForm K V V' a b =
                      (∫ (t : ℝ) in a..b,
                            (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)) ⬝ᵥ
                              (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t))) +
                          (SingularityLab.MatrixODE.expTensor (A b) (P b)).mulVec (V b) ⬝ᵥ V b -
                        (SingularityLab.MatrixODE.expTensor (A a) (P a)).mulVec (V a) ⬝ᵥ V a
```

#### `SingularityLab.MatrixODE.continuousAt_matrix_inv`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {M₀ : Matrix (Fin d) (Fin d) ℝ}, M₀.det ≠ 0 → ContinuousAt (fun M => M⁻¹) M₀
```

#### `SingularityLab.MatrixODE.wronskian.eq_1`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.wronskian A P = A.transpose * P - P.transpose * A
```

#### `SingularityLab.MatrixODE.HasMDerivAt.mulVec`

theorem；模块 `SingularityLab.MatrixODE.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {V' : Fin d → ℝ} {t : ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
  {A' : Matrix (Fin d) (Fin d) ℝ},
  SingularityLab.MatrixODE.HasMDerivAt A A' t →
    SingularityLab.MatrixODE.HasVDerivAt V V' t →
      SingularityLab.MatrixODE.HasVDerivAt (fun s => (A s).mulVec (V s)) (A'.mulVec (V t) + (A t).mulVec V') t
```

#### `SingularityLab.Geometry.LorentzMetric.hasVDerivAt_comps`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    ∀ {t : ℝ},
      t ∈ S →
        DifferentiableAt ℝ X t → SingularityLab.MatrixODE.HasVDerivAt (M.comps γ e X) (M.comps γ e (M.covD γ X) t) t
```

#### `SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom.eq_1`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (γ X : ℝ → E) (t : ℝ),
  M.indexIntegrandGeom γ X t =
    ((M.g (γ t)) (M.covD γ X t)) (M.covD γ X t) - ((M.g (γ t)) (M.riem (γ t) (X t) (deriv γ t) (deriv γ t))) (X t)
```

#### `SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom`

def；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.jacobi_ibp`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ X : ℝ → E} {S : Set ℝ} {J : ℝ → E},
  M.IsJacobiField γ J S →
    (∀ t ∈ S, γ t ∈ M.U) →
      (∀ t ∈ S, HasDerivAt γ (deriv γ t) t) →
        ∀ {a b : ℝ},
          Set.uIcc a b ⊆ S →
            (∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ X t) →
              IntervalIntegrable
                  (fun t =>
                    ((M.g (γ t)) (M.covD γ J t)) (M.covD γ X t) -
                      ((M.g (γ t)) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t))) (X t))
                  MeasureTheory.volume a b →
                ∫ (t : ℝ) in a..b,
                    ((M.g (γ t)) (M.covD γ J t)) (M.covD γ X t) -
                      ((M.g (γ t)) (M.riem (γ t) (J t) (deriv γ t) (deriv γ t))) (X t) =
                  ((M.g (γ b)) (M.covD γ J b)) (X b) - ((M.g (γ a)) (M.covD γ J a)) (X a)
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

#### `SingularityLab.Geometry.LorentzMetric.indexGeom_eq_frame`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 →
      ∀ {a b : ℝ},
        a ≤ b →
          Set.Icc a b ⊆ S →
            (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (X t) = 0) →
              (∀ t ∈ Set.Icc a b, ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0) →
                M.indexGeom γ X a b =
                  SingularityLab.MatrixODE.indexForm (M.tidal γ e) (M.comps γ e X) (M.comps γ e (M.covD γ X)) a b
```

#### `SingularityLab.Geometry.LorentzMetric.indexGeom`

def；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → (ℝ → E) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.comps.eq_1`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e : Fin d → ℝ → E) (X : ℝ → E) (t : ℝ) (i : Fin d),
  M.comps γ e X t i = ((M.g (γ t)) (e i t)) (X t)
```

#### `SingularityLab.Geometry.LorentzMetric.comps`

def；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E → {d : ℕ} → (ℝ → E) → (Fin d → ℝ → E) → (ℝ → E) → ℝ → Fin d → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.index_integrand_frame`

theorem；模块 `SingularityLab.Geometry.IndexForm`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsTimelikeFrame γ e S →
    Module.finrank ℝ E = d + 1 →
      ∀ {t : ℝ},
        t ∈ S →
          ((M.g (γ t)) (deriv γ t)) (X t) = 0 →
            ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0 →
              M.indexIntegrandGeom γ X t =
                SingularityLab.MatrixODE.indexIntegrand (M.tidal γ e t) (M.comps γ e X t) (M.comps γ e (M.covD γ X) t)
```

#### `SingularityLab.Geometry.Minkowski.eta_isLorentzian`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.IsLorentzian SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_jacN`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2) (t : ℝ),
  HasDerivAt (SingularityLab.Geometry.Minkowski.jacN j)
    (SingularityLab.Geometry.Minkowski.coefN' j • SingularityLab.Geometry.Minkowski.ev j.succ.succ) t
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_timelike_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
    SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT 0 =
  1
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_null_inv`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t)⁻¹ =
      Matrix.diagonal fun j => (SingularityLab.Geometry.Minkowski.coefN j t)⁻¹
```

#### `SingularityLab.Geometry.Minkowski.minkowski.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski =
  { U := Set.univ, isOpen_U := SingularityLab.Geometry.Minkowski.minkowski._proof_1,
    g := fun x => SingularityLab.Geometry.Minkowski.eta, smooth := SingularityLab.Geometry.Minkowski.minkowski._proof_3,
    lorentz := ⋯ }
```

#### `SingularityLab.Geometry.Minkowski.variation_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2),
  SingularityLab.Geometry.Minkowski.minkowski.IsGeodesicVariation
      (fun p => p.2 • SingularityLab.Geometry.Minkowski.kN + p.1 • SingularityLab.Geometry.Minkowski.jacN j p.2)
      Set.univ ∧
    (∀ (t : ℝ),
        (fun p => p.2 • SingularityLab.Geometry.Minkowski.kN + p.1 • SingularityLab.Geometry.Minkowski.jacN j p.2)
            (0, t) =
          SingularityLab.Geometry.Minkowski.nullline t) ∧
      ∀ (t : ℝ),
        deriv
            (fun s =>
              (fun p => p.2 • SingularityLab.Geometry.Minkowski.kN + p.1 • SingularityLab.Geometry.Minkowski.jacN j p.2)
                (s, t))
            0 =
          SingularityLab.Geometry.Minkowski.jacN j t
```

#### `SingularityLab.Geometry.Minkowski.eta_ev`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (a b : Fin 4),
  (SingularityLab.Geometry.Minkowski.eta (SingularityLab.Geometry.Minkowski.ev a))
      (SingularityLab.Geometry.Minkowski.ev b) =
    if a = b then SingularityLab.Geometry.Minkowski.sgn a else 0
```

#### `SingularityLab.Geometry.Minkowski.frameT`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 3 → ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.amplitude_timelike_cube`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.amplitude 3
          (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
            SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT)
          0 t ^
        3 =
      1 - t
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_amplitude_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    HasDerivAt
      (SingularityLab.MatrixODE.amplitude 3
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT)
        0)
      (-1 /
        (3 *
          SingularityLab.MatrixODE.amplitude 3
              (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
                SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT)
              0 t ^
            2))
      t
```

#### `SingularityLab.Geometry.Minkowski.det_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
        SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t).det =
    1 - t
```

#### `SingularityLab.Geometry.Minkowski.minkowski_riem`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (x u v w : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.Minkowski.minkowski.riem x u v w = 0
```

#### `SingularityLab.Geometry.Minkowski.tidal_nullline_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.tidal SingularityLab.Geometry.Minkowski.nullline
      SingularityLab.Geometry.Minkowski.frameN t =
    0
```

#### `SingularityLab.Geometry.Minkowski.geodesic_timeline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsGeodesic SingularityLab.Geometry.Minkowski.timeline Set.univ
```

#### `SingularityLab.Geometry.Minkowski.timeline.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.Minkowski.timeline t = t • SingularityLab.Geometry.Minkowski.ev 0
```

#### `SingularityLab.Geometry.Minkowski.no_C1_extension_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ¬∃ Wt,
    ContDiffAt ℝ 1 Wt 1 ∧
      ∀ᶠ (t : ℝ) in nhdsWithin 1 (Set.Iio 1),
        Wt t =
          SingularityLab.MatrixODE.amplitude 2
            (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
              SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN)
            0 t
```

#### `SingularityLab.Geometry.Minkowski.timeline`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.jacN_isJacobi`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2),
  SingularityLab.Geometry.Minkowski.minkowski.IsJacobiField SingularityLab.Geometry.Minkowski.nullline
    (SingularityLab.Geometry.Minkowski.jacN j) Set.univ
```

#### `SingularityLab.Geometry.Minkowski.first_degeneration_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (∀ t ∈ Set.Ico 0 1,
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t).det ≠
      0) ∧
  (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
        SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT 1).det =
    0
```

#### `SingularityLab.Geometry.Minkowski.minkowski_Γ_fun`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.Γ = fun x => 0
```

#### `SingularityLab.Geometry.Minkowski.frameT_isTimelikeFrame`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsTimelikeFrame SingularityLab.Geometry.Minkowski.timeline
  SingularityLab.Geometry.Minkowski.frameT Set.univ
```

#### `SingularityLab.Geometry.Minkowski.no_C1_extension_of_pow`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {W : ℝ → ℝ} {n : ℕ},
  2 ≤ n →
    (∀ (t : ℝ), 0 < W t) →
      (∀ t < 1, W t ^ n = 1 - t) →
        (∀ t < 1, HasDerivAt W (-1 / (↑n * W t ^ (n - 1))) t) →
          ¬∃ Wt, ContDiffAt ℝ 1 Wt 1 ∧ ∀ᶠ (t : ℝ) in nhdsWithin 1 (Set.Iio 1), Wt t = W t
```

#### `SingularityLab.Geometry.Minkowski.tidal_timeline_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.tidal SingularityLab.Geometry.Minkowski.timeline
      SingularityLab.Geometry.Minkowski.frameT t =
    0
```

#### `SingularityLab.Geometry.Minkowski.covD_jacN`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2),
  SingularityLab.Geometry.Minkowski.minkowski.covD SingularityLab.Geometry.Minkowski.nullline
      (SingularityLab.Geometry.Minkowski.jacN j) =
    fun x => SingularityLab.Geometry.Minkowski.coefN' j • SingularityLab.Geometry.Minkowski.ev j.succ.succ
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiMat'.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} (γ : ℝ → E) (e J : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  M.jacobiMat' γ e J t i j = ((M.g (γ t)) (e i t)) (M.covD γ (J j) t)
```

#### `SingularityLab.Geometry.Minkowski.kN`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.deriv_nullline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv SingularityLab.Geometry.Minkowski.nullline = fun x => SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.Minkowski.maximal_timeline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsMaximalGeodesic SingularityLab.Geometry.Minkowski.timeline Set.univ
```

#### `SingularityLab.Geometry.Minkowski.minkowski_g`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (x : SingularityLab.Geometry.Minkowski.E4),
  SingularityLab.Geometry.Minkowski.minkowski.g x = SingularityLab.Geometry.Minkowski.eta
```

#### `SingularityLab.Geometry.Minkowski.maximal_nullline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsMaximalGeodesic SingularityLab.Geometry.Minkowski.nullline Set.univ
```

#### `SingularityLab.Geometry.Minkowski.coefN'`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 2 → ℝ
```

#### `SingularityLab.Geometry.Minkowski.frameN.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (i : Fin 2) (x : ℝ), SingularityLab.Geometry.Minkowski.frameN i x = SingularityLab.Geometry.Minkowski.ev i.succ.succ
```

#### `SingularityLab.Geometry.Minkowski.coefT'`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 3 → ℝ
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat'_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.nullline
      SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t =
    Matrix.diagonal SingularityLab.Geometry.Minkowski.coefN'
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_timeline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), HasDerivAt SingularityLab.Geometry.Minkowski.timeline (SingularityLab.Geometry.Minkowski.ev 0) t
```

#### `SingularityLab.Geometry.Minkowski.jacT_isJacobi`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3),
  SingularityLab.Geometry.Minkowski.minkowski.IsJacobiField SingularityLab.Geometry.Minkowski.timeline
    (SingularityLab.Geometry.Minkowski.jacT j) Set.univ
```

#### `SingularityLab.Geometry.Minkowski.amplitude_timelike_rpow`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.amplitude 3
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT)
        0 t =
      (1 - t) ^ (1 / 3)
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_amplitude_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    HasDerivAt
      (SingularityLab.MatrixODE.amplitude 2
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN)
        0)
      (-1 /
        (2 *
          SingularityLab.MatrixODE.amplitude 2
              (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
                SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN)
              0 t ^
            1))
      t
```

#### `SingularityLab.Geometry.LorentzMetric.mk.congr_simp`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (U U_1 : Set E) (e_U : U = U_1)
  (isOpen_U : IsOpen U) (g g_1 : E → E →L[ℝ] E →L[ℝ] ℝ) (e_g : g = g_1) (smooth : ContDiffOn ℝ (↑⊤) g U)
  (lorentz : ∀ x ∈ U, SingularityLab.Geometry.IsLorentzian (g x)),
  { U := U, isOpen_U := isOpen_U, g := g, smooth := smooth, lorentz := lorentz } =
    { U := U_1, isOpen_U := ⋯, g := g_1, smooth := ⋯, lorentz := ⋯ }
```

#### `SingularityLab.Geometry.Minkowski.det_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
        SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t).det =
    1 - t
```

#### `SingularityLab.Geometry.Minkowski.theta_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.theta
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t)
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t) =
      -1 / (1 - t)
```

#### `SingularityLab.Geometry.Minkowski.eta_apply`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (u v : SingularityLab.Geometry.Minkowski.E4),
  (SingularityLab.Geometry.Minkowski.eta u) v = -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_nullline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), HasDerivAt SingularityLab.Geometry.Minkowski.nullline SingularityLab.Geometry.Minkowski.kN t
```

#### `SingularityLab.Geometry.Minkowski.kN.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.kN = SingularityLab.Geometry.Minkowski.ev 0 + SingularityLab.Geometry.Minkowski.ev 1
```

#### `SingularityLab.Geometry.Minkowski.jacT`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 3 → ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_coefN`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2) (t : ℝ),
  HasDerivAt (SingularityLab.Geometry.Minkowski.coefN j) (SingularityLab.Geometry.Minkowski.coefN' j) t
```

#### `SingularityLab.Geometry.Minkowski.nullline`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.frameT.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (i : Fin 3) (x : ℝ), SingularityLab.Geometry.Minkowski.frameT i x = SingularityLab.Geometry.Minkowski.ev i.succ
```

#### `SingularityLab.Geometry.Minkowski.deriv_timeline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  deriv SingularityLab.Geometry.Minkowski.timeline = fun x => SingularityLab.Geometry.Minkowski.ev 0
```

#### `SingularityLab.Geometry.Minkowski.minkowski`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.LorentzMetric SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.finrank_E4`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Module.finrank ℝ SingularityLab.Geometry.Minkowski.E4 = 4
```

#### `SingularityLab.Geometry.Minkowski.jacN`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 2 → ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.ev.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (a : Fin 4), SingularityLab.Geometry.Minkowski.ev a = Pi.single a 1
```

#### `SingularityLab.Geometry.Minkowski.frameN`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 2 → ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.amplitude_null_rpow`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.amplitude 2
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN)
        0 t =
      (1 - t) ^ (1 / 2)
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
      SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t =
    Matrix.diagonal fun j => SingularityLab.Geometry.Minkowski.coefT j t
```

#### `SingularityLab.Geometry.Minkowski.lN.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (x : ℝ),
  SingularityLab.Geometry.Minkowski.lN x =
    (1 / 2) • (SingularityLab.Geometry.Minkowski.ev 0 - SingularityLab.Geometry.Minkowski.ev 1)
```

#### `SingularityLab.Geometry.Minkowski.coefN.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2) (t : ℝ), SingularityLab.Geometry.Minkowski.coefN j t = if j = 0 then 1 - t else 1
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_coefT`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3) (t : ℝ),
  HasDerivAt (SingularityLab.Geometry.Minkowski.coefT j) (SingularityLab.Geometry.Minkowski.coefT' j) t
```

#### `SingularityLab.Geometry.Minkowski.lN`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ℝ → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.nullline.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ), SingularityLab.Geometry.Minkowski.nullline t = t • SingularityLab.Geometry.Minkowski.kN
```

#### `SingularityLab.Geometry.Minkowski.coefN`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 2 → ℝ → ℝ
```

#### `SingularityLab.Geometry.Minkowski.first_degeneration_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (∀ t ∈ Set.Ico 0 1,
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
          SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t).det ≠
      0) ∧
  (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
        SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN 1).det =
    0
```

#### `SingularityLab.Geometry.Minkowski.ev`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 4 → SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.Minkowski.wronskian_timelike_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.MatrixODE.wronskian
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
      SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT 0)
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.timeline
      SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT 0) =
  0
```

#### `SingularityLab.Geometry.Minkowski.jacT.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3) (t : ℝ),
  SingularityLab.Geometry.Minkowski.jacT j t =
    SingularityLab.Geometry.Minkowski.coefT j t • SingularityLab.Geometry.Minkowski.ev j.succ
```

#### `SingularityLab.Geometry.Minkowski.theta_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.theta
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t)
        (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t) =
      -1 / (1 - t)
```

#### `SingularityLab.Geometry.Minkowski.coefT'.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3), SingularityLab.Geometry.Minkowski.coefT' j = if j = 0 then -1 else 0
```

#### `SingularityLab.Geometry.Minkowski.amplitude_null_sq`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    SingularityLab.MatrixODE.amplitude 2
          (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
            SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN)
          0 t ^
        2 =
      1 - t
```

#### `SingularityLab.Geometry.Minkowski.coefN'.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2), SingularityLab.Geometry.Minkowski.coefN' j = if j = 0 then -1 else 0
```

#### `SingularityLab.Geometry.Minkowski.no_C1_extension_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ¬∃ Wt,
    ContDiffAt ℝ 1 Wt 1 ∧
      ∀ᶠ (t : ℝ) in nhdsWithin 1 (Set.Iio 1),
        Wt t =
          SingularityLab.MatrixODE.amplitude 3
            (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
              SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT)
            0 t
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_null`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
      SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN t =
    Matrix.diagonal fun j => SingularityLab.Geometry.Minkowski.coefN j t
```

#### `SingularityLab.Geometry.Minkowski.frameN_isNullFrame`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsNullFrame SingularityLab.Geometry.Minkowski.nullline
  SingularityLab.Geometry.Minkowski.lN SingularityLab.Geometry.Minkowski.frameN Set.univ
```

#### `SingularityLab.Geometry.Minkowski.eta`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.E4 →L[ℝ] SingularityLab.Geometry.Minkowski.E4 →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.Minkowski.coefT`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 3 → ℝ → ℝ
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_timelike_inv`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {t : ℝ},
  t < 1 →
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
          SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t)⁻¹ =
      Matrix.diagonal fun j => (SingularityLab.Geometry.Minkowski.coefT j t)⁻¹
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat_null_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
    SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN 0 =
  1
```

#### `SingularityLab.Geometry.Minkowski.minkowski_ricci`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (x v w : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.Minkowski.minkowski.ricci x v w = 0
```

#### `SingularityLab.Geometry.Minkowski.jacobiMat'_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.timeline
      SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t =
    Matrix.diagonal SingularityLab.Geometry.Minkowski.coefT'
```

#### `SingularityLab.Geometry.Minkowski.variation_timelike`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3),
  SingularityLab.Geometry.Minkowski.minkowski.IsGeodesicVariation
      (fun p => p.2 • SingularityLab.Geometry.Minkowski.ev 0 + p.1 • SingularityLab.Geometry.Minkowski.jacT j p.2)
      Set.univ ∧
    (∀ (t : ℝ),
        (fun p => p.2 • SingularityLab.Geometry.Minkowski.ev 0 + p.1 • SingularityLab.Geometry.Minkowski.jacT j p.2)
            (0, t) =
          SingularityLab.Geometry.Minkowski.timeline t) ∧
      ∀ (t : ℝ),
        deriv
            (fun s =>
              (fun p =>
                  p.2 • SingularityLab.Geometry.Minkowski.ev 0 + p.1 • SingularityLab.Geometry.Minkowski.jacT j p.2)
                (s, t))
            0 =
          SingularityLab.Geometry.Minkowski.jacT j t
```

#### `SingularityLab.MatrixODE.wronskian.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} (A P : Matrix (Fin d) (Fin d) ℝ), SingularityLab.MatrixODE.wronskian A P = A.transpose * P - P.transpose * A
```

#### `SingularityLab.Geometry.Minkowski.E4`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Type
```

#### `SingularityLab.Geometry.Minkowski.theta_timelike_tendsto`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Filter.Tendsto
  (fun t =>
    SingularityLab.MatrixODE.theta
      (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.timeline
        SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t)
      (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.timeline
        SingularityLab.Geometry.Minkowski.frameT SingularityLab.Geometry.Minkowski.jacT t))
  (nhdsWithin 1 (Set.Iio 1)) Filter.atBot
```

#### `SingularityLab.Geometry.Minkowski.sgn.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.sgn = ![-1, 1, 1, 1]
```

#### `SingularityLab.Geometry.Minkowski.geodesic_nullline`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.minkowski.IsGeodesic SingularityLab.Geometry.Minkowski.nullline Set.univ
```

#### `SingularityLab.Geometry.Minkowski.coefT.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3) (t : ℝ), SingularityLab.Geometry.Minkowski.coefT j t = if j = 0 then 1 - t else 1
```

#### `SingularityLab.Geometry.Minkowski.sgn`

def；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fin 4 → ℝ
```

#### `SingularityLab.Geometry.Minkowski.eta.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.Minkowski.eta =
  ∑ a,
    SingularityLab.Geometry.Minkowski.sgn a •
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj a) (ContinuousLinearMap.proj a)
```

#### `SingularityLab.Geometry.Minkowski.minkowski_covD`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (γ V : ℝ → SingularityLab.Geometry.Minkowski.E4) (t : ℝ),
  SingularityLab.Geometry.Minkowski.minkowski.covD γ V t = deriv V t
```

#### `SingularityLab.Geometry.Minkowski.hasDerivAt_jacT`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3) (t : ℝ),
  HasDerivAt (SingularityLab.Geometry.Minkowski.jacT j)
    (SingularityLab.Geometry.Minkowski.coefT' j • SingularityLab.Geometry.Minkowski.ev j.succ) t
```

#### `SingularityLab.Geometry.Minkowski.covD_jacT`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 3),
  SingularityLab.Geometry.Minkowski.minkowski.covD SingularityLab.Geometry.Minkowski.timeline
      (SingularityLab.Geometry.Minkowski.jacT j) =
    fun x => SingularityLab.Geometry.Minkowski.coefT' j • SingularityLab.Geometry.Minkowski.ev j.succ
```

#### `SingularityLab.Geometry.Minkowski.wronskian_null_zero`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.MatrixODE.wronskian
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat SingularityLab.Geometry.Minkowski.nullline
      SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN 0)
    (SingularityLab.Geometry.Minkowski.minkowski.jacobiMat' SingularityLab.Geometry.Minkowski.nullline
      SingularityLab.Geometry.Minkowski.frameN SingularityLab.Geometry.Minkowski.jacN 0) =
  0
```

#### `SingularityLab.Geometry.Minkowski.minkowski_Γ`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (x : SingularityLab.Geometry.Minkowski.E4), SingularityLab.Geometry.Minkowski.minkowski.Γ x = 0
```

#### `SingularityLab.Geometry.Minkowski.jacN.eq_1`

theorem；模块 `SingularityLab.Geometry.Minkowski`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ (j : Fin 2) (t : ℝ),
  SingularityLab.Geometry.Minkowski.jacN j t =
    SingularityLab.Geometry.Minkowski.coefN j t • SingularityLab.Geometry.Minkowski.ev j.succ.succ
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.chris`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {M : SingularityLab.Geometry.LorentzMetric E} → M.ChartMap → E → E →L[ℝ] E →L[ℝ] E
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_chris`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C : M.ChartMap) {y : E},
  y ∈ C.V →
    ∀ (u v : E),
      (fderiv ℝ C.φ y) (((C.chris y) u) v) =
        ((fderiv ℝ (fderiv ℝ C.φ) y) u) v + ((M.Γ (C.φ y)) ((fderiv ℝ C.φ y) u)) ((fderiv ℝ C.φ y) v)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.ricci_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E},
  y ∈ C.V → ∀ (v w : E), C.pullback.ricci y v w = M.ricci (C.φ y) ((fderiv ℝ C.φ y) v) ((fderiv ℝ C.φ y) w)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm_apply`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E) (u v : E),
  ((SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L) u) v = (B (L u)) (L v)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.tidal_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {d : ℕ} {c : ℝ → E} {e' : Fin d → ℝ → E} {t : ℝ},
  c t ∈ C.V →
    DifferentiableAt ℝ c t →
      C.pullback.tidal c e' t = M.tidal (fun s => C.φ (c s)) (fun i s => (fderiv ℝ C.φ (c s)) (e' i s)) t
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.jacobiMat_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {d : ℕ} {c : ℝ → E} {e' J' : Fin d → ℝ → E} {t : ℝ},
  c t ∈ C.V →
    DifferentiableAt ℝ c t →
      (∀ (j : Fin d), DifferentiableAt ℝ (J' j) t) →
        C.pullback.jacobiMat c e' J' t =
            M.jacobiMat (fun s => C.φ (c s)) (fun i s => (fderiv ℝ C.φ (c s)) (e' i s))
              (fun j s => (fderiv ℝ C.φ (c s)) (J' j s)) t ∧
          C.pullback.jacobiMat' c e' J' t =
            M.jacobiMat' (fun s => C.φ (c s)) (fun i s => (fderiv ℝ C.φ (c s)) (e' i s))
              (fun j s => (fderiv ℝ C.φ (c s)) (J' j s)) t
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.invertible`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (self : M.ChartMap), ∀ y ∈ self.V, (fderiv ℝ self.φ y).IsInvertible
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.pullback.congr_simp`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C C_1 : M.ChartMap), C = C_1 → C.pullback = C_1.pullback
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.recOn`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {motive : M.ChartMap → Sort u} →
          (t : M.ChartMap) →
            ((V : Set E) →
                (isOpen_V : IsOpen V) →
                  (φ : E → E) →
                    (smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) →
                      (maps : ∀ y ∈ V, φ y ∈ M.U) →
                        (invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible) →
                          motive
                            { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps,
                              invertible := invertible }) →
              motive t
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.mk.injEq`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (V : Set E) (isOpen_V : IsOpen V) (φ : E → E)
  (smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) (maps : ∀ y ∈ V, φ y ∈ M.U)
  (invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible) (V_1 : Set E) (isOpen_V_1 : IsOpen V_1) (φ_1 : E → E)
  (smooth_1 : ∀ y ∈ V_1, ContDiffAt ℝ (↑⊤) φ_1 y) (maps_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U)
  (invertible_1 : ∀ y ∈ V_1, (fderiv ℝ φ_1 y).IsInvertible),
  ({ V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps, invertible := invertible } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, smooth := smooth_1, maps := maps_1, invertible := invertible_1 }) =
    (V = V_1 ∧ φ = φ_1)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.V`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {M : SingularityLab.Geometry.LorentzMetric E} → M.ChartMap → Set E
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.chris.eq_1`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C : M.ChartMap) (y : E),
  C.chris y =
    (ContinuousLinearMap.compL ℝ E E E) (fderiv ℝ C.φ y).inverse ∘SL
      (fderiv ℝ (fderiv ℝ C.φ) y + (M.Γ (C.φ y)).bilinearComp (fderiv ℝ C.φ y) (fderiv ℝ C.φ y))
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.isGeodesic_comp`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {c : ℝ → E} {I : Set ℝ},
  C.pullback.IsGeodesic c I → M.IsGeodesic (fun s => C.φ (c s)) I
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.D2φ_symm`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E},
  y ∈ C.V → ∀ (u v : E), ((fderiv ℝ (fderiv ℝ C.φ) y) u) v = ((fderiv ℝ (fderiv ℝ C.φ) y) v) u
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.covD_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {c Vf : ℝ → E} {t : ℝ},
  c t ∈ C.V →
    DifferentiableAt ℝ c t →
      DifferentiableAt ℝ Vf t →
        M.covD (fun s => C.φ (c s)) (fun s => (fderiv ℝ C.φ (c s)) (Vf s)) t =
          (fderiv ℝ C.φ (c t)) (C.pullback.covD c Vf t)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap`

other；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → Type u_1
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.mk.inj`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E}
  {M : SingularityLab.Geometry.LorentzMetric E} {V : Set E} {isOpen_V : IsOpen V} {φ : E → E}
  {smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y} {maps : ∀ y ∈ V, φ y ∈ M.U}
  {invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible} {V_1 : Set E} {isOpen_V_1 : IsOpen V_1} {φ_1 : E → E}
  {smooth_1 : ∀ y ∈ V_1, ContDiffAt ℝ (↑⊤) φ_1 y} {maps_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U}
  {invertible_1 : ∀ y ∈ V_1, (fderiv ℝ φ_1 y).IsInvertible},
  { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps, invertible := invertible } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, smooth := smooth_1, maps := maps_1, invertible := invertible_1 } →
    V = V_1 ∧ φ = φ_1
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.isLorentzian_pullForm`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {L : E →L[ℝ] E},
  SingularityLab.Geometry.IsLorentzian B →
    L.IsInvertible → SingularityLab.Geometry.IsLorentzian (SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm B L)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.Dφ_injective`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E}, y ∈ C.V → Function.Injective ⇑(fderiv ℝ C.φ y)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.smooth`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (self : M.ChartMap), ∀ y ∈ self.V, ContDiffAt ℝ (↑⊤) self.φ y
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] E) → E →L[ℝ] E →L[ℝ] ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.maps`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (self : M.ChartMap), ∀ y ∈ self.V, self.φ y ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.rec`

other；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {motive : M.ChartMap → Sort u} →
          ((V : Set E) →
              (isOpen_V : IsOpen V) →
                (φ : E → E) →
                  (smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) →
                    (maps : ∀ y ∈ V, φ y ∈ M.U) →
                      (invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible) →
                        motive
                          { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps,
                            invertible := invertible }) →
            (t : M.ChartMap) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.mk.sizeOf_spec`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} [inst_2 : SizeOf E] (V : Set E) (isOpen_V : IsOpen V) (φ : E → E)
  (smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) (maps : ∀ y ∈ V, φ y ∈ M.U)
  (invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible),
  sizeOf { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps, invertible := invertible } =
    1 + sizeOf isOpen_V
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.contDiffAt_fderiv`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C : M.ChartMap) {y : E}, y ∈ C.V → ContDiffAt ℝ (↑⊤) (fderiv ℝ C.φ) y
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.mk`

other；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        (V : Set E) →
          IsOpen V →
            (φ : E → E) →
              (∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) →
                (∀ y ∈ V, φ y ∈ M.U) → (∀ y ∈ V, (fderiv ℝ φ y).IsInvertible) → M.ChartMap
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g.fderiv_fderiv_apply'`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {L : E → E →L[ℝ] E} {y : E},
  DifferentiableAt ℝ L y → ∀ (v z : E), (fderiv ℝ (fun x => (L x) v) y) z = ((fderiv ℝ L y) z) v
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.mk.noConfusion`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {P : Sort u} →
          {V : Set E} →
            {isOpen_V : IsOpen V} →
              {φ : E → E} →
                {smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y} →
                  {maps : ∀ y ∈ V, φ y ∈ M.U} →
                    {invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible} →
                      {V' : Set E} →
                        {isOpen_V' : IsOpen V'} →
                          {φ' : E → E} →
                            {smooth' : ∀ y ∈ V', ContDiffAt ℝ (↑⊤) φ' y} →
                              {maps' : ∀ y ∈ V', φ' y ∈ M.U} →
                                {invertible' : ∀ y ∈ V', (fderiv ℝ φ' y).IsInvertible} →
                                  { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps,
                                        invertible := invertible } =
                                      { V := V', isOpen_V := isOpen_V', φ := φ', smooth := smooth', maps := maps',
                                        invertible := invertible' } →
                                    (V ≍ V' → φ ≍ φ' → P) → P
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.noConfusionType`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_1} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          M.ChartMap →
            {E' : Type u_1} →
              [inst' : NormedAddCommGroup E'] →
                [inst'_1 : NormedSpace ℝ E'] → {M' : SingularityLab.Geometry.LorentzMetric E'} → M'.ChartMap → Sort u
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.ctorIdx`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} → {M : SingularityLab.Geometry.LorentzMetric E} → M.ChartMap → ℕ
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.φ`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {M : SingularityLab.Geometry.LorentzMetric E} → M.ChartMap → E → E
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.riem_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E},
  y ∈ C.V →
    ∀ (u v w : E),
      (fderiv ℝ C.φ y) (C.pullback.riem y u v w) =
        M.riem (C.φ y) ((fderiv ℝ C.φ y) u) ((fderiv ℝ C.φ y) v) ((fderiv ℝ C.φ y) w)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.casesOn`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {motive : M.ChartMap → Sort u} →
          (t : M.ChartMap) →
            ((V : Set E) →
                (isOpen_V : IsOpen V) →
                  (φ : E → E) →
                    (smooth : ∀ y ∈ V, ContDiffAt ℝ (↑⊤) φ y) →
                      (maps : ∀ y ∈ V, φ y ∈ M.U) →
                        (invertible : ∀ y ∈ V, (fderiv ℝ φ y).IsInvertible) →
                          motive
                            { V := V, isOpen_V := isOpen_V, φ := φ, smooth := smooth, maps := maps,
                              invertible := invertible }) →
              motive t
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.noConfusion`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {t : M.ChartMap} →
            {E' : Type u_1} →
              {inst' : NormedAddCommGroup E'} →
                {inst'_1 : NormedSpace ℝ E'} →
                  {M' : SingularityLab.Geometry.LorentzMetric E'} →
                    {t' : M'.ChartMap} →
                      E = E' →
                        inst ≍ inst' →
                          inst_1 ≍ inst'_1 →
                            M ≍ M' → t ≍ t' → SingularityLab.Geometry.LorentzMetric.ChartMap.noConfusionType P t t'
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.pullback_g`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C : M.ChartMap) (y u v : E),
  ((C.pullback.g y) u) v = ((M.g (C.φ y)) ((fderiv ℝ C.φ y) u)) ((fderiv ℝ C.φ y) v)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.isOpen_V`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (self : M.ChartMap), IsOpen self.V
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.pullback`

def；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} → M.ChartMap → SingularityLab.Geometry.LorentzMetric E
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (C : M.ChartMap) {y : E},
  y ∈ C.V →
    ∀ (z v w : E),
      (((fderiv ℝ C.pullback.g y) z) v) w =
        (((fderiv ℝ M.g (C.φ y)) ((fderiv ℝ C.φ y) z)) ((fderiv ℝ C.φ y) v)) ((fderiv ℝ C.φ y) w) +
            ((M.g (C.φ y)) (((fderiv ℝ (fderiv ℝ C.φ) y) z) v)) ((fderiv ℝ C.φ y) w) +
          ((M.g (C.φ y)) ((fderiv ℝ C.φ y) v)) (((fderiv ℝ (fderiv ℝ C.φ) y) z) w)
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.Γ_pullback`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E}, y ∈ C.V → C.pullback.Γ y = C.chris y
```

#### `SingularityLab.Geometry.LorentzMetric.ChartMap.Γ_pullback_apply`

theorem；模块 `SingularityLab.Geometry.ChartChange`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {C : M.ChartMap} {y : E},
  y ∈ C.V →
    ∀ (u v : E),
      (fderiv ℝ C.φ y) (((C.pullback.Γ y) u) v) =
        ((fderiv ℝ (fderiv ℝ C.φ) y) u) v + ((M.Γ (C.φ y)) ((fderiv ℝ C.φ y) u)) ((fderiv ℝ C.φ y) v)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.comp_affine`

theorem；模块 `SingularityLab.Geometry.Reparam`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {l : ℝ},
      l ≠ 0 →
        ∀ (m : ℝ),
          M.IsGeodesic (fun s => γ (l * s + m)) ((fun s => l * s + m) ⁻¹' I) ∧
            ∀ s ∈ (fun s => l * s + m) ⁻¹' I, deriv (fun s => γ (l * s + m)) s = l • deriv γ (l * s + m)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.exists_unit_reparam`

theorem；模块 `SingularityLab.Geometry.Reparam`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {t₀ : ℝ},
      t₀ ∈ I →
        ((M.g (γ t₀)) (deriv γ t₀)) (deriv γ t₀) < 0 →
          ∃ l,
            l ≠ 0 ∧
              M.IsGeodesic (fun s => γ (l * s)) ((fun s => l * s) ⁻¹' I) ∧
                ∀ s ∈ (fun s => l * s) ⁻¹' I,
                  ((M.g (γ (l * s))) (deriv (fun s => γ (l * s)) s)) (deriv (fun s => γ (l * s)) s) = -1
```

#### `SingularityLab.Geometry.LorentzMetric.isJacobiField_tangent`

theorem；模块 `SingularityLab.Geometry.ConjugateNull`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ : ℝ → E} {S : Set ℝ},
  IsOpen S →
    (∀ t ∈ S, HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t) →
      ∀ (a : ℝ), M.IsJacobiField γ (fun t => (t - a) • deriv γ t) S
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

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.add'`

theorem；模块 `SingularityLab.Geometry.ConjugateNull`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ J₁ J₂ : ℝ → E} {S : Set ℝ},
  IsOpen S →
    M.IsJacobiField γ J₁ S →
      M.IsJacobiField γ J₂ S → ∀ (c₁ c₂ : ℝ), M.IsJacobiField γ (fun t => c₁ • J₁ t + c₂ • J₂ t) S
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

#### `SingularityLab.Geometry.transition.eq_1`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X]
  (e e' : OpenPartialHomeomorph X E), SingularityLab.Geometry.transition e e' = e.symm.trans e'
```

#### `SingularityLab.Geometry.LorentzSpacetime.ctorIdx`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {inst_2 : FiniteDimensional ℝ E} →
        {X : Type u_4} →
          {inst_3 : TopologicalSpace X} →
            {inst_4 : T2Space X} →
              {inst_5 : SecondCountableTopology X} →
                {inst_6 : ChartedSpace E X} →
                  {inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                    {inst_8 : Fact (Module.finrank ℝ E = 4)} → SingularityLab.Geometry.LorentzSpacetime E X → ℕ
```

#### `SingularityLab.Geometry.minkowskiSpacetime`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  SingularityLab.Geometry.LorentzSpacetime SingularityLab.Geometry.Minkowski.E4 SingularityLab.Geometry.Minkowski.E4
```

#### `SingularityLab.Geometry.LorentzSpacetime.compat`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self : SingularityLab.Geometry.LorentzSpacetime E X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
  ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
    (self.metric e he).g y =
      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
        ((self.metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
        (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.of_eqOn`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M₁ M₂ : SingularityLab.Geometry.LorentzMetric E} {W : Set E},
  IsOpen W →
    Set.EqOn M₁.g M₂.g W →
      ∀ {γ : ℝ → E} {I : Set ℝ}, M₁.IsGeodesic γ I → (∀ t ∈ I, γ t ∈ W) → W ⊆ M₂.U → M₂.IsGeodesic γ I
```

#### `SingularityLab.Geometry.LorentzSpacetime.casesOn`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      {motive : SingularityLab.Geometry.LorentzSpacetime E X → Sort u} →
                        (t : SingularityLab.Geometry.LorentzSpacetime E X) →
                          ((metric :
                                (e : OpenPartialHomeomorph X E) →
                                  e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E) →
                              (domain :
                                  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target) →
                                (compat :
                                    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                      (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                        (metric e he).g y =
                                          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                                  (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E) →
                                    (timeField_timelike :
                                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                          ∀ y ∈ e.target,
                                            (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0) →
                                      (timeField_cont :
                                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                            ContinuousOn (timeField e he) e.target) →
                                        (timeField_compat :
                                            ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                              (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                              ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                                (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                                      (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
                                                    ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                                      (timeField e he y)) <
                                                  0) →
                                          motive
                                            { metric := metric, domain := domain, compat := compat,
                                              timeField := timeField, timeField_timelike := timeField_timelike,
                                              timeField_cont := timeField_cont,
                                              timeField_compat := timeField_compat }) →
                            motive t
```

#### `SingularityLab.Geometry.LorentzMetric.Γ_eq_of_eqOn`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M₁ M₂ : SingularityLab.Geometry.LorentzMetric E} {W : Set E},
  IsOpen W → Set.EqOn M₁.g M₂.g W → ∀ {x : E}, x ∈ W → M₁.Γ x = M₂.Γ x
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk`

other；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      (metric :
                          (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E) →
                        (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target) →
                          (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E)
                              (he' : e' ∈ atlas E X),
                              ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                (metric e he).g y =
                                  SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                    ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                    (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                            (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E) →
                              (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                  ∀ y ∈ e.target, (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0) →
                                (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                    ContinuousOn (timeField e he) e.target) →
                                  (∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                      (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                        (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                              (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
                                            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                              (timeField e he y)) <
                                          0) →
                                    SingularityLab.Geometry.LorentzSpacetime E X
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField_cont`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self : SingularityLab.Geometry.LorentzSpacetime E X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (self.timeField e he) e.target
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.mono`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I J : Set ℝ},
  M.IsGeodesic γ I → IsOpen J → IsPreconnected J → J.Nonempty → J ⊆ I → M.IsGeodesic γ J
```

#### `SingularityLab.Geometry.LorentzSpacetime`

other；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  (E : Type u_3) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        (X : Type u_4) →
          [inst_3 : TopologicalSpace X] →
            [T2Space X] →
              [SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [Fact (Module.finrank ℝ E = 4)] → Type (max u_3 u_4)
```

#### `SingularityLab.Geometry.LorentzSpacetime.riem_transition`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    ∀ (u v w : E),
      (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) ((S.metric e he).riem y u v w) =
        (S.metric e' he').riem (↑(SingularityLab.Geometry.transition e e') y)
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) u)
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) v)
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.noConfusionType`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_3} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        [inst_2 : FiniteDimensional ℝ E] →
          {X : Type u_4} →
            [inst_3 : TopologicalSpace X] →
              [inst_4 : T2Space X] →
                [inst_5 : SecondCountableTopology X] →
                  [inst_6 : ChartedSpace E X] →
                    [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                      [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                        SingularityLab.Geometry.LorentzSpacetime E X →
                          {E' : Type u_3} →
                            [inst' : NormedAddCommGroup E'] →
                              [inst'_1 : NormedSpace ℝ E'] →
                                [inst'_2 : FiniteDimensional ℝ E'] →
                                  {X' : Type u_4} →
                                    [inst'_3 : TopologicalSpace X'] →
                                      [inst'_4 : T2Space X'] →
                                        [inst'_5 : SecondCountableTopology X'] →
                                          [inst'_6 : ChartedSpace E' X'] →
                                            [inst'_7 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                              [inst'_8 : Fact (Module.finrank ℝ E' = 4)] →
                                                SingularityLab.Geometry.LorentzSpacetime E' X' → Sort u
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk.noConfusion`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {inst_2 : FiniteDimensional ℝ E} →
        {X : Type u_4} →
          {inst_3 : TopologicalSpace X} →
            {inst_4 : T2Space X} →
              {inst_5 : SecondCountableTopology X} →
                {inst_6 : ChartedSpace E X} →
                  {inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                    {inst_8 : Fact (Module.finrank ℝ E = 4)} →
                      {P : Sort u} →
                        {metric :
                            (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E} →
                          {domain :
                              ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target} →
                            {compat :
                                ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E)
                                  (he' : e' ∈ atlas E X),
                                  ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                    (metric e he).g y =
                                      SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                        ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                        (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)} →
                              {timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E} →
                                {timeField_timelike :
                                    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                      ∀ y ∈ e.target, (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0} →
                                  {timeField_cont :
                                      ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                        ContinuousOn (timeField e he) e.target} →
                                    {timeField_compat :
                                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                          (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                          ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                            (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                                  (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
                                                ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                                  (timeField e he y)) <
                                              0} →
                                      {metric' :
                                          (e : OpenPartialHomeomorph X E) →
                                            e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E} →
                                        {domain' :
                                            ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                              (metric' e he).U = e.target} →
                                          {compat' :
                                              ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                                (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                                ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                                  (metric' e he).g y =
                                                    SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                                      ((metric' e' he').g
                                                        (↑(SingularityLab.Geometry.transition e e') y))
                                                      (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)} →
                                            {timeField' : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E} →
                                              {timeField_timelike' :
                                                  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                                    ∀ y ∈ e.target,
                                                      (((metric' e he).g y) (timeField' e he y)) (timeField' e he y) <
                                                        0} →
                                                {timeField_cont' :
                                                    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                                      ContinuousOn (timeField' e he) e.target} →
                                                  {timeField_compat' :
                                                      ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                                        (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                                        ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                                          (((metric' e' he').g
                                                                  (↑(SingularityLab.Geometry.transition e e') y))
                                                                (timeField' e' he'
                                                                  (↑(SingularityLab.Geometry.transition e e') y)))
                                                              ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                                                (timeField' e he y)) <
                                                            0} →
                                                    { metric := metric, domain := domain, compat := compat,
                                                          timeField := timeField,
                                                          timeField_timelike := timeField_timelike,
                                                          timeField_cont := timeField_cont,
                                                          timeField_compat := timeField_compat } =
                                                        { metric := metric', domain := domain', compat := compat',
                                                          timeField := timeField',
                                                          timeField_timelike := timeField_timelike',
                                                          timeField_cont := timeField_cont',
                                                          timeField_compat := timeField_compat' } →
                                                      (metric ≍ metric' → timeField ≍ timeField' → P) → P
```

#### `SingularityLab.Geometry.LorentzSpacetime.transitionChart`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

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
                        {e e' : OpenPartialHomeomorph X E} →
                          e ∈ atlas E X → (he' : e' ∈ atlas E X) → (S.metric e' he').ChartMap
```

#### `SingularityLab.Geometry.LorentzSpacetime.transitionChart_pullback_g`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X),
  Set.EqOn (S.transitionChart he he').pullback.g (S.metric e he).g (SingularityLab.Geometry.transition e e').source
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      SingularityLab.Geometry.LorentzSpacetime E X →
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.noConfusion`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_3} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {inst_2 : FiniteDimensional ℝ E} →
          {X : Type u_4} →
            {inst_3 : TopologicalSpace X} →
              {inst_4 : T2Space X} →
                {inst_5 : SecondCountableTopology X} →
                  {inst_6 : ChartedSpace E X} →
                    {inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} →
                      {inst_8 : Fact (Module.finrank ℝ E = 4)} →
                        {t : SingularityLab.Geometry.LorentzSpacetime E X} →
                          {E' : Type u_3} →
                            {inst' : NormedAddCommGroup E'} →
                              {inst'_1 : NormedSpace ℝ E'} →
                                {inst'_2 : FiniteDimensional ℝ E'} →
                                  {X' : Type u_4} →
                                    {inst'_3 : TopologicalSpace X'} →
                                      {inst'_4 : T2Space X'} →
                                        {inst'_5 : SecondCountableTopology X'} →
                                          {inst'_6 : ChartedSpace E' X'} →
                                            {inst'_7 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                              {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                {t' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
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
                                                                        t ≍ t' →
                                                                          SingularityLab.Geometry.LorentzSpacetime.noConfusionType
                                                                            P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.metric.congr_simp`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self self_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  self = self_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (a : e ∈ atlas E X), self.metric e a = self_1.metric e_1 ⋯
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField_compat`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self : SingularityLab.Geometry.LorentzSpacetime E X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
  ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
    (((self.metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
          (self.timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
        ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (self.timeField e he y)) <
      0
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk.inj`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {X : Type u_4} {inst_3 : TopologicalSpace X} {inst_4 : T2Space X} {inst_5 : SecondCountableTopology X}
  {inst_6 : ChartedSpace E X} {inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))}
  {inst_8 : Fact (Module.finrank ℝ E = 4)}
  {metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E}
  {domain : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target}
  {compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)}
  {timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E}
  {timeField_timelike :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      ∀ y ∈ e.target, (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0}
  {timeField_cont : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (timeField e he) e.target}
  {timeField_compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
              (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (timeField e he y)) <
          0}
  {metric_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E}
  {domain_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric_1 e he).U = e.target}
  {compat_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric_1 e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric_1 e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)}
  {timeField_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E}
  {timeField_timelike_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      ∀ y ∈ e.target, (((metric_1 e he).g y) (timeField_1 e he y)) (timeField_1 e he y) < 0}
  {timeField_cont_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (timeField_1 e he) e.target}
  {timeField_compat_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (((metric_1 e' he').g (↑(SingularityLab.Geometry.transition e e') y))
              (timeField_1 e' he' (↑(SingularityLab.Geometry.transition e e') y)))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (timeField_1 e he y)) <
          0},
  { metric := metric, domain := domain, compat := compat, timeField := timeField,
        timeField_timelike := timeField_timelike, timeField_cont := timeField_cont,
        timeField_compat := timeField_compat } =
      { metric := metric_1, domain := domain_1, compat := compat_1, timeField := timeField_1,
        timeField_timelike := timeField_timelike_1, timeField_cont := timeField_cont_1,
        timeField_compat := timeField_compat_1 } →
    metric = metric_1 ∧ timeField = timeField_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.domain`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self : SingularityLab.Geometry.LorentzSpacetime E X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (self.metric e he).U = e.target
```

#### `SingularityLab.Geometry.transition`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] → OpenPartialHomeomorph X E → OpenPartialHomeomorph X E → OpenPartialHomeomorph E E
```

#### `SingularityLab.Geometry.transition_isInvertible`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ∀ {y : E},
        y ∈ (SingularityLab.Geometry.transition e e').source →
          (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y).IsInvertible
```

#### `SingularityLab.Geometry.transition_contDiffAt`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ∀ {y : E},
        y ∈ (SingularityLab.Geometry.transition e e').source →
          ContDiffAt ℝ (↑⊤) (↑(SingularityLab.Geometry.transition e e')) y
```

#### `SingularityLab.Geometry.instFactEqNatFinrankRealE4OfNat`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  Fact (Module.finrank ℝ SingularityLab.Geometry.Minkowski.E4 = 4)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk.injEq`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E)
  (domain : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target)
  (compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y))
  (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E)
  (timeField_timelike :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      ∀ y ∈ e.target, (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0)
  (timeField_cont : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (timeField e he) e.target)
  (timeField_compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
              (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (timeField e he y)) <
          0)
  (metric_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E)
  (domain_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric_1 e he).U = e.target)
  (compat_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric_1 e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric_1 e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y))
  (timeField_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E)
  (timeField_timelike_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      ∀ y ∈ e.target, (((metric_1 e he).g y) (timeField_1 e he y)) (timeField_1 e he y) < 0)
  (timeField_cont_1 : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (timeField_1 e he) e.target)
  (timeField_compat_1 :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (((metric_1 e' he').g (↑(SingularityLab.Geometry.transition e e') y))
              (timeField_1 e' he' (↑(SingularityLab.Geometry.transition e e') y)))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (timeField_1 e he y)) <
          0),
  ({ metric := metric, domain := domain, compat := compat, timeField := timeField,
        timeField_timelike := timeField_timelike, timeField_cont := timeField_cont,
        timeField_compat := timeField_compat } =
      { metric := metric_1, domain := domain_1, compat := compat_1, timeField := timeField_1,
        timeField_timelike := timeField_timelike_1, timeField_cont := timeField_cont_1,
        timeField_compat := timeField_compat_1 }) =
    (metric = metric_1 ∧ timeField = timeField_1)
```

#### `SingularityLab.Geometry.transition_contDiffOn`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ContDiffOn ℝ (↑⊤) (↑(SingularityLab.Geometry.transition e e')) (SingularityLab.Geometry.transition e e').source ∧
        ContDiffOn ℝ (↑⊤) (↑(SingularityLab.Geometry.transition e e').symm)
          (SingularityLab.Geometry.transition e e').target
```

#### `SingularityLab.Geometry.LorentzSpacetime.rec`

other；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      {motive : SingularityLab.Geometry.LorentzSpacetime E X → Sort u} →
                        ((metric :
                              (e : OpenPartialHomeomorph X E) →
                                e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E) →
                            (domain :
                                ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target) →
                              (compat :
                                  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                    (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                    ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                      (metric e he).g y =
                                        SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                          ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                          (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                                (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E) →
                                  (timeField_timelike :
                                      ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                        ∀ y ∈ e.target,
                                          (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0) →
                                    (timeField_cont :
                                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                          ContinuousOn (timeField e he) e.target) →
                                      (timeField_compat :
                                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                            (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                            ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                              (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                                    (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
                                                  ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                                    (timeField e he y)) <
                                                0) →
                                        motive
                                          { metric := metric, domain := domain, compat := compat,
                                            timeField := timeField, timeField_timelike := timeField_timelike,
                                            timeField_cont := timeField_cont, timeField_compat := timeField_compat }) →
                          (t : SingularityLab.Geometry.LorentzSpacetime E X) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.metric`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      SingularityLab.Geometry.LorentzSpacetime E X →
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E
```

#### `SingularityLab.Geometry.LorentzSpacetime.source_subset`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
  e' ∈ atlas E X → (SingularityLab.Geometry.transition e e').source ⊆ (S.metric e he).U
```

#### `SingularityLab.Geometry.LorentzSpacetime.recOn`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_3} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {X : Type u_4} →
          [inst_3 : TopologicalSpace X] →
            [inst_4 : T2Space X] →
              [inst_5 : SecondCountableTopology X] →
                [inst_6 : ChartedSpace E X] →
                  [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] →
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                      {motive : SingularityLab.Geometry.LorentzSpacetime E X → Sort u} →
                        (t : SingularityLab.Geometry.LorentzSpacetime E X) →
                          ((metric :
                                (e : OpenPartialHomeomorph X E) →
                                  e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E) →
                              (domain :
                                  ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target) →
                                (compat :
                                    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                      (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                        (metric e he).g y =
                                          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
                                            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)) →
                                  (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E) →
                                    (timeField_timelike :
                                        ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                          ∀ y ∈ e.target,
                                            (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0) →
                                      (timeField_cont :
                                          ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
                                            ContinuousOn (timeField e he) e.target) →
                                        (timeField_compat :
                                            ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
                                              (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
                                              ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
                                                (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
                                                      (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
                                                    ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y)
                                                      (timeField e he y)) <
                                                  0) →
                                          motive
                                            { metric := metric, domain := domain, compat := compat,
                                              timeField := timeField, timeField_timelike := timeField_timelike,
                                              timeField_cont := timeField_cont,
                                              timeField_compat := timeField_compat }) →
                            motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic`

def；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.of_local`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {J : Set ℝ},
  IsOpen J →
    IsPreconnected J → J.Nonempty → (∀ t ∈ J, ∃ c K, t ∈ K ∧ M.IsGeodesic c K ∧ Set.EqOn γ c K) → M.IsGeodesic γ J
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.chart`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {J : Set ℝ},
      IsOpen J →
        IsPreconnected J →
          J.Nonempty → J ⊆ I → (∀ s ∈ J, γ s ∈ e'.source) → (S.metric e' he').IsGeodesic (fun s => ↑e' (γ s)) J
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk.sizeOf_spec`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] [inst_9 : SizeOf E] [inst_10 : SizeOf X]
  (metric : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E)
  (domain : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target)
  (compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y))
  (timeField : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E)
  (timeField_timelike :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
      ∀ y ∈ e.target, (((metric e he).g y) (timeField e he y)) (timeField e he y) < 0)
  (timeField_cont : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), ContinuousOn (timeField e he) e.target)
  (timeField_compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
              (timeField e' he' (↑(SingularityLab.Geometry.transition e e') y)))
            ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) (timeField e he y)) <
          0),
  sizeOf
      { metric := metric, domain := domain, compat := compat, timeField := timeField,
        timeField_timelike := timeField_timelike, timeField_cont := timeField_cont,
        timeField_compat := timeField_compat } =
    1
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricci_transition`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {y : E},
  y ∈ (SingularityLab.Geometry.transition e e').source →
    ∀ (v w : E),
      (S.metric e he).ricci y v w =
        (S.metric e' he').ricci (↑(SingularityLab.Geometry.transition e e') y)
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) v)
          ((fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y) w)
```

#### `SingularityLab.Geometry.LorentzMetric.riem_eq_of_eqOn`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M₁ M₂ : SingularityLab.Geometry.LorentzMetric E} {W : Set E},
  IsOpen W → Set.EqOn M₁.g M₂.g W → ∀ {x : E}, x ∈ W → ∀ (u v w : E), M₁.riem x u v w = M₂.riem x u v w
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodesic_transition`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {c : ℝ → E} {J : Set ℝ},
  (S.metric e he).IsGeodesic c J →
    (∀ t ∈ J, c t ∈ (SingularityLab.Geometry.transition e e').source) →
      (S.metric e' he').IsGeodesic (fun t => ↑(SingularityLab.Geometry.transition e e') (c t)) J
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField_timelike`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self : SingularityLab.Geometry.LorentzSpacetime E X)
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X),
  ∀ y ∈ e.target, (((self.metric e he).g y) (self.timeField e he y)) (self.timeField e he y) < 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.transitionChart.congr_simp`

theorem；模块 `SingularityLab.Geometry.Spacetime`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e_1 : OpenPartialHomeomorph X E} (e_e : e = e_1)
  {e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X),
  S.transitionChart he he' = S.transitionChart ⋯ he'
```

#### `SingularityLab.Geometry.LorentzMetric.conjugate_of_index_neg_null`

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
                            (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ X t) →
                              (∀ t ∈ Set.Icc a b, ContinuousAt (M.covD γ X) t) →
                                X a = 0 → X b = 0 → M.indexGeom γ X a b < 0 → ∃ t ∈ Set.Ioc a b, M.IsConjugate γ S a t
```

#### `SingularityLab.MatrixODE.index_focal_nonneg`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {d : ℕ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {V V' : ℝ → Fin d → ℝ} {S : Set ℝ} {a b : ℝ},
  a ≤ b →
    Set.Icc a b ⊆ S →
      (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt A (P t) t) →
        (∀ t ∈ S, SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t) →
          (∀ t ∈ Set.Icc a b, ContinuousAt K t) →
            (∀ t ∈ Set.Icc a b,
                (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose =
                  SingularityLab.MatrixODE.expTensor (A t) (P t)) →
              (∀ t ∈ Set.Icc a b, (A t).det ≠ 0) →
                (∀ t ∈ Set.Icc a b, SingularityLab.MatrixODE.HasVDerivAt V (V' t) t) →
                  (∀ t ∈ Set.Icc a b, ContinuousAt V' t) →
                    V b = 0 →
                      0 ≤
                        SingularityLab.MatrixODE.indexForm K V V' a b +
                          (SingularityLab.MatrixODE.expTensor (A a) (P a)).mulVec (V a) ⬝ᵥ V a
```

#### `SingularityLab.Geometry.LorentzMetric.covD_add_tangent`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {γ X : ℝ → E} {t : ℝ} {f : ℝ → ℝ},
  HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t →
    DifferentiableAt ℝ f t →
      DifferentiableAt ℝ X t → M.covD γ (fun s => X s + f s • deriv γ s) t = M.covD γ X t + deriv f t • deriv γ t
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

#### `SingularityLab.Geometry.LorentzMetric.hasVDerivAt_comps_null`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    ∀ {t : ℝ},
      t ∈ S →
        DifferentiableAt ℝ X t → SingularityLab.MatrixODE.HasVDerivAt (M.comps γ e X) (M.comps γ e (M.covD γ X) t) t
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

#### `SingularityLab.Geometry.LorentzMetric.index_integrand_frame_null`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {γ l X : ℝ → E} {e : Fin d → ℝ → E} {S : Set ℝ},
  M.IsNullFrame γ l e S →
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ {t : ℝ},
        t ∈ S →
          ((M.g (γ t)) (deriv γ t)) (X t) = 0 →
            ((M.g (γ t)) (deriv γ t)) (M.covD γ X t) = 0 →
              M.indexIntegrandGeom γ X t =
                SingularityLab.MatrixODE.indexIntegrand (M.tidal γ e t) (M.comps γ e X t) (M.comps γ e (M.covD γ X) t)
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

#### `SingularityLab.Geometry.LorentzMetric.parseval_null`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {d : ℕ} {x k l : E} {f : Fin d → E},
  x ∈ M.U →
    ((M.g x) k) k = 0 →
      ((M.g x) l) l = 0 →
        ((M.g x) k) l = -1 →
          (∀ (i : Fin d), ((M.g x) k) (f i) = 0) →
            (∀ (i : Fin d), ((M.g x) l) (f i) = 0) →
              (∀ (i j : Fin d), ((M.g x) (f i)) (f j) = if i = j then 1 else 0) →
                Module.finrank ℝ E = d + 1 + 1 →
                  ∀ {Y Z : E},
                    ((M.g x) k) Y = 0 → ((M.g x) k) Z = 0 → ((M.g x) Y) Z = ∑ i, ((M.g x) (f i)) Y * ((M.g x) (f i)) Z
```

#### `SingularityLab.Geometry.LorentzMetric.indexGeom.eq_1`

theorem；模块 `SingularityLab.Geometry.IndexFormExtra`；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (γ X : ℝ → E) (a b : ℝ),
  M.indexGeom γ X a b = ∫ (t : ℝ) in a..b, M.indexIntegrandGeom γ X t
```

审计结论行：`SG-AUDIT PASS: 938 constants checked (645 public listed); every axiom closure ⊆ [propext, Classical.choice, Quot.sound]`
