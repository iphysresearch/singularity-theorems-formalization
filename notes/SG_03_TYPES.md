# SG-03 完整类型附录（自动生成自 `logs/sg03_run1/audit.log`）

SG-03 新增 18 个模块（出现 18 个）中共 618 个公开声明；类型为 Lean 实际打印。

未出现的模块：无。

## 模块 `SingularityLab.Geometry.CausalCurve`（96 项）

#### `SingularityLab.Geometry.PW`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → ((ℝ → X) → ℝ → ℝ → Prop) → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chron`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiffAt_one_continuousAt_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_3} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {f : ℝ → F} {x : ℝ},
  ContDiffAt ℝ 1 f x → ContinuousAt (deriv f) x
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.properTime_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → 0 < S.properTime c a b
```

#### `SingularityLab.Geometry.PW.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} {a a_1 : ℝ}
  (t : SingularityLab.Geometry.PW Q c a a_1),
  (∀ {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : Set.EqOn c σ (Set.Icc a b)), motive a b ⋯) →
    (∀ {a b d : ℝ} (a_2 : SingularityLab.Geometry.PW Q c a b) (a_3 : SingularityLab.Geometry.PW Q c b d),
        motive a d ⋯) →
      motive a a_1 t
```

#### `SingularityLab.Geometry.LorentzSpacetime.aeEq_restrict_uIoc_of_eqOn_Ioo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {f g : ℝ → ℝ} {a b : ℝ}, a ≤ b → Set.EqOn f g (Set.Ioo a b) → f =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] g
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.lt'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} (σ : ℝ → X) (a b : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → a < b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.continuousOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b → ContinuousOn c (Set.Icc a b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) {l : ℝ},
  0 < l → ∀ (m a b : ℝ), S.properTime (fun s => σ (l * s + m)) ((a - m) / l) ((b - m) / l) = S.properTime σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt_eqOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ c : ℝ → X} {a b : ℝ},
  Set.EqOn c σ (Set.Icc a b) → Set.EqOn (S.ptInt c) (S.ptInt σ) (Set.Ioo a b)
```

#### `SingularityLab.Geometry.PW.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop},
  (∀ {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : Set.EqOn c σ (Set.Icc a b)), motive a b ⋯) →
    (∀ {a b d : ℝ} (a_1 : SingularityLab.Geometry.PW Q c a b) (a_2 : SingularityLab.Geometry.PW Q c b d),
        motive a b a_1 → motive b d a_2 → motive a d ⋯) →
      ∀ {a a_1 : ℝ} (t : SingularityLab.Geometry.PW Q c a a_1), motive a a_1 t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ τ : ℝ → X} {t : ℝ}, σ =ᶠ[nhds t] τ → S.ptInt σ t = S.ptInt τ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b l m : ℝ},
  0 < l → S.IsTimelikeCurve c a b → S.IsTimelikeCurve (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzSpacetime.vel_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (σ : ℝ → X) (l m t : ℝ),
  SingularityLab.Geometry.vel (fun s => σ (l * s + m)) t = l • SingularityLab.Geometry.vel σ (l * t + m)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.glue`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c₁ c₂ : ℝ → X} {a b d : ℝ},
  S.IsTimelikeCurve c₁ a b →
    S.IsTimelikeCurve c₂ b d → c₁ b = c₂ b → S.IsTimelikeCurve (fun t => if t ≤ b then c₁ t else c₂ t) a d
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            {K : X → E → Prop} →
              {σ : ℝ → X} →
                {a b : ℝ} →
                  {motive : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → Sort u} →
                    ((lt : a < b) →
                        (c1 : ∀ t ∈ Set.Icc a b, SingularityLab.Geometry.LorentzSpacetime.C1At σ t) →
                          (cone : ∀ t ∈ Set.Icc a b, K (σ t) (SingularityLab.Geometry.vel σ t)) → motive ⋯) →
                      (t : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chron.caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X}, S.Chron x y → S.Caus x y
```

#### `SingularityLab.Geometry.PW.below.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop}
  {motive_1 : {a a_1 : ℝ} → (t : SingularityLab.Geometry.PW Q c a a_1) → SingularityLab.Geometry.PW.below t → Prop}
  {a a_1 : ℝ} {t : SingularityLab.Geometry.PW Q c a a_1} (t_1 : SingularityLab.Geometry.PW.below t),
  (∀ {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : Set.EqOn c σ (Set.Icc a b)), motive_1 ⋯ ⋯) →
    (∀ {a b d : ℝ} (a_2 : SingularityLab.Geometry.PW Q c a b) (a_3 : SingularityLab.Geometry.PW Q c b d)
        (ih : SingularityLab.Geometry.PW.below a_2) (a_ih : motive a b a_2)
        (ih_1 : SingularityLab.Geometry.PW.below a_3) (a_ih_1 : motive b d a_3), motive_1 ⋯ ⋯) →
      motive_1 t t_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c c' : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → Set.EqOn c c' (Set.Icc a b) → S.IsTimelikeCurve c' a b
```

#### `SingularityLab.Geometry.PW.glue`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {a b d : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) →
    ∀ {c₁ c₂ : ℝ → X},
      SingularityLab.Geometry.PW Q c₁ a b →
        SingularityLab.Geometry.PW Q c₂ b d →
          c₁ b = c₂ b → SingularityLab.Geometry.PW Q (fun t => if t ≤ b then c₁ t else c₂ t) a d
```

#### `SingularityLab.Geometry.PW.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b l m : ℝ},
  0 < l →
    (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → Q (fun t => σ (l * t + m)) ((a - m) / l) ((b - m) / l)) →
      SingularityLab.Geometry.PW Q c a b →
        SingularityLab.Geometry.PW Q (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzSpacetime.TCone.smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E} {l : ℝ}, 0 < l → S.TCone x v → S.TCone x (l • v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.glue`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c₁ c₂ : ℝ → X} {a b d : ℝ},
  S.IsCausalCurve c₁ a b →
    S.IsCausalCurve c₂ b d → c₁ b = c₂ b → S.IsCausalCurve (fun t => if t ≤ b then c₁ t else c₂ t) a d
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  a < b →
    (∀ t ∈ Set.Icc a b, SingularityLab.Geometry.LorentzSpacetime.C1At σ t) →
      (∀ t ∈ Set.Icc a b, K (σ t) (SingularityLab.Geometry.vel σ t)) →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.pw_intervalIntegrable_ptInt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {c : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c a b →
    IntervalIntegrable (S.ptInt c) MeasureTheory.volume a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b l m : ℝ},
  0 < l → S.IsCausalCurve c a b → S.IsCausalCurve (fun t => c (l * t + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {l m t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ (l * t + m) →
    SingularityLab.Geometry.LorentzSpacetime.C1At (fun s => σ (l * s + m)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → ∀ (m : ℝ), S.IsTimelikeCurve (fun t => c (t + m)) (a - m) (b - m)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop},
  (∀ (x : X) (v : E) (l : ℝ), 0 < l → K x v → K x (l • v)) →
    ∀ {σ : ℝ → X} {a b l m : ℝ},
      0 < l →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
          SingularityLab.Geometry.LorentzSpacetime.IsPiece K (fun t => σ (l * t + m)) ((a - m) / l) ((b - m) / l)
```

#### `SingularityLab.Geometry.LorentzSpacetime.c1At_of_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  ContinuousAt σ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        σ t ∈ e.source → ContDiffAt ℝ 1 (fun s => ↑e (σ s)) t → SingularityLab.Geometry.LorentzSpacetime.C1At σ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.cone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    ∀ t ∈ Set.Icc a b, K (σ t) (SingularityLab.Geometry.vel σ t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt_comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) {l : ℝ},
  0 < l → ∀ (m t : ℝ), S.ptInt (fun s => σ (l * s + m)) t = l * S.ptInt σ (l * t + m)
```

#### `SingularityLab.Geometry.PW.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} {a a_1 : ℝ}
  (t : SingularityLab.Geometry.PW Q c a a_1),
  (∀ {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : Set.EqOn c σ (Set.Icc a b)), motive a b ⋯) →
    (∀ {a b d : ℝ} (a_2 : SingularityLab.Geometry.PW Q c a b) (a_3 : SingularityLab.Geometry.PW Q c b d),
        motive a b a_2 → motive b d a_3 → motive a d ⋯) →
      motive a a_1 t
```

#### `SingularityLab.Geometry.PW.piece`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ} (σ : ℝ → X),
  Q σ a b → Set.EqOn c σ (Set.Icc a b) → SingularityLab.Geometry.PW Q c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.Caus.refl`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (x : X), S.Caus x x
```

#### `SingularityLab.Geometry.PW.exists_piece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) →
    SingularityLab.Geometry.PW Q c a b →
      ∀ t ∈ Set.Icc a b,
        ∃ σ a' b', Q σ a' b' ∧ Set.EqOn c σ (Set.Icc a' b') ∧ t ∈ Set.Icc a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.pw_properTime_add`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {c : ℝ → X} {a b d : ℝ},
  SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c a b →
    SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c b d →
      S.properTime c a d = S.properTime c a b + S.properTime c b d
```

#### `SingularityLab.Geometry.LorentzSpacetime.vel_comp_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (σ : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.vel (fun s => σ (-s)) t = -SingularityLab.Geometry.vel σ (-t)
```

#### `SingularityLab.Geometry.PW.lt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) → SingularityLab.Geometry.PW Q c a b → a < b
```

#### `SingularityLab.Geometry.PW.below.trans`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} {a b d : ℝ}
  (a_1 : SingularityLab.Geometry.PW Q c a b) (a_2 : SingularityLab.Geometry.PW Q c b d),
  SingularityLab.Geometry.PW.below a_1 →
    motive a b a_1 → SingularityLab.Geometry.PW.below a_2 → motive b d a_2 → SingularityLab.Geometry.PW.below ⋯
```

#### `SingularityLab.Geometry.PW.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q Q' : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → Q' σ a b) →
    SingularityLab.Geometry.PW Q c a b → SingularityLab.Geometry.PW Q' c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b → ∀ (m : ℝ), S.IsCausalCurve (fun t => c (t + m)) (a - m) (b - m)
```

#### `SingularityLab.Geometry.PW.continuousOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) →
    (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → ContinuousOn σ (Set.Icc a b)) →
      SingularityLab.Geometry.PW Q c a b → ContinuousOn c (Set.Icc a b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.curveDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ t → SingularityLab.Geometry.CurveDiffAt σ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (t : ℝ), 0 ≤ S.ptInt σ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.TCone.cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E}, S.TCone x v → S.CCone x v
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.continuousOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → ContinuousOn σ (Set.Icc a b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.concat`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c₁ c₂ : ℝ → X} {a b a' b' : ℝ},
  S.IsCausalCurve c₁ a b →
    S.IsCausalCurve c₂ a' b' →
      c₁ b = c₂ a' →
        ∃ c,
          S.IsCausalCurve c a (b + (b' - a')) ∧
            c a = c₁ a ∧
              c (b + (b' - a')) = c₂ b' ∧
                Set.EqOn c c₁ (Set.Icc a b) ∧ ∀ t ∈ Set.Icc b (b + (b' - a')), c t = c₂ (t + (a' - b))
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_eq_ptInt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (a b : ℝ),
  S.properTime σ a b = ∫ (t : ℝ) in a..b, S.ptInt σ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.CCone`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            {K : X → E → Prop} →
              {σ : ℝ → X} →
                {a b : ℝ} →
                  {motive : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → Sort u} →
                    (t : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b) →
                      ((lt : a < b) →
                          (c1 : ∀ t ∈ Set.Icc a b, SingularityLab.Geometry.LorentzSpacetime.C1At σ t) →
                            (cone : ∀ t ∈ Set.Icc a b, K (σ t) (SingularityLab.Geometry.vel σ t)) → motive ⋯) →
                        motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    ∀ t ∈ Set.Icc a b, SingularityLab.Geometry.LorentzSpacetime.C1At σ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.TCone.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X) (v : E),
  S.TCone x v = ((((S.met x).g (↑(chartAt E x) x)) v) v < 0 ∧ S.IsFutureVec x v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureVec_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E} {l : ℝ},
  0 < l → S.IsFutureVec x v → S.IsFutureVec x (l • v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c c' : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b → Set.EqOn c c' (Set.Icc a b) → S.IsCausalCurve c' a b
```

#### `SingularityLab.Geometry.PW.below.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop}
  {motive_1 : {a a_1 : ℝ} → (t : SingularityLab.Geometry.PW Q c a a_1) → SingularityLab.Geometry.PW.below t → Prop},
  (∀ {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b) (heq : Set.EqOn c σ (Set.Icc a b)), motive_1 ⋯ ⋯) →
    (∀ {a b d : ℝ} (a_1 : SingularityLab.Geometry.PW Q c a b) (a_2 : SingularityLab.Geometry.PW Q c b d)
        (ih : SingularityLab.Geometry.PW.below a_1) (a_ih : motive a b a_1)
        (ih_1 : SingularityLab.Geometry.PW.below a_2) (a_ih_1 : motive b d a_2),
        motive_1 a_1 ih → motive_1 a_2 ih_1 → motive_1 ⋯ ⋯) →
      ∀ {a a_1 : ℝ} {t : SingularityLab.Geometry.PW Q c a a_1} (t_1 : SingularityLab.Geometry.PW.below t),
        motive_1 t t_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.CCone.smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E} {l : ℝ}, 0 < l → S.CCone x v → S.CCone x (l • v)
```

#### `SingularityLab.Geometry.PW.le`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) → SingularityLab.Geometry.PW Q c a b → a ≤ b
```

#### `SingularityLab.Geometry.LorentzSpacetime.pw_properTime_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {c : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c a b → 0 ≤ S.properTime c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.TCone`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.PW.brecOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} {a a_1 : ℝ}
  (t : SingularityLab.Geometry.PW Q c a a_1),
  (∀ (a a_2 : ℝ) (t : SingularityLab.Geometry.PW Q c a a_2), SingularityLab.Geometry.PW.below t → motive a a_2 t) →
    motive a a_1 t
```

#### `SingularityLab.Geometry.PW.below`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} →
  {Q : (ℝ → X) → ℝ → ℝ → Prop} →
    {c : ℝ → X} →
      {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} →
        {a a_1 : ℝ} → SingularityLab.Geometry.PW Q c a a_1 → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.lt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ}, S.IsCausalCurve c a b → a < b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t : ℝ},
  S.IsTimelikeCurve c a b → a ≤ s → s < t → t ≤ b → S.IsTimelikeCurve c s t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.causal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → S.IsCausalCurve c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.continuousOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → ContinuousOn c (Set.Icc a b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt_comp_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (t : ℝ), S.ptInt (fun s => σ (-s)) t = S.ptInt σ (-t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.Caus.trans`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X}, S.Caus x y → S.Caus y z → S.Caus x z
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → ℝ → ℝ
```

#### `SingularityLab.Geometry.PW.restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b s t : ℝ), Q σ a b → a ≤ s → s < t → t ≤ b → Q σ s t) →
    SingularityLab.Geometry.PW Q c a b → ∀ {s t : ℝ}, a ≤ s → s < t → t ≤ b → SingularityLab.Geometry.PW Q c s t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b → a ≤ s → s < t → t ≤ b → S.IsCausalCurve c s t
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (m a b : ℝ),
  S.properTime (fun s => σ (s + m)) (a - m) (b - m) = S.properTime σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.lt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ}, S.IsTimelikeCurve c a b → a < b
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (X → E → Prop) → (ℝ → X) → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.TCone.ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E}, S.TCone x v → v ≠ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ t →
    ∀ {e : OpenPartialHomeomorph X E}, e ∈ atlas E X → σ t ∈ e.source → ContDiffAt ℝ 1 (fun s => ↑e (σ s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} {σ : ℝ → X} {a b s t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    a ≤ s → s < t → t ≤ b → SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ s t
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c c' : ℝ → X} {a b : ℝ},
  a ≤ b → Set.EqOn c c' (Set.Icc a b) → S.properTime c a b = S.properTime c' a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.restrict'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} (σ : ℝ → X) (a b s t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    a ≤ s → s < t → t ≤ b → SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ s t
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_comp_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (a b : ℝ),
  S.properTime (fun s => σ (-s)) (-b) (-a) = S.properTime σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.continuousOn_ptInt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → ContinuousOn (S.ptInt σ) (Set.Icc a b)
```

#### `SingularityLab.Geometry.PW.below.piece`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X}
  {motive : (a a_1 : ℝ) → SingularityLab.Geometry.PW Q c a a_1 → Prop} {a b : ℝ} (σ : ℝ → X) (hσ : Q σ a b)
  (heq : Set.EqOn c σ (Set.Icc a b)), SingularityLab.Geometry.PW.below ⋯
```

#### `SingularityLab.Geometry.LorentzSpacetime.ptInt.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (t : ℝ),
  S.ptInt σ t = √(-S.gA σ (SingularityLab.Geometry.vel σ) (SingularityLab.Geometry.vel σ) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K K' : X → E → Prop},
  (∀ (x : X) (v : E), K x v → K' x v) →
    ∀ {σ : ℝ → X} {a b : ℝ},
      SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece K' σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.continuousAt_gA_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ t →
    ContinuousAt (fun s => S.gA σ (SingularityLab.Geometry.vel σ) (SingularityLab.Geometry.vel σ) s) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.Caus`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.concat`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c₁ c₂ : ℝ → X} {a b a' b' : ℝ},
  S.IsTimelikeCurve c₁ a b →
    S.IsTimelikeCurve c₂ a' b' →
      c₁ b = c₂ a' →
        ∃ c,
          S.IsTimelikeCurve c a (b + (b' - a')) ∧
            c a = c₁ a ∧
              c (b + (b' - a')) = c₂ b' ∧
                Set.EqOn c c₁ (Set.Icc a b) ∧ ∀ t ∈ Set.Icc b (b + (b' - a')), c t = c₂ (t + (a' - b))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] →
          [inst_3 : ChartedSpace E X] →
            {K : X → E → Prop} →
              {σ : ℝ → X} →
                {a b : ℝ} →
                  {motive : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → Sort u} →
                    (t : SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b) →
                      ((lt : a < b) →
                          (c1 : ∀ t ∈ Set.Icc a b, SingularityLab.Geometry.LorentzSpacetime.C1At σ t) →
                            (cone : ∀ t ∈ Set.Icc a b, K (σ t) (SingularityLab.Geometry.vel σ t)) → motive ⋯) →
                        motive t
```

#### `SingularityLab.Geometry.PW.trans`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} {Q : (ℝ → X) → ℝ → ℝ → Prop} {c : ℝ → X} {a b d : ℝ},
  SingularityLab.Geometry.PW Q c a b → SingularityLab.Geometry.PW Q c b d → SingularityLab.Geometry.PW Q c a d
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chron.trans`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X}, S.Chron x y → S.Chron y z → S.Chron x z
```

#### `SingularityLab.Geometry.PW.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [TopologicalSpace X] {Q : (ℝ → X) → ℝ → ℝ → Prop} {c c' : ℝ → X} {a b : ℝ},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → a < b) →
    SingularityLab.Geometry.PW Q c a b → Set.EqOn c c' (Set.Icc a b) → SingularityLab.Geometry.PW Q c' a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.eventually`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ t →
    ∀ᶠ (s : ℝ) in nhds t, SingularityLab.Geometry.LorentzSpacetime.C1At σ s
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.lt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b → a < b
```

## 模块 `SingularityLab.Geometry.ChartCausal`（38 项）

#### `SingularityLab.Geometry.LorentzSpacetime.rev_isFutureVec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E}, S.rev.IsFutureVec x v ↔ S.IsFutureVec x (-v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_gA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.rev.gA = S.gA
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_end_nbhd`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∃ V ∈ nhds (c b),
          ∀ y ∈ V, ∃ c', S.IsTimelikeCurve c' a b ∧ c' a = c a ∧ c' b = y ∧ S.properTime c a b - η < S.properTime c' a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousOn_g_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
  ContinuousOn (S.metric e he).g e.target
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_start_nbhd`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∃ U ∈ nhds (c a),
          ∀ x ∈ U, ∃ c', S.IsTimelikeCurve c' a b ∧ c' a = x ∧ c' b = c b ∧ S.properTime c a b - η < S.properTime c' a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_open_len`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∃ U ∈ nhds (c a),
          ∃ V ∈ nhds (c b),
            ∀ x ∈ U,
              ∀ y ∈ V,
                ∃ c' a' b',
                  S.IsTimelikeCurve c' a' b' ∧ c' a' = x ∧ c' b' = y ∧ S.properTime c a b - η < S.properTime c' a' b'
```

#### `SingularityLab.Geometry.LorentzSpacetime.tendsto_properTime_left`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ : ℝ → X} {b₀ b : ℝ},
  b₀ < b →
    ∀ (K : X → E → Prop),
      SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ b₀ b →
        Filter.Tendsto (fun t => S.properTime σ t b) (nhdsWithin b (Set.Iio b)) (nhds 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_chronFuture`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), IsOpen {y | S.Chron x y}
```

#### `SingularityLab.Geometry.LorentzSpacetime.cCone_vel_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt σ t →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
      σ t ∈ e.source →
        (S.CCone (σ t) (SingularityLab.Geometry.vel σ t) ↔ S.ChartC e he (↑e (σ t)) (deriv (fun s => ↑e (σ s)) t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.of_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.rev.IsCausalCurve c a b → S.IsCausalCurve (fun t => c (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x y : X}, S.rev.Caus x y ↔ S.Caus y x
```

#### `SingularityLab.Geometry.LorentzSpacetime.cCone_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X},
  x ∈ e.source → ∀ {v : E}, S.CCone x v ↔ S.ChartC e he (↑e x) ((SingularityLab.Geometry.trD (chartAt E x) e x) v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.PW.reverse`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {Q Q' : (ℝ → X) → ℝ → ℝ → Prop},
  (∀ (σ : ℝ → X) (a b : ℝ), Q σ a b → Q' (fun t => σ (-t)) (-b) (-a)) →
    ∀ {c : ℝ → X} {a b : ℝ},
      SingularityLab.Geometry.PW Q c a b → SingularityLab.Geometry.PW Q' (fun t => c (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CCone.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X) (v : E),
  S.CCone x v = (v ≠ 0 ∧ (((S.met x).g (↑(chartAt E x) x)) v) v ≤ 0 ∧ S.IsFutureVec x v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.tCone_vel_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt σ t →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
      σ t ∈ e.source →
        (S.TCone (σ t) (SingularityLab.Geometry.vel σ t) ↔ S.ChartT e he (↑e (σ t)) (deriv (fun s => ↑e (σ s)) t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_met`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), S.rev.met x = S.met x
```

#### `SingularityLab.Geometry.LorentzSpacetime.tCone_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X},
  x ∈ e.source → ∀ {v : E}, S.TCone x v ↔ S.ChartT e he (↑e x) ((SingularityLab.Geometry.trD (chartAt E x) e x) v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E}, S.rev.CCone x v ↔ S.CCone x (-v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.rev.rev = S
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartT.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u : E),
  S.ChartT e he y u = ((((S.metric e he).g y) u) u < 0 ∧ (((S.metric e he).g y) (S.timeField e he y)) u < 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mk.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (metric metric_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → SingularityLab.Geometry.LorentzMetric E)
  (e_metric : metric = metric_1)
  (domain : ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X), (metric e he).U = e.target)
  (compat :
    ∀ (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (e' : OpenPartialHomeomorph X E) (he' : e' ∈ atlas E X),
      ∀ y ∈ (SingularityLab.Geometry.transition e e').source,
        (metric e he).g y =
          SingularityLab.Geometry.LorentzMetric.ChartMap.pullForm
            ((metric e' he').g (↑(SingularityLab.Geometry.transition e e') y))
            (fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) y))
  (timeField timeField_1 : (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E)
  (e_timeField : timeField = timeField_1)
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
  { metric := metric, domain := domain, compat := compat, timeField := timeField,
      timeField_timelike := timeField_timelike, timeField_cont := timeField_cont,
      timeField_compat := timeField_compat } =
    { metric := metric_1, domain := ⋯, compat := ⋯, timeField := timeField_1, timeField_timelike := ⋯,
      timeField_cont := ⋯, timeField_compat := ⋯ }
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_chartT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
  IsOpen {q | q.1 ∈ e.target ∧ S.ChartT e he q.1 q.2}
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.of_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.rev.IsTimelikeCurve c a b → S.IsTimelikeCurve (fun t => c (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPiece_chartLine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ},
  a < b →
    ∀ {y₀ u : E},
      (∀ t ∈ Set.Icc a b, y₀ + (t - a) • u ∈ e.target) →
        (∀ t ∈ Set.Icc a b, S.ChartT e he (y₀ + (t - a) • u) u) →
          SingularityLab.Geometry.LorentzSpacetime.IsPiece S.TCone (fun t => ↑e.symm (y₀ + (t - a) • u)) a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_open`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x y : X},
  S.Chron x y → ∃ U ∈ nhds x, ∃ V ∈ nhds y, ∀ x' ∈ U, ∀ y' ∈ V, S.Chron x' y'
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartC`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.trD_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt σ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        σ t ∈ e.source →
          (SingularityLab.Geometry.trD (chartAt E (σ t)) e (σ t)) (SingularityLab.Geometry.vel σ t) =
            deriv (fun s => ↑e (σ s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.reverse`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K K' : X → E → Prop},
  (∀ (x : X) (v : E), K x v → K' x (-v)) →
    ∀ {σ : ℝ → X} {a b : ℝ},
      SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece K' (fun t => σ (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.reverse`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b → S.rev.IsCausalCurve (fun t => c (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartT`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  S.rev =
    { metric := S.metric, domain := ⋯, compat := ⋯, timeField := fun e he y => -S.timeField e he y,
      timeField_timelike := ⋯, timeField_cont := ⋯, timeField_compat := ⋯ }
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x y : X}, S.rev.Chron x y ↔ S.Chron y x
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → SingularityLab.Geometry.LorentzSpacetime E X
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_properTime`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.rev.properTime = S.properTime
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_tCone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E}, S.rev.TCone x v ↔ S.TCone x (-v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.C1At.comp_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {σ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.C1At σ (-t) →
    SingularityLab.Geometry.LorentzSpacetime.C1At (fun s => σ (-s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.reverse`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b → S.rev.IsTimelikeCurve (fun t => c (-t)) (-b) (-a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_chronPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (y : X), IsOpen {x | S.Chron x y}
```

## 模块 `SingularityLab.Geometry.CausalBridge`（14 项）

#### `SingularityLab.Geometry.LorentzSpacetime.glueN.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} (τ : ℕ → ℝ) (σ : ℕ → ℝ → X), SingularityLab.Geometry.LorentzSpacetime.glueN τ σ 0 = σ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.isTimelikeCurve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      a < b →
        Set.Icc a b ⊆ I → (∀ t ∈ Set.Icc a b, S.TCone (γ t) (SingularityLab.Geometry.vel γ t)) → S.IsTimelikeCurve γ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.glueN.match_1`

def；公理 []

```lean
  (motive : ℕ → Sort u_1) → (x : ℕ) → (Unit → motive 0) → ((m : ℕ) → motive m.succ) → motive x
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPiece_of_futureTimelikeOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ : ℝ → X} {a b : ℝ},
  a < b →
    S.IsFutureTimelikeOn σ a b →
      (∀ t ∈ Set.Icc a b, ContinuousAt σ t ∧ ContDiffAt ℝ 1 (fun t' => ↑(chartAt E (σ t)) (σ t')) t) →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece S.TCone σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.c1At`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {t : ℝ}, t ∈ I → SingularityLab.Geometry.LorentzSpacetime.C1At γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.glueN`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → (ℕ → ℝ) → (ℕ → ℝ → X) → ℕ → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.glueN.eq_2`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} (τ : ℕ → ℝ) (σ : ℕ → ℝ → X) (m : ℕ),
  SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m.succ = fun t =>
    if t ≤ τ m then SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m t else σ m t
```

#### `SingularityLab.Geometry.LorentzSpacetime.glueN.eq_def`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} (τ : ℕ → ℝ) (σ : ℕ → ℝ → X) (x : ℕ),
  SingularityLab.Geometry.LorentzSpacetime.glueN τ σ x =
    match (motive := ℕ → ℝ → X) x with
    | 0 => σ 0
    | m.succ => fun t => if t ≤ τ m then SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m t else σ m t
```

#### `SingularityLab.Geometry.LorentzSpacetime.glueN_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {n : ℕ} {τ : ℕ → ℝ} {σ : ℕ → ℝ → X},
  (∀ k < n, τ k ≤ τ (k + 1)) →
    (∀ k < n, τ k < τ (k + 1) → SingularityLab.Geometry.LorentzSpacetime.IsPiece K (σ k) (τ k) (τ (k + 1))) →
      (∀ (k : ℕ), k + 1 < n → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) →
        ∀ (m : ℕ),
          1 ≤ m →
            m ≤ n →
              τ 0 ≤ τ m ∧
                (τ 0 < τ m →
                    SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K)
                      (SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m) (τ 0) (τ m)) ∧
                  SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m (τ 0) = σ 0 (τ 0) ∧
                    SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m (τ m) = σ (m - 1) (τ m) ∧
                      S.properTime (SingularityLab.Geometry.LorentzSpacetime.glueN τ σ m) (τ 0) (τ m) =
                        ∑ k ∈ Finset.range m, S.properTime (σ k) (τ k) (τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_longer_curve_of_conjugate`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b t₀ t₁ : ℝ},
      Set.Icc a b ⊆ I →
        a ≤ t₀ →
          t₁ < b →
            S.IsConjugateAlong γ I t₀ t₁ →
              (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                (∀ t ∈ Set.Icc a b, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
                  ∃ c, S.IsTimelikeCurve c a b ∧ c a = γ a ∧ c b = γ b ∧ S.properTime γ a b < S.properTime c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.isPiece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {K : X → E → Prop} {a b : ℝ},
      a < b →
        Set.Icc a b ⊆ I →
          (∀ t ∈ Set.Icc a b, K (γ t) (SingularityLab.Geometry.vel γ t)) →
            SingularityLab.Geometry.LorentzSpacetime.IsPiece K γ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.isCausalCurve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      a < b →
        Set.Icc a b ⊆ I → (∀ t ∈ Set.Icc a b, S.CCone (γ t) (SingularityLab.Geometry.vel γ t)) → S.IsCausalCurve γ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_of_conjugate_null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b t₀ t₁ : ℝ},
      Set.Icc a b ⊆ I →
        a ≤ t₀ →
          t₁ < b →
            S.IsConjugateAlong γ I t₀ t₁ →
              S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0 →
                SingularityLab.Geometry.vel γ t₀ ≠ 0 →
                  (∀ t ∈ Set.Icc a b, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) → S.Chron (γ a) (γ b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.intervalIntegrable_ptInt_of`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {K : X → E → Prop} {c : ℝ → X} {a b : ℝ},
  a ≤ b →
    (a < b → SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c a b) →
      IntervalIntegrable (S.ptInt c) MeasureTheory.volume a b
```

## 模块 `SingularityLab.Geometry.LocalNormal`（43 项）

#### `SingularityLab.Geometry.LorentzMetric.flowDom_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  (1, x, w) ∈ M.flowDom → ∀ {s : ℝ}, s ∈ Set.Icc 0 1 → (1, x, s • w) ∈ M.flowDom
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} →
            {motive : M.UNData x₀ → Sort u} →
              (t : M.UNData x₀) →
                ((ρ : ℝ) →
                    (ρ_pos : 0 < ρ) →
                      (r : ℝ) →
                        (r_pos : 0 < r) →
                          (r_le : r ≤ ρ) →
                            (dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom) →
                              (inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)) →
                                (dinj :
                                    ∀ x ∈ Metric.ball x₀ ρ,
                                      ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) →
                                  (Φ : E → E → E) →
                                    (Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ) →
                                      (exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y) →
                                        (smooth :
                                            ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2)
                                              (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)) →
                                          motive
                                            { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom,
                                              inj := inj, dinj := dinj, Φ := Φ, Φ_mem := Φ_mem, exp_Φ := exp_Φ,
                                              smooth := smooth }) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.exists_UNData`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E}, x₀ ∈ M.U → Nonempty (M.UNData x₀)
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} →
            {motive : M.UNData x₀ → Sort u} →
              ((ρ : ℝ) →
                  (ρ_pos : 0 < ρ) →
                    (r : ℝ) →
                      (r_pos : 0 < r) →
                        (r_le : r ≤ ρ) →
                          (dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom) →
                            (inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)) →
                              (dinj :
                                  ∀ x ∈ Metric.ball x₀ ρ,
                                    ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) →
                                (Φ : E → E → E) →
                                  (Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ) →
                                    (exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y) →
                                      (smooth :
                                          ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2)
                                            (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)) →
                                        motive
                                          { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom,
                                            inj := inj, dinj := dinj, Φ := Φ, Φ_mem := Φ_mem, exp_Φ := exp_Φ,
                                            smooth := smooth }) →
                (t : M.UNData x₀) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_expC_zero_pair.match_1_1`

def；公理 []

```lean
  ∀ {E : Type u_1} (motive : E × E → Prop) (x : E × E), (∀ (ξ η : E), motive (ξ, η)) → motive x
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.smooth`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ContDiffOn ℝ (↑⊤) (fun q => self.Φ q.1 q.2) (Metric.ball x₀ self.r ×ˢ Metric.ball x₀ self.r)
```

#### `SingularityLab.Geometry.LorentzMetric.UNData`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → Type u_1
```

#### `SingularityLab.Geometry.LorentzMetric.gaussVar.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 →
    ∀ (x x_1 : E),
      x = x_1 →
        ∀ (w w_1 : E),
          w = w_1 →
            ∀ (u u_1 : E), u = u_1 → ∀ (q q_1 : ℝ × ℝ), q = q_1 → M.gaussVar x w u q = M_1.gaussVar x_1 w_1 u_1 q_1
```

#### `SingularityLab.Geometry.LorentzMetric.radial_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  x ∈ M.U → ∀ {r : ℝ}, r ∈ (M.maxG (x, w)).2 → (fun s => M.expC x (s • w)) =ᶠ[nhds r] (M.maxG (x, w)).1
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.Φ`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} → {x₀ : E} → M.UNData x₀ → E → E → E
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_expC_pair_inr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {q : E × E},
  (1, q) ∈ M.flowDom → ∀ (η : E), (fderiv ℝ (fun q => M.expC q.1 q.2) q) (0, η) = (fderiv ℝ (M.expC q.1) q.2) η
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} [inst_3 : SizeOf E] (ρ : ℝ) (ρ_pos : 0 < ρ) (r : ℝ)
  (r_pos : 0 < r) (r_le : r ≤ ρ) (dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom)
  (inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ))
  (dinj : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) (Φ : E → E → E)
  (Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ)
  (exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y)
  (smooth : ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)),
  sizeOf
      { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom, inj := inj, dinj := dinj, Φ := Φ,
        Φ_mem := Φ_mem, exp_Φ := exp_Φ, smooth := smooth } =
    1 + sizeOf ρ + sizeOf ρ_pos + sizeOf r + sizeOf r_pos + sizeOf r_le
```

#### `SingularityLab.Geometry.LorentzMetric.gaussVar.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x w u : E) (q : ℝ × ℝ),
  M.gaussVar x w u q = M.expC x (q.2 • (w + q.1 • u))
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {inst_2 : FiniteDimensional ℝ E} →
          {M : SingularityLab.Geometry.LorentzMetric E} →
            {x₀ : E} →
              {t : M.UNData x₀} →
                {E' : Type u_1} →
                  {inst' : NormedAddCommGroup E'} →
                    {inst'_1 : NormedSpace ℝ E'} →
                      {inst'_2 : FiniteDimensional ℝ E'} →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} →
                          {x₀' : E'} →
                            {t' : M'.UNData x₀'} →
                              E = E' →
                                inst ≍ inst' →
                                  inst_1 ≍ inst'_1 →
                                    inst_2 ≍ inst'_2 →
                                      M ≍ M' →
                                        x₀ ≍ x₀' →
                                          t ≍ t' → SingularityLab.Geometry.LorentzMetric.UNData.noConfusionType P t t'
```

#### `SingularityLab.Geometry.LorentzMetric.gaussVar`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E → ℝ × ℝ → E
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.ρ`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] → {M : SingularityLab.Geometry.LorentzMetric E} → {x₀ : E} → M.UNData x₀ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.flowDom_iff_mem_maxG`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  x ∈ M.U → ∀ {r : ℝ}, (1, x, r • w) ∈ M.flowDom ↔ r ∈ (M.maxG (x, w)).2
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ∀ x ∈ Metric.ball x₀ self.ρ, Set.InjOn (M.expC x) (Metric.ball 0 self.ρ)
```

#### `SingularityLab.Geometry.LorentzMetric.hasFDerivAt_expC_pair`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {q : E × E},
  (1, q) ∈ M.flowDom → HasFDerivAt (fun q => M.expC q.1 q.2) (fderiv ℝ (fun q => M.expC q.1 q.2) q) q
```

#### `SingularityLab.Geometry.LorentzMetric.hasDerivAt_radial`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E} {s : ℝ},
  (1, x, s • w) ∈ M.flowDom → HasDerivAt (fun r => M.expC x (r • w)) ((fderiv ℝ (M.expC x) (s • w)) w) s
```

#### `SingularityLab.Geometry.LorentzMetric.hasDerivAt_gauss_aux`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsGeodesicVariation F O →
    ∀ {x w u : E},
      x ∈ M.U →
        ∀ {t : ℝ},
          (0, t) ∈ O →
            ((fun σ => ((M.g (F (σ, t))) (deriv (fun τ => F (σ, τ)) t)) (deriv (fun τ => F (σ, τ)) t)) =ᶠ[nhds 0]
                fun σ => ((M.g x) (w + σ • u)) (w + σ • u)) →
              HasDerivAt (fun τ => ((M.g (F (0, τ))) (deriv (fun σ => F (σ, τ)) 0)) (deriv (fun τ' => F (0, τ')) τ))
                (((M.g x) w) u) t
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.Φ_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ∀ x ∈ Metric.ball x₀ self.r, ∀ y ∈ Metric.ball x₀ self.r, self.Φ x y ∈ Metric.ball 0 self.ρ
```

#### `SingularityLab.Geometry.LorentzMetric.gauss`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  (1, x, w) ∈ M.flowDom →
    ∀ (u : E), ((M.g (M.expC x w)) ((fderiv ℝ (M.expC x) w) u)) ((fderiv ℝ (M.expC x) w) w) = ((M.g x) w) u
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_expC_zero_pair`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E},
  x₀ ∈ M.U → fderiv ℝ (fun q => M.expC q.1 q.2) (x₀, 0) = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_1} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        [inst_2 : FiniteDimensional ℝ E] →
          {M : SingularityLab.Geometry.LorentzMetric E} →
            {x₀ : E} →
              M.UNData x₀ →
                {E' : Type u_1} →
                  [inst' : NormedAddCommGroup E'] →
                    [inst'_1 : NormedSpace ℝ E'] →
                      [inst'_2 : FiniteDimensional ℝ E'] →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} → {x₀' : E'} → M'.UNData x₀' → Sort u
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.dom`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ∀ x ∈ Metric.ball x₀ self.ρ, ∀ w ∈ Metric.ball 0 self.ρ, (1, x, w) ∈ M.flowDom
```

#### `SingularityLab.Geometry.LorentzMetric.shearL`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E × E) ≃L[ℝ] E × E
```

#### `SingularityLab.Geometry.LorentzMetric.expC_smul_of_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  x ∈ M.U → ∀ {r : ℝ}, r ∈ (M.maxG (x, w)).2 → (1, x, r • w) ∈ M.flowDom ∧ M.expC x (r • w) = (M.maxG (x, w)).1 r
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.r_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀), 0 < self.r
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.r_le`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀), self.r ≤ self.ρ
```

#### `SingularityLab.Geometry.LorentzMetric.mem_maxG_of_flowDom`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x v : E} {t : ℝ}, (1, x, t • v) ∈ M.flowDom → t ∈ (M.maxG (x, v)).2
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} →
            (ρ : ℝ) →
              0 < ρ →
                (r : ℝ) →
                  0 < r →
                    r ≤ ρ →
                      (∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom) →
                        (∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)) →
                          (∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) →
                            (Φ : E → E → E) →
                              (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ) →
                                (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y) →
                                  ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r) →
                                    M.UNData x₀
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.ρ_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀), 0 < self.ρ
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} →
            {motive : M.UNData x₀ → Sort u} →
              (t : M.UNData x₀) →
                ((ρ : ℝ) →
                    (ρ_pos : 0 < ρ) →
                      (r : ℝ) →
                        (r_pos : 0 < r) →
                          (r_le : r ≤ ρ) →
                            (dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom) →
                              (inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)) →
                                (dinj :
                                    ∀ x ∈ Metric.ball x₀ ρ,
                                      ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) →
                                  (Φ : E → E → E) →
                                    (Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ) →
                                      (exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y) →
                                        (smooth :
                                            ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2)
                                              (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)) →
                                          motive
                                            { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom,
                                              inj := inj, dinj := dinj, Φ := Φ, Φ_mem := Φ_mem, exp_Φ := exp_Φ,
                                              smooth := smooth }) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.r`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] → {M : SingularityLab.Geometry.LorentzMetric E} → {x₀ : E} → M.UNData x₀ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.gaussVar_isGeodesicVariation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (x w u : E),
  M.IsGeodesicVariation (M.gaussVar x w u) {q | (1, x, q.2 • (w + q.1 • u)) ∈ M.flowDom}
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (ρ : ℝ) (ρ_pos : 0 < ρ) (r : ℝ) (r_pos : 0 < r) (r_le : r ≤ ρ)
  (dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom)
  (inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ))
  (dinj : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)) (Φ : E → E → E)
  (Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ)
  (exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y)
  (smooth : ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)) (ρ_1 : ℝ) (ρ_pos_1 : 0 < ρ_1)
  (r_1 : ℝ) (r_pos_1 : 0 < r_1) (r_le_1 : r_1 ≤ ρ_1)
  (dom_1 : ∀ x ∈ Metric.ball x₀ ρ_1, ∀ w ∈ Metric.ball 0 ρ_1, (1, x, w) ∈ M.flowDom)
  (inj_1 : ∀ x ∈ Metric.ball x₀ ρ_1, Set.InjOn (M.expC x) (Metric.ball 0 ρ_1))
  (dinj_1 : ∀ x ∈ Metric.ball x₀ ρ_1, ∀ w ∈ Metric.ball 0 ρ_1, Function.Injective ⇑(fderiv ℝ (M.expC x) w))
  (Φ_1 : E → E → E) (Φ_mem_1 : ∀ x ∈ Metric.ball x₀ r_1, ∀ y ∈ Metric.ball x₀ r_1, Φ_1 x y ∈ Metric.ball 0 ρ_1)
  (exp_Φ_1 : ∀ x ∈ Metric.ball x₀ r_1, ∀ y ∈ Metric.ball x₀ r_1, M.expC x (Φ_1 x y) = y)
  (smooth_1 : ContDiffOn ℝ (↑⊤) (fun q => Φ_1 q.1 q.2) (Metric.ball x₀ r_1 ×ˢ Metric.ball x₀ r_1)),
  ({ ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom, inj := inj, dinj := dinj, Φ := Φ,
        Φ_mem := Φ_mem, exp_Φ := exp_Φ, smooth := smooth } =
      { ρ := ρ_1, ρ_pos := ρ_pos_1, r := r_1, r_pos := r_pos_1, r_le := r_le_1, dom := dom_1, inj := inj_1,
        dinj := dinj_1, Φ := Φ_1, Φ_mem := Φ_mem_1, exp_Φ := exp_Φ_1, smooth := smooth_1 }) =
    (ρ = ρ_1 ∧ r = r_1 ∧ Φ = Φ_1)
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {inst_2 : FiniteDimensional ℝ E} → {M : SingularityLab.Geometry.LorentzMetric E} → {x₀ : E} → M.UNData x₀ → ℕ
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {inst_2 : FiniteDimensional ℝ E} →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} →
            {P : Sort u} →
              {ρ : ℝ} →
                {ρ_pos : 0 < ρ} →
                  {r : ℝ} →
                    {r_pos : 0 < r} →
                      {r_le : r ≤ ρ} →
                        {dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom} →
                          {inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)} →
                            {dinj :
                                ∀ x ∈ Metric.ball x₀ ρ,
                                  ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)} →
                              {Φ : E → E → E} →
                                {Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ} →
                                  {exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y} →
                                    {smooth :
                                        ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)} →
                                      {ρ' : ℝ} →
                                        {ρ_pos' : 0 < ρ'} →
                                          {r' : ℝ} →
                                            {r_pos' : 0 < r'} →
                                              {r_le' : r' ≤ ρ'} →
                                                {dom' :
                                                    ∀ x ∈ Metric.ball x₀ ρ',
                                                      ∀ w ∈ Metric.ball 0 ρ', (1, x, w) ∈ M.flowDom} →
                                                  {inj' :
                                                      ∀ x ∈ Metric.ball x₀ ρ',
                                                        Set.InjOn (M.expC x) (Metric.ball 0 ρ')} →
                                                    {dinj' :
                                                        ∀ x ∈ Metric.ball x₀ ρ',
                                                          ∀ w ∈ Metric.ball 0 ρ',
                                                            Function.Injective ⇑(fderiv ℝ (M.expC x) w)} →
                                                      {Φ' : E → E → E} →
                                                        {Φ_mem' :
                                                            ∀ x ∈ Metric.ball x₀ r',
                                                              ∀ y ∈ Metric.ball x₀ r', Φ' x y ∈ Metric.ball 0 ρ'} →
                                                          {exp_Φ' :
                                                              ∀ x ∈ Metric.ball x₀ r',
                                                                ∀ y ∈ Metric.ball x₀ r', M.expC x (Φ' x y) = y} →
                                                            {smooth' :
                                                                ContDiffOn ℝ (↑⊤) (fun q => Φ' q.1 q.2)
                                                                  (Metric.ball x₀ r' ×ˢ Metric.ball x₀ r')} →
                                                              { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos,
                                                                    r_le := r_le, dom := dom, inj := inj, dinj := dinj,
                                                                    Φ := Φ, Φ_mem := Φ_mem, exp_Φ := exp_Φ,
                                                                    smooth := smooth } =
                                                                  { ρ := ρ', ρ_pos := ρ_pos', r := r', r_pos := r_pos',
                                                                    r_le := r_le', dom := dom', inj := inj',
                                                                    dinj := dinj', Φ := Φ', Φ_mem := Φ_mem',
                                                                    exp_Φ := exp_Φ', smooth := smooth' } →
                                                                (ρ = ρ' → r = r' → Φ ≍ Φ' → P) → P
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.dinj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ∀ x ∈ Metric.ball x₀ self.ρ, ∀ w ∈ Metric.ball 0 self.ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.exp_Φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (self : M.UNData x₀),
  ∀ x ∈ Metric.ball x₀ self.r, ∀ y ∈ Metric.ball x₀ self.r, M.expC x (self.Φ x y) = y
```

#### `SingularityLab.Geometry.LorentzMetric.radial_isGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  x ∈ M.U → M.IsGeodesic (fun s => M.expC x (s • w)) (M.maxG (x, w)).2
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} {ρ : ℝ} {ρ_pos : 0 < ρ} {r : ℝ} {r_pos : 0 < r} {r_le : r ≤ ρ}
  {dom : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, (1, x, w) ∈ M.flowDom}
  {inj : ∀ x ∈ Metric.ball x₀ ρ, Set.InjOn (M.expC x) (Metric.ball 0 ρ)}
  {dinj : ∀ x ∈ Metric.ball x₀ ρ, ∀ w ∈ Metric.ball 0 ρ, Function.Injective ⇑(fderiv ℝ (M.expC x) w)} {Φ : E → E → E}
  {Φ_mem : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, Φ x y ∈ Metric.ball 0 ρ}
  {exp_Φ : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, M.expC x (Φ x y) = y}
  {smooth : ContDiffOn ℝ (↑⊤) (fun q => Φ q.1 q.2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)} {ρ_1 : ℝ} {ρ_pos_1 : 0 < ρ_1}
  {r_1 : ℝ} {r_pos_1 : 0 < r_1} {r_le_1 : r_1 ≤ ρ_1}
  {dom_1 : ∀ x ∈ Metric.ball x₀ ρ_1, ∀ w ∈ Metric.ball 0 ρ_1, (1, x, w) ∈ M.flowDom}
  {inj_1 : ∀ x ∈ Metric.ball x₀ ρ_1, Set.InjOn (M.expC x) (Metric.ball 0 ρ_1)}
  {dinj_1 : ∀ x ∈ Metric.ball x₀ ρ_1, ∀ w ∈ Metric.ball 0 ρ_1, Function.Injective ⇑(fderiv ℝ (M.expC x) w)}
  {Φ_1 : E → E → E} {Φ_mem_1 : ∀ x ∈ Metric.ball x₀ r_1, ∀ y ∈ Metric.ball x₀ r_1, Φ_1 x y ∈ Metric.ball 0 ρ_1}
  {exp_Φ_1 : ∀ x ∈ Metric.ball x₀ r_1, ∀ y ∈ Metric.ball x₀ r_1, M.expC x (Φ_1 x y) = y}
  {smooth_1 : ContDiffOn ℝ (↑⊤) (fun q => Φ_1 q.1 q.2) (Metric.ball x₀ r_1 ×ˢ Metric.ball x₀ r_1)},
  { ρ := ρ, ρ_pos := ρ_pos, r := r, r_pos := r_pos, r_le := r_le, dom := dom, inj := inj, dinj := dinj, Φ := Φ,
        Φ_mem := Φ_mem, exp_Φ := exp_Φ, smooth := smooth } =
      { ρ := ρ_1, ρ_pos := ρ_pos_1, r := r_1, r_pos := r_pos_1, r_le := r_le_1, dom := dom_1, inj := inj_1,
        dinj := dinj_1, Φ := Φ_1, Φ_mem := Φ_mem_1, exp_Φ := exp_Φ_1, smooth := smooth_1 } →
    ρ = ρ_1 ∧ r = r_1 ∧ Φ = Φ_1
```

## 模块 `SingularityLab.Geometry.LocalCausal`（54 项）

#### `SingularityLab.Geometry.LorentzMetric.UNData.ball_r_sub`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀), Metric.ball x₀ D.r ⊆ Metric.ball x₀ D.ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_chartT_slice`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (y : E),
  IsOpen {u | S.ChartT e he y u}
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartT.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
      y = y_1 → ∀ (u u_1 : E), u = u_1 → S.ChartT e he y u = S_1.ChartT e_1 ⋯ y_1 u_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.isClosed_chartCb`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (y : E),
  IsClosed {u | S.ChartCb e he y u}
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_chartSpeed`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {η : ℝ → E}
  {t : ℝ}, ContDiffAt ℝ 1 η t → η t ∈ e.target → ContinuousAt (SingularityLab.Geometry.LorentzSpacetime.chartSpeed η) t
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.hasDerivAt_Φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        DifferentiableAt ℝ η t →
          ∃ w', HasDerivAt (fun s => D.Φ x (η s)) w' t ∧ deriv η t = (fderiv ℝ (M.expC x) (D.Φ x (η t))) w'
```

#### `SingularityLab.Geometry.LorentzSpacetime.perturb_constants`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {K : Set E},
  IsCompact K →
    ∀ {O : Set E},
      IsOpen O →
        O ⊆ e.target →
          K ⊆ O →
            ∀ {T₀ : E},
              (∀ y ∈ O, S.ChartT e he y T₀) →
                ∃ ε₁ > 0,
                  ∃ L ≥ 0,
                    ∃ c₁ > 0,
                      ∃ c₂ > 0,
                        (∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O) ∧
                          (∀ y ∈ K,
                              ∀ y' ∈ Metric.closedBall y ε₁,
                                ‖(S.metric e he).g y' - (S.metric e he).g y‖ ≤ L * ‖y' - y‖) ∧
                            (∀ y ∈ K, ∀ (v : E), S.ChartCb e he y v → (((S.metric e he).g y) T₀) v ≤ -c₁ * ‖v‖) ∧
                              ∀ y ∈ K, (((S.metric e he).g y) T₀) T₀ ≤ -c₂
```

#### `SingularityLab.Geometry.LorentzSpacetime.eq_start_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {T₀ : E},
  (∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀) →
    ∀ {x : E},
      x ∈ Metric.ball x₀ D.r →
        ∀ {η : ℝ → E} {a b : ℝ},
          a < b →
            (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
              (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ D.r) →
                (∀ t ∈ Set.Icc a b, S.ChartCb e he (η t) (deriv η t)) →
                  S.ChartCb e he x (D.Φ x (η a)) →
                    ∫ (t : ℝ) in a..b, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t =
                        SingularityLab.Geometry.LorentzSpacetime.radRho D x (η b) -
                          SingularityLab.Geometry.LorentzSpacetime.radRho D x (η a) →
                      D.Φ x (η a) ≠ 0 →
                        deriv η a ≠ 0 →
                          ∃ c, 0 < c ∧ deriv η a = c • (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a))) (D.Φ x (η a))
```

#### `SingularityLab.Geometry.IsLorentzian.inner_neg_of_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E}, (b T) T < 0 → ∀ {u v : E}, (b u) u < 0 → (b T) u < 0 → (b v) v ≤ 0 → v ≠ 0 → (b T) v < 0 → (b u) v < 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.radial_future`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x w : E},
  (1, x, w) ∈ (S.metric e he).flowDom →
    S.ChartC e he x w →
      S.ChartC e he ((S.metric e he).expC x w) ((fderiv ℝ ((S.metric e he).expC x) w) w) ∧
        (((S.metric e he).g ((S.metric e he).expC x w)) ((fderiv ℝ ((S.metric e he).expC x) w) w))
            ((fderiv ℝ ((S.metric e he).expC x) w) w) =
          (((S.metric e he).g x) w) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.target_of_W`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {y : E}, y ∈ Metric.ball x₀ D.r → y ∈ e.target
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartT_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E}
  {l : ℝ}, 0 < l → S.ChartT e he y u → S.ChartT e he y (l • u)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartT_of_cb`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E},
  y ∈ e.target → S.ChartCb e he y u → (((S.metric e he).g y) u) u < 0 → S.ChartT e he y u
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartT.chartC`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E},
  S.ChartT e he y u → S.ChartC e he y u
```

#### `SingularityLab.Geometry.IsLorentzian.parallel_of_inner_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E},
      (b T) T < 0 →
        ∀ {u v : E},
          (b u) u ≤ 0 →
            u ≠ 0 →
              (b T) u < 0 →
                (b v) v ≤ 0 → v ≠ 0 → (b T) v < 0 → (b u) v = 0 → (b u) u = 0 ∧ (b v) v = 0 ∧ ∃ c, 0 < c ∧ v = c • u
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
  y ∈ e.target → (((S.metric e he).g y) (S.timeField e he y)) (S.timeField e he y) < 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.local_corner_strict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {T₀ : E},
  (∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀) →
    ∀ {x : E},
      x ∈ Metric.ball x₀ D.r →
        ∀ {η₁ η₂ : ℝ → E} {a m b : ℝ},
          a < m →
            m < b →
              (∀ t ∈ Set.Icc a m, ContDiffAt ℝ 1 η₁ t) →
                (∀ t ∈ Set.Icc a m, η₁ t ∈ Metric.ball x₀ D.r) →
                  (∀ t ∈ Set.Icc a m, S.ChartCb e he (η₁ t) (deriv η₁ t)) →
                    (∀ t ∈ Set.Icc m b, ContDiffAt ℝ 1 η₂ t) →
                      (∀ t ∈ Set.Icc m b, η₂ t ∈ Metric.ball x₀ D.r) →
                        (∀ t ∈ Set.Icc m b, S.ChartCb e he (η₂ t) (deriv η₂ t)) →
                          η₁ a = x →
                            η₁ m = η₂ m →
                              D.Φ x (η₁ m) ≠ 0 →
                                deriv η₁ m ≠ 0 →
                                  deriv η₂ m ≠ 0 →
                                    (∀ (c : ℝ), 0 < c → deriv η₂ m ≠ c • deriv η₁ m) →
                                      S.ChartCb e he x (D.Φ x (η₂ b)) ∧
                                        (∫ (t : ℝ) in a..m, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η₁ t) +
                                            ∫ (t : ℝ) in m..b,
                                              SingularityLab.Geometry.LorentzSpacetime.chartSpeed η₂ t <
                                          SingularityLab.Geometry.LorentzSpacetime.radRho D x (η₂ b)
```

#### `SingularityLab.Geometry.IsLorentzian.inner_nonpos_of_causal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E}, (b T) T < 0 → ∀ {u v : E}, (b u) u ≤ 0 → (b T) u ≤ 0 → (b v) v ≤ 0 → (b T) v ≤ 0 → (b u) v ≤ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.eventually_chartT_of_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        DifferentiableAt ℝ η t →
          D.Φ x (η t) = 0 →
            S.ChartT e he (η t) (deriv η t) → ∀ᶠ (s : ℝ) in nhdsWithin t (Set.Ioi t), S.ChartT e he x (D.Φ x (η s))
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x : E}, x ∈ Metric.ball x₀ D.ρ → x ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.Φ_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x : E}, x ∈ Metric.ball x₀ D.r → D.Φ x x = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartSpeed.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S S_1 : SingularityLab.Geometry.LorentzSpacetime E X},
  S = S_1 →
    ∀ {e e_1 : OpenPartialHomeomorph X E} (e_e : e = e_1) {he : e ∈ atlas E X} (η η_1 : ℝ → E),
      η = η_1 →
        ∀ (t t_1 : ℝ),
          t = t_1 →
            SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t =
              SingularityLab.Geometry.LorentzSpacetime.chartSpeed η_1 t_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.radDisc_zero_of_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {c d : ℝ},
      c < d →
        (∀ t ∈ Set.Icc c d, ContDiffAt ℝ 1 η t) →
          (∀ t ∈ Set.Icc c d, η t ∈ Metric.ball x₀ D.r) →
            (∀ t ∈ Set.Icc c d, S.ChartCb e he (η t) (deriv η t)) →
              (∀ t ∈ Set.Ioc c d, S.ChartT e he x (D.Φ x (η t))) →
                ∫ (t : ℝ) in c..d, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t =
                    SingularityLab.Geometry.LorentzSpacetime.radRho D x (η d) -
                      SingularityLab.Geometry.LorentzSpacetime.radRho D x (η c) →
                  ∀ t ∈ Set.Ioo c d, SingularityLab.Geometry.LorentzSpacetime.radDisc D x η t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.radRho`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {e : OpenPartialHomeomorph X E} →
                          {he : e ∈ atlas E X} → {x₀ : E} → (S.metric e he).UNData x₀ → E → E → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.radDisc_eq_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        S.ChartT e he x (D.Φ x (η t)) →
          S.ChartCb e he (η t) (deriv η t) →
            -(2 *
                        (((S.metric e he).g (η t)) (deriv η t))
                          ((fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t)))) /
                    (2 * √(-(((S.metric e he).g x) (D.Φ x (η t))) (D.Φ x (η t)))) -
                  SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t =
                0 →
              SingularityLab.Geometry.LorentzSpacetime.radDisc D x η t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.parallel_of_radDisc`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        S.ChartC e he x (D.Φ x (η t)) →
          S.ChartC e he (η t) (deriv η t) →
            SingularityLab.Geometry.LorentzSpacetime.radDisc D x η t = 0 →
              ∃ c, 0 < c ∧ deriv η t = c • (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartT.cb`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E},
  S.ChartT e he y u → S.ChartCb e he y u
```

#### `SingularityLab.Geometry.LorentzSpacetime.radial_future_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x w : E},
  (1, x, w) ∈ (S.metric e he).flowDom →
    S.ChartT e he x w → S.ChartT e he ((S.metric e he).expC x w) ((fderiv ℝ ((S.metric e he).expC x) w) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.radDisc.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) (x : E) (η : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.radDisc D x η t =
    (((S.metric e he).g (η t)) ((fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t)))) (deriv η t) ^ 2 -
      (((S.metric e he).g (η t)) ((fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t))))
          ((fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t))) *
        (((S.metric e he).g (η t)) (deriv η t)) (deriv η t)
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.hasDerivAt_Q`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        DifferentiableAt ℝ η t →
          HasDerivAt (fun s => ((M.g x) (D.Φ x (η s))) (D.Φ x (η s)))
            (2 * ((M.g (η t)) (deriv η t)) ((fderiv ℝ (M.expC x) (D.Φ x (η t))) (D.Φ x (η t)))) t
```

#### `SingularityLab.Geometry.IsLorentzian.T_ne_of_causal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b → ∀ {T : E}, (b T) T < 0 → ∀ {v : E}, (b v) v ≤ 0 → v ≠ 0 → (b T) v ≠ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartCb.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (y u : E),
  S.ChartCb e he y u = ((((S.metric e he).g y) u) u ≤ 0 ∧ (((S.metric e he).g y) (S.timeField e he y)) u ≤ 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.local_causal_piece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {T₀ : E},
  (∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀) →
    ∀ {x : E},
      x ∈ Metric.ball x₀ D.r →
        ∀ {η : ℝ → E} {a b : ℝ},
          a ≤ b →
            (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
              (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ D.r) →
                (∀ t ∈ Set.Icc a b, S.ChartCb e he (η t) (deriv η t)) →
                  S.ChartCb e he x (D.Φ x (η a)) →
                    (∀ t ∈ Set.Icc a b, S.ChartCb e he x (D.Φ x (η t))) ∧
                      AntitoneOn (fun t => (((S.metric e he).g x) (D.Φ x (η t))) (D.Φ x (η t))) (Set.Icc a b) ∧
                        ∫ (t : ℝ) in a..b, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t ≤
                          SingularityLab.Geometry.LorentzSpacetime.radRho D x (η b) -
                            SingularityLab.Geometry.LorentzSpacetime.radRho D x (η a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartCb_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E}
  {l : ℝ}, 0 ≤ l → S.ChartCb e he y u → S.ChartCb e he y (l • u)
```

#### `SingularityLab.Geometry.LorentzSpacetime.eq_end_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {T₀ : E},
  (∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀) →
    ∀ {x : E},
      x ∈ Metric.ball x₀ D.r →
        ∀ {η : ℝ → E} {a b : ℝ},
          a < b →
            (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
              (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ D.r) →
                (∀ t ∈ Set.Icc a b, S.ChartCb e he (η t) (deriv η t)) →
                  S.ChartCb e he x (D.Φ x (η a)) →
                    ∫ (t : ℝ) in a..b, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t =
                        SingularityLab.Geometry.LorentzSpacetime.radRho D x (η b) -
                          SingularityLab.Geometry.LorentzSpacetime.radRho D x (η a) →
                      D.Φ x (η b) ≠ 0 →
                        deriv η b ≠ 0 →
                          ∃ c, 0 < c ∧ deriv η b = c • (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η b))) (D.Φ x (η b))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartCb.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
      y = y_1 → ∀ (u u_1 : E), u = u_1 → S.ChartCb e he y u = S_1.ChartCb e_1 ⋯ y_1 u_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartCb`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        (e : OpenPartialHomeomorph X E) → e ∈ atlas E X → E → E → Prop
```

#### `SingularityLab.Geometry.IsLorentzian.reverse_cs_strict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E}, (b T) T < 0 → ∀ {P v : E}, (b P) P < 0 → (∀ (c : ℝ), v ≠ c • P) → (b P) P * (b v) v < (b P) v ^ 2
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.Φ_exp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x w : E},
  x ∈ Metric.ball x₀ D.r → w ∈ Metric.ball 0 D.ρ → M.expC x w ∈ Metric.ball x₀ D.r → D.Φ x (M.expC x w) = w
```

#### `SingularityLab.Geometry.LorentzSpacetime.radRho.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) (x y : E),
  SingularityLab.Geometry.LorentzSpacetime.radRho D x y = √(-(((S.metric e he).g x) (D.Φ x y)) (D.Φ x y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartC.cb`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E},
  S.ChartC e he y u → S.ChartCb e he y u
```

#### `SingularityLab.Geometry.LorentzSpacetime.local_timelike_piece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {a b : ℝ},
      a < b →
        (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
          (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ D.r) →
            (∀ t ∈ Set.Icc a b, S.ChartT e he (η t) (deriv η t)) →
              S.ChartCb e he x (D.Φ x (η a)) →
                (∀ t ∈ Set.Ioc a b, S.ChartT e he x (D.Φ x (η t))) ∧
                  ∫ (t : ℝ) in a..b, SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t ≤
                    SingularityLab.Geometry.LorentzSpacetime.radRho D x (η b) -
                      SingularityLab.Geometry.LorentzSpacetime.radRho D x (η a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.local_corner`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {T₀ : E},
  (∀ y ∈ Metric.ball x₀ D.r, S.ChartT e he y T₀) →
    ∀ {x : E},
      x ∈ Metric.ball x₀ D.r →
        ∀ {η : ℝ → E} {a b : ℝ},
          a < b →
            (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
              (∀ t ∈ Set.Icc a b, η t ∈ Metric.ball x₀ D.r) →
                (∀ t ∈ Set.Icc a b, S.ChartCb e he (η t) (deriv η t)) →
                  S.ChartC e he x (D.Φ x (η a)) →
                    (((S.metric e he).g x) (D.Φ x (η a))) (D.Φ x (η a)) = 0 →
                      deriv η a ≠ 0 →
                        (∀ (c : ℝ),
                            0 < c → deriv η a ≠ c • (fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η a))) (D.Φ x (η a))) →
                          S.ChartT e he x (D.Φ x (η b))
```

#### `SingularityLab.Geometry.LorentzSpacetime.rho_deriv_nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      η t ∈ Metric.ball x₀ D.r →
        S.ChartT e he x (D.Φ x (η t)) →
          S.ChartCb e he (η t) (deriv η t) →
            0 ≤
              -(2 *
                      (((S.metric e he).g (η t)) (deriv η t))
                        ((fderiv ℝ ((S.metric e he).expC x) (D.Φ x (η t))) (D.Φ x (η t)))) /
                  (2 * √(-(((S.metric e he).g x) (D.Φ x (η t))) (D.Φ x (η t)))) -
                SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartSpeed.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (η : ℝ → E)
  (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.chartSpeed η t = √(-(((S.metric e he).g (η t)) (deriv η t)) (deriv η t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.radDisc`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {e : OpenPartialHomeomorph X E} →
                          {he : e ∈ atlas E X} → {x₀ : E} → (S.metric e he).UNData x₀ → E → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.IsLorentzian.reverse_cs`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T : E}, (b T) T < 0 → ∀ {P v : E}, (b P) P < 0 → (b P) P * (b v) v ≤ (b P) v ^ 2
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartC_of_cb`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E},
  y ∈ e.target → S.ChartCb e he y u → u ≠ 0 → S.ChartC e he y u
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.flowDom_Φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x y : E},
  x ∈ Metric.ball x₀ D.r → y ∈ Metric.ball x₀ D.r → (1, x, D.Φ x y) ∈ M.flowDom
```

#### `SingularityLab.Geometry.LorentzSpacetime.lorentz_target`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y : E},
  y ∈ e.target → SingularityLab.Geometry.IsLorentzian ((S.metric e he).g y)
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_radDisc`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {x₀ : E}
  (D : (S.metric e he).UNData x₀) {x : E},
  x ∈ Metric.ball x₀ D.r →
    ∀ {η : ℝ → E} {t : ℝ},
      ContDiffAt ℝ 1 η t →
        η t ∈ Metric.ball x₀ D.r → ContinuousAt (SingularityLab.Geometry.LorentzSpacetime.radDisc D x η) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelike_perturbation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {η : ℝ → E}
  {a b : ℝ},
  a ≤ b →
    (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
      ∀ {O : Set E},
        IsOpen O →
          O ⊆ e.target →
            (∀ t ∈ Set.Icc a b, η t ∈ O) →
              (∀ t ∈ Set.Icc a b, S.ChartCb e he (η t) (deriv η t)) →
                ∀ {T₀ : E},
                  (∀ y ∈ O, S.ChartT e he y T₀) →
                    ∃ h > 0,
                      ∃ δ₀ > 0,
                        ∀ a' ∈ Set.Icc a b,
                          ∀ δ ∈ Set.Ioc 0 δ₀,
                            ∀ t ∈ Set.Icc a b,
                              a' ≤ t →
                                t ≤ a' + h →
                                  η t + (δ * (t - a')) • T₀ ∈ O ∧
                                    S.ChartT e he (η t + (δ * (t - a')) • T₀) (deriv η t + δ • T₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartSpeed`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {e : OpenPartialHomeomorph X E} → {he : e ∈ atlas E X} → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.UNData.contDiffAt_Φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E} (D : M.UNData x₀) {x y : E},
  x ∈ Metric.ball x₀ D.r → y ∈ Metric.ball x₀ D.r → ContDiffAt ℝ (↑⊤) (fun q => D.Φ q.1 q.2) (x, y)
```

## 模块 `SingularityLab.Geometry.LocalCausalChart`（44 项）

#### `SingularityLab.Geometry.LorentzMetric.UNData.shrink`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [inst_2 : FiniteDimensional ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {x₀ : E} → (D : M.UNData x₀) → (r' : ℝ) → 0 < r' → r' ≤ D.r → M.UNData x₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mk`

other；公理 [propext, Classical.choice, Quot.sound]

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
                          (e : OpenPartialHomeomorph X E) →
                            (he : e ∈ atlas E X) →
                              p ∈ e.source →
                                (D : (S.metric e he).UNData (↑e p)) →
                                  (∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))) →
                                    S.LCChart p
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.he`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (self : S.LCChart p), self.e ∈ atlas E X
```

#### `SingularityLab.Geometry.LorentzSpacetime.Caus.trans_chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X}, S.Caus x y → S.Chron y z → S.Chron x z
```

#### `SingularityLab.Geometry.LorentzSpacetime.chartC_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {y u : E}
  {l : ℝ}, 0 < l → S.ChartC e he y u → S.ChartC e he y (l • u)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.rec`

other；公理 [propext, Classical.choice, Quot.sound]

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
                          {motive : S.LCChart p → Sort u} →
                            ((e : OpenPartialHomeomorph X E) →
                                (he : e ∈ atlas E X) →
                                  (hp : p ∈ e.source) →
                                    (D : (S.metric e he).UNData (↑e p)) →
                                      (hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))) →
                                        motive { e := e, he := he, hp := hp, D := D, hT := hT }) →
                              (t : S.LCChart p) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.Rel.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) (x y : X),
  L.Rel x y = S.ChartCb L.e ⋯ (↑L.e x) (L.D.Φ (↑L.e x) (↑L.e y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.rel_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x : X}, x ∈ L.R → L.Rel x x
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {X : Type u_2} {inst_3 : TopologicalSpace X} {inst_4 : ChartedSpace E X}
  {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} {inst_6 : T2Space X}
  {inst_7 : SecondCountableTopology X} {inst_8 : Fact (Module.finrank ℝ E = 4)}
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {hp : p ∈ e.source} {D : (S.metric e he).UNData (↑e p)}
  {hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))} {e_1 : OpenPartialHomeomorph X E}
  {he_1 : e_1 ∈ atlas E X} {hp_1 : p ∈ e_1.source} {D_1 : (S.metric e_1 he_1).UNData (↑e_1 p)}
  {hT_1 : ∀ y ∈ Metric.ball (↑e_1 p) D_1.r, S.ChartT e_1 he_1 y (S.timeField e_1 he_1 (↑e_1 p))},
  { e := e, he := he, hp := hp, D := D, hT := hT } = { e := e_1, he := he_1, hp := hp_1, D := D_1, hT := hT_1 } →
    e = e_1 ∧ D ≍ D_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart`

other；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → Type (max u_1 u_2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.Rel`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.R_mem_nhds`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p), L.R ∈ nhds p
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPiece_chartT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ},
  a < b →
    ∀ {η : ℝ → E},
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
        (∀ t ∈ Set.Icc a b, η t ∈ e.target) →
          (∀ t ∈ Set.Icc a b, S.ChartT e he (η t) (deriv η t)) →
            SingularityLab.Geometry.LorentzSpacetime.IsPiece S.TCone (fun t => ↑e.symm (η t)) a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} [inst_9 : SizeOf E] [inst_10 : SizeOf X]
  (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X) (hp : p ∈ e.source) (D : (S.metric e he).UNData (↑e p))
  (hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))),
  sizeOf { e := e, he := he, hp := hp, D := D, hT := hT } = 1 + sizeOf e + sizeOf he + sizeOf hp + sizeOf D
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPiece_chartC`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {a b : ℝ},
  a < b →
    ∀ {η : ℝ → E},
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 η t) →
        (∀ t ∈ Set.Icc a b, η t ∈ e.target) →
          (∀ t ∈ Set.Icc a b, S.ChartC e he (η t) (deriv η t)) →
            SingularityLab.Geometry.LorentzSpacetime.IsPiece S.CCone (fun t => ↑e.symm (η t)) a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.caus_of_rel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R → y ∈ L.R → L.Rel x y → S.Caus x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (e : OpenPartialHomeomorph X E) (he : e ∈ atlas E X)
  (hp : p ∈ e.source) (D : (S.metric e he).UNData (↑e p))
  (hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))) (e_1 : OpenPartialHomeomorph X E)
  (he_1 : e_1 ∈ atlas E X) (hp_1 : p ∈ e_1.source) (D_1 : (S.metric e_1 he_1).UNData (↑e_1 p))
  (hT_1 : ∀ y ∈ Metric.ball (↑e_1 p) D_1.r, S.ChartT e_1 he_1 y (S.timeField e_1 he_1 (↑e_1 p))),
  ({ e := e, he := he, hp := hp, D := D, hT := hT } = { e := e_1, he := he_1, hp := hp_1, D := D_1, hT := hT_1 }) =
    (e = e_1 ∧ D ≍ D_1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.c1At_chartCurve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {η : ℝ → E} {t : ℝ},
      ContDiffAt ℝ 1 η t →
        η t ∈ e.target →
          SingularityLab.Geometry.LorentzSpacetime.C1At (fun s => ↑e.symm (η s)) t ∧
            (fun s => ↑e (↑e.symm (η s))) =ᶠ[nhds t] η ∧ ↑e.symm (η t) ∈ e.source
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.isOpen_R`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p), IsOpen L.R
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_lcChart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X), Nonempty (S.LCChart p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          {p : X} →
                            {t : S.LCChart p} →
                              {E' : Type u_1} →
                                {inst' : NormedAddCommGroup E'} →
                                  {inst'_1 : NormedSpace ℝ E'} →
                                    {inst'_2 : FiniteDimensional ℝ E'} →
                                      {X' : Type u_2} →
                                        {inst'_3 : TopologicalSpace X'} →
                                          {inst'_4 : ChartedSpace E' X'} →
                                            {inst'_5 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                              {inst'_6 : T2Space X'} →
                                                {inst'_7 : SecondCountableTopology X'} →
                                                  {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                    {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                      {p' : X'} →
                                                        {t' : S'.LCChart p'} →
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
                                                                                  p ≍ p' →
                                                                                    t ≍ t' →
                                                                                      SingularityLab.Geometry.LorentzSpacetime.LCChart.noConfusionType
                                                                                        P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.radial_chart_data`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x w : E},
  (1, x, w) ∈ (S.metric e he).flowDom →
    (∀ s ∈ Set.Icc 0 1, ContDiffAt ℝ 1 (fun s => (S.metric e he).expC x (s • w)) s) ∧
      (∀ s ∈ Set.Icc 0 1, (S.metric e he).expC x (s • w) ∈ e.target) ∧
        ∀ s ∈ Set.Icc 0 1,
          deriv (fun s => (S.metric e he).expC x (s • w)) s = (fderiv ℝ ((S.metric e he).expC x) (s • w)) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartC.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S S_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  S = S_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (he : e ∈ atlas E X) (y y_1 : E),
      y = y_1 → ∀ (u u_1 : E), u = u_1 → S.ChartC e he y u = S_1.ChartC e_1 ⋯ y_1 u_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.R`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          {motive : S.LCChart p → Sort u} →
                            (t : S.LCChart p) →
                              ((e : OpenPartialHomeomorph X E) →
                                  (he : e ∈ atlas E X) →
                                    (hp : p ∈ e.source) →
                                      (D : (S.metric e he).UNData (↑e p)) →
                                        (hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))) →
                                          motive { e := e, he := he, hp := hp, D := D, hT := hT }) →
                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.piece_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    (∀ t ∈ Set.Icc a b, σ t ∈ L.R) →
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 (fun s => ↑L.e (σ s)) t) ∧
        ∀ t ∈ Set.Icc a b, S.ptInt σ t = SingularityLab.Geometry.LorentzSpacetime.chartSpeed (fun s => ↑L.e (σ s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mem_ball`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x : X},
  x ∈ L.R → ↑L.e x ∈ Metric.ball (↑L.e p) L.D.r
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.hT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (self : S.LCChart p),
  ∀ y ∈ Metric.ball (↑self.e p) self.D.r, S.ChartT self.e ⋯ y (S.timeField self.e ⋯ (↑self.e p))
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mem_R_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p), p ∈ L.R
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.causal_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x : X},
  x ∈ L.R →
    ∀ {c : ℝ → X} {a b : ℝ},
      S.IsCausalCurve c a b →
        (∀ t ∈ Set.Icc a b, c t ∈ L.R) →
          L.Rel x (c a) →
            L.Rel x (c b) ∧
              (L.RelT x (c a) → L.RelT x (c b)) ∧
                S.properTime c a b ≤
                  SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e (c b)) -
                    SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e (c a))
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.D`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {p : X} → (self : S.LCChart p) → (S.metric self.e ⋯).UNData (↑self.e p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.timelike_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x : X},
  x ∈ L.R →
    ∀ {c : ℝ → X} {a b : ℝ}, S.IsTimelikeCurve c a b → (∀ t ∈ Set.Icc a b, c t ∈ L.R) → L.Rel x (c a) → L.RelT x (c b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.radial_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R →
    y ∈ L.R →
      have c := fun s => ↑L.e.symm ((S.metric L.e ⋯).expC (↑L.e x) (s • L.D.Φ (↑L.e x) (↑L.e y)));
      c 0 = x ∧ c 1 = y ∧ (1, ↑L.e x, L.D.Φ (↑L.e x) (↑L.e y)) ∈ (S.metric L.e ⋯).flowDom
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.hp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (self : S.LCChart p), p ∈ self.e.source
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.RelT`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → X → X → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.properTime_piece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {K : X → E → Prop} {σ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K σ a b →
    (∀ t ∈ Set.Icc a b, σ t ∈ L.R) →
      S.properTime σ a b =
        ∫ (t : ℝ) in a..b, SingularityLab.Geometry.LorentzSpacetime.chartSpeed (fun s => ↑L.e (σ s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chron.trans_caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X}, S.Chron x y → S.Caus y z → S.Chron x z
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                        {p : X} →
                          {P : Sort u} →
                            {e : OpenPartialHomeomorph X E} →
                              {he : e ∈ atlas E X} →
                                {hp : p ∈ e.source} →
                                  {D : (S.metric e he).UNData (↑e p)} →
                                    {hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))} →
                                      {e' : OpenPartialHomeomorph X E} →
                                        {he' : e' ∈ atlas E X} →
                                          {hp' : p ∈ e'.source} →
                                            {D' : (S.metric e' he').UNData (↑e' p)} →
                                              {hT' :
                                                  ∀ y ∈ Metric.ball (↑e' p) D'.r,
                                                    S.ChartT e' he' y (S.timeField e' he' (↑e' p))} →
                                                { e := e, he := he, hp := hp, D := D, hT := hT } =
                                                    { e := e', he := he', hp := hp', D := D', hT := hT' } →
                                                  (e ≍ e' → D ≍ D' → P) → P
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          {motive : S.LCChart p → Sort u} →
                            (t : S.LCChart p) →
                              ((e : OpenPartialHomeomorph X E) →
                                  (he : e ∈ atlas E X) →
                                    (hp : p ∈ e.source) →
                                      (D : (S.metric e he).UNData (↑e p)) →
                                        (hT : ∀ y ∈ Metric.ball (↑e p) D.r, S.ChartT e he y (S.timeField e he (↑e p))) →
                                          motive { e := e, he := he, hp := hp, D := D, hT := hT }) →
                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.radial_vel_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x w : E},
  (1, x, w) ∈ (S.metric e he).flowDom →
    ∀ {s : ℝ},
      s ∈ Set.Icc 0 1 →
        (S.ChartT e he x w →
            S.ChartT e he ((S.metric e he).expC x (s • w)) ((fderiv ℝ ((S.metric e he).expC x) (s • w)) w)) ∧
          (S.ChartC e he x w →
            S.ChartC e he ((S.metric e he).expC x (s • w)) ((fderiv ℝ ((S.metric e he).expC x) (s • w)) w))
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.chron_of_relT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R → y ∈ L.R → L.RelT x y → S.Chron x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.e`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {p : X} → S.LCChart p → OpenPartialHomeomorph X E
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → ℕ
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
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
                            S.LCChart p →
                              {E' : Type u_1} →
                                [inst' : NormedAddCommGroup E'] →
                                  [inst'_1 : NormedSpace ℝ E'] →
                                    [inst'_2 : FiniteDimensional ℝ E'] →
                                      {X' : Type u_2} →
                                        [inst'_3 : TopologicalSpace X'] →
                                          [inst'_4 : ChartedSpace E' X'] →
                                            [inst'_5 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                              [inst'_6 : T2Space X'] →
                                                [inst'_7 : SecondCountableTopology X'] →
                                                  [inst'_8 : Fact (Module.finrank ℝ E' = 4)] →
                                                    {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                      {p' : X'} → S'.LCChart p' → Sort u
```

## 模块 `SingularityLab.Geometry.CausalSets`（47 项）

#### `SingularityLab.Geometry.LorentzSpacetime.IPast.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IPast A = {y | ∃ x ∈ A, S.Chron y x}
```

#### `SingularityLab.Geometry.LorentzSpacetime.EPast.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.EPast A = S.JPast A \ S.IPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), IsOpen (S.IFut A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.JPast_subset_closure_IPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.JPast A ⊆ closure (S.IPast A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IFut_JFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IFut (S.JFut A) = S.IFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.JPast`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A : Set X}, S.IsAchronal A → A ⊆ S.EFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IFut.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IFut A = {y | ∃ x ∈ A, S.Chron x y}
```

#### `SingularityLab.Geometry.LorentzSpacetime.JFut_subset_closure_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.JFut A ⊆ closure (S.IFut A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.JFut_IFut_subset`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.JFut (S.IFut A) ⊆ S.IFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IFut`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.JFut`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.EFut`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_isChronological`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.rev.IsChronological ↔ S.IsChronological
```

#### `SingularityLab.Geometry.LorentzSpacetime.IFut_IFut_subset`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IFut (S.IFut A) ⊆ S.IFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_chron_near_past`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), ∀ U ∈ nhds x, ∃ y ∈ U, S.Chron y x
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EPast.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_1} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A : Set X} (x : X) (motive : x ∈ S.IPast A → Prop)
  (x_1 : x ∈ S.IPast A), (∀ (y : X) (hy : y ∈ A) (hxy : S.Chron x y), motive ⋯) → motive x_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_isAchronal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A : Set X}, S.rev.IsAchronal A ↔ S.IsAchronal A
```

#### `SingularityLab.Geometry.LorentzSpacetime.EPast_subset_frontier`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.EPast A ⊆ frontier (S.IPast A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.JFut.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.JFut A = {y | ∃ x ∈ A, S.Caus x y}
```

#### `SingularityLab.Geometry.LorentzSpacetime.EFut_subset_frontier`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.EFut A ⊆ frontier (S.IFut A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.EFut.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.EFut A = S.JFut A \ S.IFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_closure_IFut_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), x ∈ closure (S.IFut {x})
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_JFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.JFut A = S.JPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.isAchronal_frontier_IPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IsAchronal (frontier (S.IPast A))
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_IPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), IsOpen (S.IPast A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IPast_subset_JPast.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_1} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X) (x : X) (motive : x ∈ S.IPast A → Prop)
  (x_1 : x ∈ S.IPast A), (∀ (x_2 : X) (hx : x_2 ∈ A) (h : S.Chron x x_2), motive ⋯) → motive x_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IFut_subset_JFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IFut A ⊆ S.JFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IPast`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.EPast`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsChronological`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.subset_JFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), A ⊆ S.JFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_IPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.IPast A = S.IFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_EPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.EPast A = S.EFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IPast_subset_JPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IPast A ⊆ S.JPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_chron_near`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), ∀ U ∈ nhds x, ∃ y ∈ U, S.Chron x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.subset_JPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), A ⊆ S.JPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.IFut A = S.IPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A B : Set X}, S.IsAchronal B → A ⊆ B → S.IsAchronal A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.IFut_subset_JFut.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_1} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X) (x : X) (motive : x ∈ S.IFut A → Prop)
  (x_1 : x ∈ S.IFut A), (∀ (x_2 : X) (hx : x_2 ∈ A) (h : S.Chron x_2 x), motive ⋯) → motive x_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.isAchronal_frontier_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.IsAchronal (frontier (S.IFut A))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A : Set X}, S.IsAchronal A → A ⊆ S.EPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.JPast.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.JPast A = {y | ∃ x ∈ A, S.Caus y x}
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_JPast`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.JPast A = S.JFut A
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_EFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (A : Set X), S.rev.EFut A = S.EPast A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsAchronal.subset_EFut.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_1} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {A : Set X} (x : X) (motive : x ∈ S.IFut A → Prop)
  (x_1 : x ∈ S.IFut A), (∀ (y : X) (hy : y ∈ A) (hyx : S.Chron y x), motive ⋯) → motive x_1
```

## 模块 `SingularityLab.Geometry.GeodesicCausal`（7 项）

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.radial_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R →
    y ∈ L.R →
      S.IsSpacetimeGeodesic (L.radialCurve x y) ((S.metric L.e ⋯).maxG (↑L.e x, L.D.Φ (↑L.e x) (↑L.e y))).2 ∧
        Set.Icc 0 1 ⊆ ((S.metric L.e ⋯).maxG (↑L.e x, L.D.Φ (↑L.e x) (↑L.e y))).2 ∧
          L.radialCurve x y 0 = x ∧
            L.radialCurve x y 1 = y ∧
              S.properTime (L.radialCurve x y) 0 1 =
                  SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e y) ∧
                ∀ s ∈ ((S.metric L.e ⋯).maxG (↑L.e x, L.D.Φ (↑L.e x) (↑L.e y))).2,
                  L.radialCurve x y s ∈ L.e.source ∧
                    ↑L.e (L.radialCurve x y s) = (S.metric L.e ⋯).expC (↑L.e x) (s • L.D.Φ (↑L.e x) (↑L.e y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.cCone_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ},
      t₀ ∈ I →
        S.CCone (γ t₀) (SingularityLab.Geometry.vel γ t₀) → ∀ t ∈ I, S.CCone (γ t) (SingularityLab.Geometry.vel γ t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.isFutureVec_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ},
      t₀ ∈ I →
        S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ ≤ 0 →
          SingularityLab.Geometry.vel γ t₀ ≠ 0 →
            S.IsFutureVec (γ t₀) (SingularityLab.Geometry.vel γ t₀) →
              ∀ t ∈ I, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.comp_affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {l : ℝ}, l ≠ 0 → ∀ (m : ℝ), S.IsSpacetimeGeodesic (fun s => γ (l * s + m)) ((fun s => l * s + m) ⁻¹' I)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.properTime_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      a ≤ b →
        Set.Icc a b ⊆ I →
          S.properTime γ a b = (b - a) * √(-S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) a)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.tCone_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ},
      t₀ ∈ I →
        S.TCone (γ t₀) (SingularityLab.Geometry.vel γ t₀) → ∀ t ∈ I, S.TCone (γ t) (SingularityLab.Geometry.vel γ t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.radialCurve`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → X → X → ℝ → X
```

## 模块 `SingularityLab.Geometry.StrongCausal`（12 项）

#### `SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt.not_chron_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X}, S.StronglyCausalAt p → ¬S.Chron p p
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausLen.caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X} {ℓ : ℝ}, S.CausLen x y ℓ → S.Caus x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.radRho_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x : X},
  x ∈ L.R → SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e x) = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.corner_improve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ₁ γ₂ : ℝ → X} {a m b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece S.CCone γ₁ a m →
    SingularityLab.Geometry.LorentzSpacetime.IsPiece S.CCone γ₂ m b →
      γ₁ m = γ₂ m →
        (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel γ₂ m ≠ c • SingularityLab.Geometry.vel γ₁ m) →
          ∃ a' ∈ Set.Ico a m,
            ∃ b' ∈ Set.Ioc m b,
              ∃ L,
                γ₁ a' ∈ L.R ∧
                  γ₂ b' ∈ L.R ∧
                    L.Rel (γ₁ a') (γ₂ b') ∧
                      S.properTime γ₁ a' m + S.properTime γ₂ m b' <
                        SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e (γ₁ a')) (↑L.e (γ₂ b'))
```

#### `SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.CausLen.trans`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ₁ ℓ₂ : ℝ},
  S.CausLen x y ℓ₁ → S.CausLen y z ℓ₂ → S.CausLen x z (ℓ₁ + ℓ₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.causLen_restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b → a ≤ s → s ≤ t → t ≤ b → S.CausLen (c s) (c t) (S.properTime c s t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausLen.refl`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (x : X), S.CausLen x x 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausLen.nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X} {ℓ : ℝ}, S.CausLen x y ℓ → 0 ≤ ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.causLen_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      a ≤ b →
        Set.Icc a b ⊆ I →
          (∀ t ∈ Set.Icc a b, S.CCone (γ t) (SingularityLab.Geometry.vel γ t)) →
            S.CausLen (γ a) (γ b) (S.properTime γ a b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.causLen_of_rel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R → y ∈ L.R → L.Rel x y → S.CausLen x y (SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausLen`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → ℝ → Prop
```

## 模块 `SingularityLab.Geometry.MaxGeodesic`（52 项）

#### `SingularityLab.Geometry.LorentzSpacetime.greedy_chain`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {L : (x : X) → S.LCChart x} {V V' : X → Set X} {F : Finset X},
  (∀ i ∈ F, IsOpen (V i)) →
    (∀ i ∈ F, closure (V i) ⊆ V' i) →
      (∀ i ∈ F,
          ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R) →
        (∀ i ∈ F, V' i ⊆ (L i).R) →
          ∀ {c : ℝ → X} {a b : ℝ},
            S.IsCausalCurve c a b →
              ∀ (n : ℕ),
                ∀ G ⊆ F,
                  G.card ≤ n →
                    ∀ a' ∈ Set.Icc a b,
                      (∀ t ∈ Set.Icc a' b, c t ∈ ⋃ i ∈ G, V i) →
                        ∃ m τ ι,
                          m ≤ G.card ∧
                            τ 0 = a' ∧
                              τ m = b ∧
                                (∀ j < m, τ j ≤ τ (j + 1)) ∧
                                  ∀ j < m,
                                    ι j ∈ G ∧
                                      c (τ j) ∈ closure (V (ι j)) ∧
                                        c (τ (j + 1)) ∈ closure (V (ι j)) ∧
                                          ∀ t ∈ Set.Icc (τ j) (τ (j + 1)), c t ∈ (L (ι j)).R
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.continuousOn_val`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (p q : X)
  (κ : Fin C.F.card → ↥C.F), ContinuousOn (C.val p κ) (C.Ch p q κ)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (L : (x : X) → S.LCChart x) (V V' : X → Set X)
  (F : Finset X) (hFK : ∀ i ∈ F, i ∈ K) (hcov : K ⊆ ⋃ i ∈ F, V i) (hVo : ∀ i ∈ F, IsOpen (V i))
  (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i) (hVc : ∀ i ∈ F, IsCompact (closure (V i))) (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R)
  (hsc :
    ∀ i ∈ F,
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R)
  (L_1 : (x : X) → S.LCChart x) (V_1 V'_1 : X → Set X) (F_1 : Finset X) (hFK_1 : ∀ i ∈ F_1, i ∈ K)
  (hcov_1 : K ⊆ ⋃ i ∈ F_1, V_1 i) (hVo_1 : ∀ i ∈ F_1, IsOpen (V_1 i)) (hVV'_1 : ∀ i ∈ F_1, closure (V_1 i) ⊆ V'_1 i)
  (hVc_1 : ∀ i ∈ F_1, IsCompact (closure (V_1 i))) (hV'R_1 : ∀ i ∈ F_1, V'_1 i ⊆ (L_1 i).R)
  (hsc_1 :
    ∀ i ∈ F_1,
      ∀ (c : ℝ → X) (a b : ℝ),
        S.IsCausalCurve c a b → c a ∈ V'_1 i → c b ∈ V'_1 i → ∀ t ∈ Set.Icc a b, c t ∈ (L_1 i).R),
  ({ L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov, hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
        hsc := hsc } =
      { L := L_1, V := V_1, V' := V'_1, F := F_1, hFK := hFK_1, hcov := hcov_1, hVo := hVo_1, hVV' := hVV'_1,
        hVc := hVc_1, hV'R := hV'R_1, hsc := hsc_1 }) =
    (L = L_1 ∧ V = V_1 ∧ V' = V'_1 ∧ F = F_1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt_isCausalCurve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} {v : E} {T : ℝ},
  0 < T →
    T ∈ S.geodDom p v →
      S.CCone (S.geodAt p v 0) (SingularityLab.Geometry.vel (S.geodAt p v) 0) →
        (∀ t ∈ Set.Icc 0 T, S.CCone (S.geodAt p v t) (SingularityLab.Geometry.vel (S.geodAt p v) t)) ∧
          Set.Icc 0 T ⊆ S.geodDom p v ∧ S.IsCausalCurve (S.geodAt p v) 0 T
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.continuousOn_g`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p),
  ContinuousOn (fun q => (S.metric L.e ⋯).g (↑L.e q.1)) (L.R ×ˢ L.R)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.F`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {K : Set X} → S.CausalCover K → Finset X
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.dist_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {p : X} {κ : Fin C.F.card → ↥C.F}
  {x : ℕ → X} {j : ℕ} {i : X},
  C.idx p κ j = i →
    C.dist p κ x j =
      SingularityLab.Geometry.LorentzSpacetime.radRho (C.L i).D (↑(C.L i).e (x j)) (↑(C.L i).e (x (j + 1)))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          {K : Set X} →
                            {t : S.CausalCover K} →
                              {E' : Type u_1} →
                                {inst' : NormedAddCommGroup E'} →
                                  {inst'_1 : NormedSpace ℝ E'} →
                                    {inst'_2 : FiniteDimensional ℝ E'} →
                                      {X' : Type u_2} →
                                        {inst'_3 : TopologicalSpace X'} →
                                          {inst'_4 : ChartedSpace E' X'} →
                                            {inst'_5 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                              {inst'_6 : T2Space X'} →
                                                {inst'_7 : SecondCountableTopology X'} →
                                                  {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                    {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                      {K' : Set X'} →
                                                        {t' : S'.CausalCover K'} →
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
                                                                                  K ≍ K' →
                                                                                    t ≍ t' →
                                                                                      SingularityLab.Geometry.LorentzSpacetime.CausalCover.noConfusionType
                                                                                        P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.V`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {K : Set X} → S.CausalCover K → X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.Ch`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} → (C : S.CausalCover K) → X → X → (Fin C.F.card → ↥C.F) → Set (ℕ → X)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} →
                          {motive : S.CausalCover K → Sort u} →
                            (t : S.CausalCover K) →
                              ((L : (x : X) → S.LCChart x) →
                                  (V V' : X → Set X) →
                                    (F : Finset X) →
                                      (hFK : ∀ i ∈ F, i ∈ K) →
                                        (hcov : K ⊆ ⋃ i ∈ F, V i) →
                                          (hVo : ∀ i ∈ F, IsOpen (V i)) →
                                            (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i) →
                                              (hVc : ∀ i ∈ F, IsCompact (closure (V i))) →
                                                (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R) →
                                                  (hsc :
                                                      ∀ i ∈ F,
                                                        ∀ (c : ℝ → X) (a b : ℝ),
                                                          S.IsCausalCurve c a b →
                                                            c a ∈ V' i →
                                                              c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R) →
                                                    motive
                                                      { L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov,
                                                        hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
                                                        hsc := hsc }) →
                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.realize_suffix`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {p q : X}
  {κ : Fin C.F.card → ↥C.F} {x : ℕ → X},
  x ∈ C.Ch p q κ → ∀ k ≤ C.F.card, S.CausLen (x k) (x C.F.card) (∑ j ∈ Finset.Ico k C.F.card, C.dist p κ x j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.idx.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (x₀ : X)
  (κ : Fin C.F.card → ↥C.F) (j : ℕ), C.idx x₀ κ j = if h : j < C.F.card then ↑(κ ⟨j, h⟩) else x₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.dist.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (x₀ : X)
  (κ : Fin C.F.card → ↥C.F) (x : ℕ → X) (j : ℕ),
  C.dist x₀ κ x j =
    SingularityLab.Geometry.LorentzSpacetime.radRho (C.L (C.idx x₀ κ j)).D (↑(C.L (C.idx x₀ κ j)).e (x j))
      (↑(C.L (C.idx x₀ κ j)).e (x (j + 1)))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hV'R`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K),
  ∀ i ∈ self.F, self.V' i ⊆ (self.L i).R
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.continuousOn_radRho`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p),
  ContinuousOn (fun q => SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e q.1) (↑L.e q.2)) (L.R ×ˢ L.R)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.isClosed_rel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {C : Set X},
  IsClosed C → C ⊆ L.R → IsClosed {q | q.1 ∈ C ∧ q.2 ∈ C ∧ L.Rel q.1 q.2}
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.val`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} → (C : S.CausalCover K) → X → (Fin C.F.card → ↥C.F) → (ℕ → X) → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_split`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s : ℝ},
  S.IsCausalCurve c a b → s ∈ Set.Icc a b → S.properTime c a b = S.properTime c a s + S.properTime c s b
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.rec`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} →
                          {motive : S.CausalCover K → Sort u} →
                            ((L : (x : X) → S.LCChart x) →
                                (V V' : X → Set X) →
                                  (F : Finset X) →
                                    (hFK : ∀ i ∈ F, i ∈ K) →
                                      (hcov : K ⊆ ⋃ i ∈ F, V i) →
                                        (hVo : ∀ i ∈ F, IsOpen (V i)) →
                                          (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i) →
                                            (hVc : ∀ i ∈ F, IsCompact (closure (V i))) →
                                              (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R) →
                                                (hsc :
                                                    ∀ i ∈ F,
                                                      ∀ (c : ℝ → X) (a b : ℝ),
                                                        S.IsCausalCurve c a b →
                                                          c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R) →
                                                  motive
                                                    { L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov,
                                                      hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
                                                      hsc := hsc }) →
                              (t : S.CausalCover K) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.chain_bounds`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {τ : ℕ → ℝ} {m : ℕ}, (∀ j < m, τ j ≤ τ (j + 1)) → ∀ j ≤ m, τ 0 ≤ τ j ∧ τ j ≤ τ m
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover`

other；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Type (max u_1 u_2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.continuousOn_Φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p),
  ContinuousOn (fun q => L.D.Φ (↑L.e q.1) (↑L.e q.2)) (L.R ×ˢ L.R)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p q : X},
  S.Chron p q →
    ∀ {K : Set X},
      IsCompact K →
        (∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a = p → c b = q → ∀ t ∈ Set.Icc a b, c t ∈ K) →
          (∀ x ∈ K, S.StronglyCausalAt x) →
            ∃ v T,
              0 < T ∧
                T ∈ S.geodDom p v ∧
                  S.geodAt p v T = q ∧
                    (∀ t ∈ Set.Icc 0 T, S.TCone (S.geodAt p v t) (SingularityLab.Geometry.vel (S.geodAt p v) t)) ∧
                      ∀ (c : ℝ → X) (a b : ℝ),
                        S.IsCausalCurve c a b → c a = p → c b = q → S.properTime c a b ≤ S.properTime (S.geodAt p v) 0 T
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hVo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K),
  ∀ i ∈ self.F, IsOpen (self.V i)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hVV'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K),
  ∀ i ∈ self.F, closure (self.V i) ⊆ self.V' i
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.idx_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (x₀ : X)
  (κ : Fin C.F.card → ↥C.F) {j : ℕ}, j < C.F.card → C.idx x₀ κ j ∈ C.F
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} →
                          {motive : S.CausalCover K → Sort u} →
                            (t : S.CausalCover K) →
                              ((L : (x : X) → S.LCChart x) →
                                  (V V' : X → Set X) →
                                    (F : Finset X) →
                                      (hFK : ∀ i ∈ F, i ∈ K) →
                                        (hcov : K ⊆ ⋃ i ∈ F, V i) →
                                          (hVo : ∀ i ∈ F, IsOpen (V i)) →
                                            (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i) →
                                              (hVc : ∀ i ∈ F, IsCompact (closure (V i))) →
                                                (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R) →
                                                  (hsc :
                                                      ∀ i ∈ F,
                                                        ∀ (c : ℝ → X) (a b : ℝ),
                                                          S.IsCausalCurve c a b →
                                                            c a ∈ V' i →
                                                              c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R) →
                                                    motive
                                                      { L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov,
                                                        hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
                                                        hsc := hsc }) →
                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} [inst_9 : SizeOf E] [inst_10 : SizeOf X]
  [inst_11 : (a : X) → SizeOf (K a)] (L : (x : X) → S.LCChart x) (V V' : X → Set X) (F : Finset X)
  (hFK : ∀ i ∈ F, i ∈ K) (hcov : K ⊆ ⋃ i ∈ F, V i) (hVo : ∀ i ∈ F, IsOpen (V i)) (hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i)
  (hVc : ∀ i ∈ F, IsCompact (closure (V i))) (hV'R : ∀ i ∈ F, V' i ⊆ (L i).R)
  (hsc :
    ∀ i ∈ F,
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R),
  sizeOf
      { L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov, hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
        hsc := hsc } =
    1 + sizeOf F
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_causalCover`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X},
  IsCompact K → (∀ x ∈ K, S.StronglyCausalAt x) → Nonempty (S.CausalCover K)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.chain_of_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {p q : X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b →
    c a = p → c b = q → (∀ t ∈ Set.Icc a b, c t ∈ K) → ∃ κ, ∃ x ∈ C.Ch p q κ, S.properTime c a b ≤ C.val p κ x
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hFK`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K), ∀ i ∈ self.F, i ∈ K
```

#### `SingularityLab.Geometry.LorentzSpacetime.glue_step`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p q x₀ : X} (Lc : S.LCChart x₀) {y z : X},
  y ∈ Lc.R →
    z ∈ Lc.R →
      Lc.Rel y z →
        z ≠ y →
          ∀ {v : E} {T P s : ℝ},
            0 ≤ T →
              T ∈ S.geodDom p v →
                S.geodAt p v T = y →
                  S.properTime (S.geodAt p v) 0 T = P →
                    (0 < T → S.CCone (S.geodAt p v 0) (SingularityLab.Geometry.vel (S.geodAt p v) 0)) →
                      S.CausLen z q s →
                        (∀ (ℓ : ℝ),
                            S.CausLen p q ℓ →
                              ℓ ≤ P + SingularityLab.Geometry.LorentzSpacetime.radRho Lc.D (↑Lc.e y) (↑Lc.e z) + s) →
                          ∃ v' T',
                            0 < T' ∧
                              T' ∈ S.geodDom p v' ∧
                                S.geodAt p v' T' = z ∧
                                  S.properTime (S.geodAt p v') 0 T' =
                                      P + SingularityLab.Geometry.LorentzSpacetime.radRho Lc.D (↑Lc.e y) (↑Lc.e z) ∧
                                    S.CCone (S.geodAt p v' 0) (SingularityLab.Geometry.vel (S.geodAt p v') 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.realize_prefix`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {p q : X}
  {κ : Fin C.F.card → ↥C.F} {x : ℕ → X},
  x ∈ C.Ch p q κ → ∀ k ≤ C.F.card, S.CausLen (x 0) (x k) (∑ j ∈ Finset.range k, C.dist p κ x j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.V'`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {K : Set X} → S.CausalCover K → X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {K : Set X} → S.CausalCover K → ℕ
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hcov`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K), K ⊆ ⋃ i ∈ self.F, self.V i
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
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
                          {K : Set X} →
                            S.CausalCover K →
                              {E' : Type u_1} →
                                [inst' : NormedAddCommGroup E'] →
                                  [inst'_1 : NormedSpace ℝ E'] →
                                    [inst'_2 : FiniteDimensional ℝ E'] →
                                      {X' : Type u_2} →
                                        [inst'_3 : TopologicalSpace X'] →
                                          [inst'_4 : ChartedSpace E' X'] →
                                            [inst'_5 :
                                                HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                              [inst'_6 : T2Space X'] →
                                                [inst'_7 : SecondCountableTopology X'] →
                                                  [inst'_8 : Fact (Module.finrank ℝ E' = 4)] →
                                                    {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                      {K' : Set X'} → S'.CausalCover K' → Sort u
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.isCompact_Ch`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (p q : X)
  (κ : Fin C.F.card → ↥C.F), IsCompact (C.Ch p q κ)
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_chain`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b →
    ∀ {τ : ℕ → ℝ} {m : ℕ},
      τ 0 = a →
        τ m = b →
          (∀ j < m, τ j ≤ τ (j + 1)) → S.properTime c a b = ∑ j ∈ Finset.range m, S.properTime c (τ j) (τ (j + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.L`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} → S.CausalCover K → (x : X) → S.LCChart x
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.val.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (p : X) (κ : Fin C.F.card → ↥C.F)
  (x : ℕ → X), C.val p κ x = ∑ j ∈ Finset.range C.F.card, C.dist p κ x j
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} →
                          (L : (x : X) → S.LCChart x) →
                            (V V' : X → Set X) →
                              (F : Finset X) →
                                (∀ i ∈ F, i ∈ K) →
                                  K ⊆ ⋃ i ∈ F, V i →
                                    (∀ i ∈ F, IsOpen (V i)) →
                                      (∀ i ∈ F, closure (V i) ⊆ V' i) →
                                        (∀ i ∈ F, IsCompact (closure (V i))) →
                                          (∀ i ∈ F, V' i ⊆ (L i).R) →
                                            (∀ i ∈ F,
                                                ∀ (c : ℝ → X) (a b : ℝ),
                                                  S.IsCausalCurve c a b →
                                                    c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R) →
                                              S.CausalCover K
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hVc`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K),
  ∀ i ∈ self.F, IsCompact (closure (self.V i))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.Ch.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) (p q : X)
  (κ : Fin C.F.card → ↥C.F),
  C.Ch p q κ =
    {x |
      x 0 = p ∧
        (∀ (k : ℕ), C.F.card ≤ k → x k = q) ∧
          ∀ j < C.F.card,
            x j ∈ closure (C.V (C.idx p κ j)) ∧
              x (j + 1) ∈ closure (C.V (C.idx p κ j)) ∧ (C.L (C.idx p κ j)).Rel (x j) (x (j + 1))}
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.hsc`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (self : S.CausalCover K),
  ∀ i ∈ self.F,
    ∀ (c : ℝ → X) (a b : ℝ),
      S.IsCausalCurve c a b → c a ∈ self.V' i → c b ∈ self.V' i → ∀ t ∈ Set.Icc a b, c t ∈ (self.L i).R
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.idx`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} → (C : S.CausalCover K) → X → (Fin C.F.card → ↥C.F) → ℕ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.dist`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {K : Set X} → (C : S.CausalCover K) → X → (Fin C.F.card → ↥C.F) → (ℕ → X) → ℕ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {X : Type u_2} {inst_3 : TopologicalSpace X} {inst_4 : ChartedSpace E X}
  {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} {inst_6 : T2Space X}
  {inst_7 : SecondCountableTopology X} {inst_8 : Fact (Module.finrank ℝ E = 4)}
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} {L : (x : X) → S.LCChart x} {V V' : X → Set X}
  {F : Finset X} {hFK : ∀ i ∈ F, i ∈ K} {hcov : K ⊆ ⋃ i ∈ F, V i} {hVo : ∀ i ∈ F, IsOpen (V i)}
  {hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i} {hVc : ∀ i ∈ F, IsCompact (closure (V i))} {hV'R : ∀ i ∈ F, V' i ⊆ (L i).R}
  {hsc :
    ∀ i ∈ F,
      ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R}
  {L_1 : (x : X) → S.LCChart x} {V_1 V'_1 : X → Set X} {F_1 : Finset X} {hFK_1 : ∀ i ∈ F_1, i ∈ K}
  {hcov_1 : K ⊆ ⋃ i ∈ F_1, V_1 i} {hVo_1 : ∀ i ∈ F_1, IsOpen (V_1 i)} {hVV'_1 : ∀ i ∈ F_1, closure (V_1 i) ⊆ V'_1 i}
  {hVc_1 : ∀ i ∈ F_1, IsCompact (closure (V_1 i))} {hV'R_1 : ∀ i ∈ F_1, V'_1 i ⊆ (L_1 i).R}
  {hsc_1 :
    ∀ i ∈ F_1,
      ∀ (c : ℝ → X) (a b : ℝ),
        S.IsCausalCurve c a b → c a ∈ V'_1 i → c b ∈ V'_1 i → ∀ t ∈ Set.Icc a b, c t ∈ (L_1 i).R},
  { L := L, V := V, V' := V', F := F, hFK := hFK, hcov := hcov, hVo := hVo, hVV' := hVV', hVc := hVc, hV'R := hV'R,
        hsc := hsc } =
      { L := L_1, V := V_1, V' := V'_1, F := F_1, hFK := hFK_1, hcov := hcov_1, hVo := hVo_1, hVV' := hVV'_1,
        hVc := hVc_1, hV'R := hV'R_1, hsc := hsc_1 } →
    L = L_1 ∧ V = V_1 ∧ V' = V'_1 ∧ F = F_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mem_R`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {p q : X}
  {κ : Fin C.F.card → ↥C.F} {x : ℕ → X},
  x ∈ C.Ch p q κ → ∀ {j : ℕ}, j < C.F.card → x j ∈ (C.L (C.idx p κ j)).R ∧ x (j + 1) ∈ (C.L (C.idx p κ j)).R
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.step_bound`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {K : Set X} (C : S.CausalCover K) {i : X},
  i ∈ C.F →
    ∀ {c : ℝ → X} {a b s t : ℝ},
      S.IsCausalCurve c a b →
        a ≤ s →
          s ≤ t →
            t ≤ b →
              (∀ u ∈ Set.Icc s t, c u ∈ (C.L i).R) →
                (C.L i).Rel (c s) (c t) ∧
                  S.properTime c s t ≤
                    SingularityLab.Geometry.LorentzSpacetime.radRho (C.L i).D (↑(C.L i).e (c s)) (↑(C.L i).e (c t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.CausalCover.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                        {K : Set X} →
                          {P : Sort u} →
                            {L : (x : X) → S.LCChart x} →
                              {V V' : X → Set X} →
                                {F : Finset X} →
                                  {hFK : ∀ i ∈ F, i ∈ K} →
                                    {hcov : K ⊆ ⋃ i ∈ F, V i} →
                                      {hVo : ∀ i ∈ F, IsOpen (V i)} →
                                        {hVV' : ∀ i ∈ F, closure (V i) ⊆ V' i} →
                                          {hVc : ∀ i ∈ F, IsCompact (closure (V i))} →
                                            {hV'R : ∀ i ∈ F, V' i ⊆ (L i).R} →
                                              {hsc :
                                                  ∀ i ∈ F,
                                                    ∀ (c : ℝ → X) (a b : ℝ),
                                                      S.IsCausalCurve c a b →
                                                        c a ∈ V' i → c b ∈ V' i → ∀ t ∈ Set.Icc a b, c t ∈ (L i).R} →
                                                {L' : (x : X) → S.LCChart x} →
                                                  {V'_1 V'' : X → Set X} →
                                                    {F' : Finset X} →
                                                      {hFK' : ∀ i ∈ F', i ∈ K} →
                                                        {hcov' : K ⊆ ⋃ i ∈ F', V'_1 i} →
                                                          {hVo' : ∀ i ∈ F', IsOpen (V'_1 i)} →
                                                            {hVV'' : ∀ i ∈ F', closure (V'_1 i) ⊆ V'' i} →
                                                              {hVc' : ∀ i ∈ F', IsCompact (closure (V'_1 i))} →
                                                                {hV'R' : ∀ i ∈ F', V'' i ⊆ (L' i).R} →
                                                                  {hsc' :
                                                                      ∀ i ∈ F',
                                                                        ∀ (c : ℝ → X) (a b : ℝ),
                                                                          S.IsCausalCurve c a b →
                                                                            c a ∈ V'' i →
                                                                              c b ∈ V'' i →
                                                                                ∀ t ∈ Set.Icc a b, c t ∈ (L' i).R} →
                                                                    { L := L, V := V, V' := V', F := F, hFK := hFK,
                                                                          hcov := hcov, hVo := hVo, hVV' := hVV',
                                                                          hVc := hVc, hV'R := hV'R, hsc := hsc } =
                                                                        { L := L', V := V'_1, V' := V'', F := F',
                                                                          hFK := hFK', hcov := hcov', hVo := hVo',
                                                                          hVV' := hVV'', hVc := hVc', hV'R := hV'R',
                                                                          hsc := hsc' } →
                                                                      (L ≍ L' → V ≍ V'_1 → V' ≍ V'' → F ≍ F' → P) → P
```

## 模块 `SingularityLab.Geometry.ChronStrong`（40 项）

#### `SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.reverse`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X} {D : Set ℝ},
  S.IsMaximalSpacetimeGeodesic G D → S.rev.IsMaximalSpacetimeGeodesic (fun u => G (-u)) ((fun u => -u) ⁻¹' D)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.OB`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → ℝ → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.JBar`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set (X × X)
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_chronological_of_jbar`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X}, S.Chron x y → (y, x) ∈ S.JBar → ¬S.IsChronological
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.OB_sub_CB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) (ρ : ℝ), L.OB ρ ⊆ L.CB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_of_mapClusterPt'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} [inst : TopologicalSpace α] {C : Set α},
  IsClosed C → ∀ {u : ℕ → α} {z : α}, MapClusterPt z Filter.atTop u → (∀ᶠ (n : ℕ) in Filter.atTop, u n ∈ C) → z ∈ C
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.last_entry`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  ρ < L.D.r →
    ∀ {c : ℝ → X} {a b : ℝ},
      a ≤ b →
        ContinuousOn c (Set.Icc a b) →
          c a ∉ L.OB ρ → c b ∈ L.OB ρ → ∃ t ∈ Set.Ico a b, c t ∈ L.SB ρ ∧ ∀ u ∈ Set.Icc t b, c u ∈ L.CB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPiece.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} {γ : ℝ → X} {a b : ℝ},
  SingularityLab.Geometry.LorentzSpacetime.IsPiece K γ a b →
    ∀ (m : ℝ),
      (∀ (x : X) (v : E) (l : ℝ), 0 < l → K x v → K x (l • v)) →
        SingularityLab.Geometry.LorentzSpacetime.IsPiece K (fun u => γ (u + m)) (a - m) (b - m)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_of_mapClusterPt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} [inst : TopologicalSpace α] {C : Set α},
  IsClosed C → ∀ {u : ℕ → α} {z : α}, MapClusterPt z Filter.atTop u → (∀ (n : ℕ), u n ∈ C) → z ∈ C
```

#### `SingularityLab.Geometry.LorentzSpacetime.mapClusterPt_snd`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} {β : Type u_4} [inst : TopologicalSpace α] [inst_1 : TopologicalSpace β] {u : ℕ → α × β} {z : α × β},
  MapClusterPt z Filter.atTop u → MapClusterPt z.2 Filter.atTop fun n => (u n).2
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_cCone_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X} {t : ℝ},
  S.CCone (G (-t)) (SingularityLab.Geometry.vel G (-t)) →
    S.rev.CCone ((fun u => G (-u)) t) (SingularityLab.Geometry.vel (fun u => G (-u)) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mapClusterPt_fst`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} {β : Type u_4} [inst : TopologicalSpace α] [inst_1 : TopologicalSpace β] {u : ℕ → α × β} {z : α × β},
  MapClusterPt z Filter.atTop u → MapClusterPt z.1 Filter.atTop fun n => (u n).1
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_isSpacetimeGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {I : Set ℝ},
  S.rev.IsSpacetimeGeodesic γ I ↔ S.IsSpacetimeGeodesic γ I
```

#### `SingularityLab.Geometry.LorentzSpacetime.jbar_initial`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    ∀ {p : X},
      ¬S.StronglyCausalAt p →
        ∃ G D ts tr,
          S.IsMaximalSpacetimeGeodesic G D ∧
            (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) ∧
              (∀ t ∈ D, S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) ∧
                ts ∈ D ∧ tr ∈ D ∧ ts < 0 ∧ 0 < tr ∧ G 0 = p ∧ (G tr, G ts) ∈ S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.caus_mem_jbar`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X}, S.Caus x y → (x, y) ∈ S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.first_exit`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  ρ < L.D.r →
    ∀ {c : ℝ → X} {a b : ℝ},
      a ≤ b →
        ContinuousOn c (Set.Icc a b) →
          c a ∈ L.OB ρ → c b ∉ L.OB ρ → ∃ t ∈ Set.Ioc a b, c t ∈ L.SB ρ ∧ ∀ u ∈ Set.Icc a t, c u ∈ L.CB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X),
  S.StronglyCausalAt p =
    ∀ U ∈ nhds p,
      ∃ V ∈ nhds p,
        V ⊆ U ∧ ∀ (c : ℝ → X) (a b : ℝ), S.IsCausalCurve c a b → c a ∈ V → c b ∈ V → ∀ t ∈ Set.Icc a b, c t ∈ U
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.OB_mem_nhds`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ}, 0 < ρ → L.OB ρ ∈ nhds p
```

#### `SingularityLab.Geometry.LorentzSpacetime.jbar_propagate`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    ∀ {G : ℝ → X} {D : Set ℝ},
      S.IsMaximalSpacetimeGeodesic G D →
        (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
          ∀ {s t : ℝ},
            s ∈ D →
              t ∈ D → s < t → (G t, G s) ∈ S.JBar → ∃ δ > 0, t + δ ∈ D ∧ ∀ t' ∈ Set.Icc t (t + δ), (G t', G s) ∈ S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.isCompact_SB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ}, ρ < L.D.r → IsCompact (L.SB ρ)
```

#### `SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_null_conj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    (∀ (G : ℝ → X) (D : Set ℝ),
        S.IsMaximalSpacetimeGeodesic G D →
          (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
            (∀ t ∈ D, S.gA G (SingularityLab.Geometry.vel G) (SingularityLab.Geometry.vel G) t = 0) →
              ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁) →
      ∀ (p : X), S.StronglyCausalAt p
```

#### `SingularityLab.Geometry.LorentzSpacetime.mapClusterPt_prod_left`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} {β : Type u_4} [inst : TopologicalSpace α] [inst_1 : TopologicalSpace β] {x : ℕ → α} {u : ℕ → β}
  {p : α} {z : β},
  Filter.Tendsto x Filter.atTop (nhds p) →
    MapClusterPt z Filter.atTop u → MapClusterPt (p, z) Filter.atTop fun n => (x n, u n)
```

#### `SingularityLab.Geometry.LorentzSpacetime.JBar.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), S.JBar = closure {q | S.Caus q.1 q.2}
```

#### `SingularityLab.Geometry.LorentzSpacetime.isClosed_jbar`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, IsClosed S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.isCompact_CB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ}, ρ < L.D.r → IsCompact (L.CB ρ)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.isOpen_OB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) (ρ : ℝ), IsOpen (L.OB ρ)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.CB`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → ℝ → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.SB_sub_CB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) (ρ : ℝ), L.SB ρ ⊆ L.CB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.SB_center_ne`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  0 < ρ → ρ < L.D.r → ∀ {x : X}, x ∈ L.SB ρ → x ≠ p
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.extend`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X} {D : Set ℝ},
  S.IsMaximalSpacetimeGeodesic G D →
    ∀ {ψ : ℝ → X} {J : Set ℝ},
      S.IsSpacetimeGeodesic ψ J →
        ∀ {t₂ : ℝ},
          t₂ ∈ J →
            t₂ ∈ D →
              ψ t₂ = G t₂ → SingularityLab.Geometry.vel ψ t₂ = SingularityLab.Geometry.vel G t₂ → J ⊆ D ∧ Set.EqOn ψ G J
```

#### `SingularityLab.Geometry.LorentzSpacetime.mapClusterPt_prod_right`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} {β : Type u_4} [inst : TopologicalSpace α] [inst_1 : TopologicalSpace β] {x : ℕ → α} {u : ℕ → β}
  {p : α} {z : β},
  Filter.Tendsto x Filter.atTop (nhds p) →
    MapClusterPt z Filter.atTop u → MapClusterPt (z, p) Filter.atTop fun n => (u n, x n)
```

#### `SingularityLab.Geometry.LorentzSpacetime.vel_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] (σ : ℝ → X) (m t : ℝ),
  SingularityLab.Geometry.vel (fun u => σ (u + m)) t = SingularityLab.Geometry.vel σ (t + m)
```

#### `SingularityLab.Geometry.LorentzSpacetime.jbar_left`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X}, S.Caus x y → (y, z) ∈ S.JBar → (x, z) ∈ S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.CB_sub_R`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ}, ρ < L.D.r → L.CB ρ ⊆ L.R
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.not_mem_OB_of_SB`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  ρ < L.D.r → ∀ {x : X}, x ∈ L.SB ρ → x ∉ L.OB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.closedBall_sub`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  ρ < L.D.r → Metric.closedBall (↑L.e p) ρ ⊆ L.e.target
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.SB`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {p : X} → S.LCChart p → ℝ → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.relT_of_radRho_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R → L.Rel x y → 0 < SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e y) → L.RelT x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.rev_jbar`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X}, (x, y) ∈ S.rev.JBar ↔ (y, x) ∈ S.JBar
```

#### `SingularityLab.Geometry.LorentzSpacetime.caus_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      a ≤ b →
        Set.Icc a b ⊆ I → (∀ t ∈ Set.Icc a b, S.CCone (γ t) (SingularityLab.Geometry.vel γ t)) → S.Caus (γ a) (γ b)
```

## 模块 `SingularityLab.Geometry.GeodesicInext`（2 项）

#### `SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.no_past_end`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X} {D : Set ℝ},
  S.IsMaximalSpacetimeGeodesic G D →
    ∀ {t₀ : ℝ},
      t₀ ∈ D → SingularityLab.Geometry.vel G t₀ ≠ 0 → ∀ (p : X), ¬∀ U ∈ nhds p, ∃ T ∈ D, ∀ t ∈ D, t ≤ T → G t ∈ U
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic.no_future_end`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {G : ℝ → X} {D : Set ℝ},
  S.IsMaximalSpacetimeGeodesic G D →
    ∀ {t₀ : ℝ},
      t₀ ∈ D → SingularityLab.Geometry.vel G t₀ ≠ 0 → ∀ (p : X), ¬∀ U ∈ nhds p, ∃ T ∈ D, ∀ t ∈ D, T ≤ t → G t ∈ U
```

## 模块 `SingularityLab.Geometry.CausalRay`（42 项）

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop},
  SingularityLab.Geometry.LorentzSpacetime.ConeScale K →
    ∀ {c : ℝ → X},
      SingularityLab.Geometry.LorentzSpacetime.PastRay K c →
        ∀ {s : ℝ}, s ≤ 0 → SingularityLab.Geometry.LorentzSpacetime.PastRay K fun t => c (t + s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.eventually_not_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextCausal c →
    (∀ (p : X), S.StronglyCausalAt p) → ∀ {Q : Set X}, IsCompact Q → ∀ᶠ (t : ℝ) in Filter.atBot, c t ∉ Q
```

#### `SingularityLab.Geometry.LorentzSpacetime.ConeScale`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → {X : Type u_2} → (X → E → Prop) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL.chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X} {ℓ : ℝ}, S.TL x y ℓ → S.Chron x y
```

#### `SingularityLab.Geometry.LorentzSpacetime.appendRay.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} (κ : ℝ → X) (a b : ℝ) (c : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c t = if t ≤ a - b then c (t - (a - b)) else κ (t + b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL.trans`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ₁ ℓ₂ : ℝ},
  S.TL x y ℓ₁ → S.TL y z ℓ₂ → S.TL x z (ℓ₁ + ℓ₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.appendRay_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {κ c : ℝ → X} {a b : ℝ},
  a < b → SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c 0 = κ b
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  SingularityLab.Geometry.LorentzSpacetime.PastRay S.TCone c → ∀ {s t : ℝ}, s < t → t ≤ 0 → S.Chron (c s) (c t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.exists_not_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextCausal c → (∀ (p : X), S.StronglyCausalAt p) → ∀ {Q : Set X}, IsCompact Q → ∀ (T : ℝ), ∃ t ≤ T, c t ∉ Q
```

#### `SingularityLab.Geometry.LorentzSpacetime.appendRay`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → (ℝ → X) → ℝ → ℝ → (ℝ → X) → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike.curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextTimelike c → ∀ {a : ℝ}, a < 0 → S.IsTimelikeCurve c a 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeCurve.reparam`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {a' b' : ℝ},
      a' < b' →
        ∃ c',
          S.IsTimelikeCurve c' a' b' ∧
            c' a' = c a ∧
              c' b' = c b ∧
                (∀ t ∈ Set.Icc a' b', ∃ s ∈ Set.Icc a b, c' t = c s) ∧ S.properTime c' a' b' = S.properTime c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneScale_cCone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), SingularityLab.Geometry.LorentzSpacetime.ConeScale S.CCone
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextCausal c → ∀ {a : ℝ}, a < 0 → S.IsCausalCurve c a 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL_of_chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X}, S.Chron x y → S.TL x y 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  SingularityLab.Geometry.LorentzSpacetime.PastRay S.CCone c → ∀ {s t : ℝ}, s ≤ t → t ≤ 0 → S.Caus (c s) (c t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.tendsto_cocompact`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextCausal c →
    (∀ (p : X), S.StronglyCausalAt p) → Filter.Tendsto (fun n => c (-↑n)) Filter.atTop (Filter.cocompact X)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal.not_frequently`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.IsPastInextCausal c →
    (∀ (p : X), S.StronglyCausalAt p) → ∀ (p : X), ¬∀ U ∈ nhds p, ∃ᶠ (t : ℝ) in Filter.atBot, c t ∈ U
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextCausal`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_uniform_charts`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X),
  ∃ q L ρ,
    (∀ (y : X), 0 < ρ y ∧ ρ y < (L y).D.r ∧ y ∈ (L y).OB (ρ y)) ∧ ∀ (p : X), ∃ W ∈ nhds p, ∀ y ∈ W, W ⊆ (L y).OB (ρ y)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastInextTimelike.causal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X}, S.IsPastInextTimelike c → S.IsPastInextCausal c
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K K' : X → E → Prop},
  (∀ (x : X) (v : E), K x v → K' x v) →
    ∀ {c : ℝ → X},
      SingularityLab.Geometry.LorentzSpacetime.PastRay K c → SingularityLab.Geometry.LorentzSpacetime.PastRay K' c
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.reparam`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b : ℝ},
  S.IsCausalCurve c a b →
    ∀ {a' b' : ℝ},
      a' < b' →
        ∃ c',
          S.IsCausalCurve c' a' b' ∧
            c' a' = c a ∧
              c' b' = c b ∧
                (∀ t ∈ Set.Icc a' b', ∃ s ∈ Set.Icc a b, c' t = c s) ∧ S.properTime c' a' b' = S.properTime c a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (X → E → Prop) → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.coneScale_tCone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X), SingularityLab.Geometry.LorentzSpacetime.ConeScale S.TCone
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y : X} {ℓ ℓ' : ℝ}, S.TL x y ℓ → ℓ' ≤ ℓ → S.TL x y ℓ'
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_following`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  (∀ (p : X), S.StronglyCausalAt p) →
    ∀ {c : ℝ → X},
      S.IsPastInextCausal c →
        ∀ {d : X}, S.Chron (c 0) d → ∃ c', S.IsPastInextTimelike c' ∧ c' 0 = d ∧ ∀ s ≤ 0, ∃ t ≤ 0, S.Chron (c t) (c' s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.NoPastEnd`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → [TopologicalSpace X] → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.appendRay_of_lt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {κ c : ℝ → X} {a b t : ℝ},
  a - b < t → SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c t = κ (t + b)
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.append`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop},
  SingularityLab.Geometry.LorentzSpacetime.ConeScale K →
    ∀ {κ c : ℝ → X} {a b : ℝ},
      SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) κ a b →
        SingularityLab.Geometry.LorentzSpacetime.PastRay K c →
          κ a = c 0 →
            SingularityLab.Geometry.LorentzSpacetime.PastRay K
              (SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c)
```

#### `SingularityLab.Geometry.LorentzSpacetime.NoPastEnd.append`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {c : ℝ → X},
  SingularityLab.Geometry.LorentzSpacetime.NoPastEnd c →
    ∀ (κ : ℝ → X) (a b : ℝ),
      SingularityLab.Geometry.LorentzSpacetime.NoPastEnd (SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c)
```

#### `SingularityLab.Geometry.LorentzSpacetime.appendRay_of_le`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {κ c : ℝ → X} {a b t : ℝ},
  t ≤ a - b → SingularityLab.Geometry.LorentzSpacetime.appendRay κ a b c t = c (t - (a - b))
```

#### `SingularityLab.Geometry.LorentzSpacetime.Caus.trans_TL`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ : ℝ}, S.Caus x y → S.TL y z ℓ → S.TL x z ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.pastRay_of_pieces`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop} (κ : ℕ → ℝ → X),
  (∀ (k : ℕ), SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) (κ k) (-(↑k + 1)) (-↑k)) →
    (∀ (k : ℕ), κ (k + 1) (-(↑k + 1)) = κ k (-(↑k + 1))) →
      (∀ (k : ℕ), Set.EqOn (fun t => κ ⌊-t⌋₊ t) (κ k) (Set.Icc (-(↑k + 1)) (-↑k))) ∧
        SingularityLab.Geometry.LorentzSpacetime.PastRay K fun t => κ ⌊-t⌋₊ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL.trans_caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ : ℝ}, S.TL x y ℓ → S.Caus y z → S.TL x z ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.pw_shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {K : X → E → Prop},
  SingularityLab.Geometry.LorentzSpacetime.ConeScale K →
    ∀ {c : ℝ → X} {a b : ℝ},
      SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) c a b →
        ∀ (m : ℝ),
          SingularityLab.Geometry.PW (SingularityLab.Geometry.LorentzSpacetime.IsPiece K) (fun t => c (t + m)) (a - m)
            (b - m)
```

#### `SingularityLab.Geometry.LorentzSpacetime.PastRay.tendsto_of_frequently`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  SingularityLab.Geometry.LorentzSpacetime.PastRay S.CCone c →
    ∀ {p : X},
      S.StronglyCausalAt p →
        (∀ U ∈ nhds p, ∃ᶠ (t : ℝ) in Filter.atBot, c t ∈ U) → Filter.Tendsto c Filter.atBot (nhds p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.exists_exit_line`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  0 < ρ →
    ρ < L.D.r →
      ∀ {y : X},
        y ∈ L.OB ρ →
          ∃ y' ∈ L.SB ρ, ∃ κ, S.IsTimelikeCurve κ (-1) 0 ∧ κ (-1) = y' ∧ κ 0 = y ∧ ∀ t ∈ Set.Icc (-1) 0, κ t ∈ L.CB ρ
```

#### `SingularityLab.Geometry.LorentzSpacetime.NoPastEnd.shift`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {c : ℝ → X},
  SingularityLab.Geometry.LorentzSpacetime.NoPastEnd c →
    ∀ (s : ℝ), SingularityLab.Geometry.LorentzSpacetime.NoPastEnd fun t => c (t + s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_pastInextTimelike`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), ∃ c, S.IsPastInextTimelike c ∧ c 0 = x
```

## 模块 `SingularityLab.Geometry.QuasiLimit`（7 项）

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.rel_of_tendsto`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {ρ : ℝ},
  ρ < L.D.r →
    ∀ {ι : Type u_3} {F : Filter ι} [F.NeBot] {u v : ι → X} {y z : X},
      Filter.Tendsto u F (nhds y) →
        Filter.Tendsto v F (nhds z) →
          (∀ᶠ (i : ι) in F, u i ∈ L.CB ρ ∧ v i ∈ L.CB ρ ∧ L.Rel (u i) (v i)) → y ∈ L.CB ρ ∧ z ∈ L.CB ρ ∧ L.Rel y z
```

#### `SingularityLab.Geometry.exists_tendsto_of_eventually_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_3} [inst : TopologicalSpace α] {ι : Type u_4} (𝒰 : Ultrafilter ι) {f : ι → α} {K : Set α},
  IsCompact K → (∀ᶠ (i : ι) in ↑𝒰, f i ∈ K) → ∃ z ∈ K, Filter.Tendsto f (↑𝒰) (nhds z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsCausalCurve.caus_of_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b → a ≤ s → s ≤ t → t ≤ b → S.Caus (c s) (c t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.quasiLimit`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {ι : Type u_3} (𝒰 : Ultrafilter ι) (c : ι → ℝ → X) (a b : ι → ℝ),
  (∀ᶠ (i : ι) in ↑𝒰, S.IsCausalCurve (c i) (a i) (b i)) →
    ∀ {x : X},
      Filter.Tendsto (fun i => c i (a i)) (↑𝒰) (nhds x) →
        (∃ z, Filter.Tendsto (fun i => c i (b i)) (↑𝒰) (nhds z) ∧ S.Caus x z) ∨
          ∃ y t q L ρ,
            y 0 = x ∧
              t 0 = a ∧
                (∀ (j : ℕ), ρ j < (L j).D.r) ∧
                  (∀ (j : ℕ), Filter.Tendsto (fun i => c i (t j i)) (↑𝒰) (nhds (y j))) ∧
                    (∀ (j : ℕ),
                        ∀ᶠ (i : ι) in ↑𝒰,
                          a i ≤ t j i ∧
                            t j i < t (j + 1) i ∧
                              t (j + 1) i ≤ b i ∧ ∀ s ∈ Set.Icc (t j i) (t (j + 1) i), c i s ∈ (L j).CB (ρ j)) ∧
                      (∀ (j : ℕ),
                          y j ∈ (L j).CB (ρ j) ∧
                            y (j + 1) ∈ (L j).CB (ρ j) ∧ (L j).Rel (y j) (y (j + 1)) ∧ y j ≠ y (j + 1)) ∧
                        (∀ (j : ℕ), S.Caus x (y j)) ∧ ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_closure_JFut_of_caus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {A : Set X} {y w : X},
  y ∈ closure (S.JFut A) → S.Caus y w → w ∈ closure (S.JFut A)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.rel_of_segment`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b →
    a ≤ s →
      s ≤ t →
        t ≤ b →
          (∀ u ∈ Set.Icc s t, c u ∈ L.R) →
            L.Rel (c s) (c t) ∧
              S.properTime c s t ≤ SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e (c s)) (↑L.e (c t))
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_generator`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {A : Set X},
  IsClosed A →
    ∀ {z : X},
      z ∈ closure (S.JFut A) → z ∉ S.JFut A → ∃ β, S.IsPastInextCausal β ∧ β 0 = z ∧ ∀ t ≤ 0, β t ∈ closure (S.JFut A)
```

## 模块 `SingularityLab.Geometry.CauchyHorizon`（26 项）

#### `SingularityLab.Geometry.exists_near_left`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] {c : ℝ → X} {a b τ : ℝ},
  ContinuousOn c (Set.Icc a b) → τ ∈ Set.Icc a b → a < τ → ∀ {W : Set X}, W ∈ nhds (c τ) → ∃ u ∈ Set.Ioo a τ, c u ∈ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.DPlus_subset_DPlusT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (B : Set X), S.DPlus B ⊆ S.DPlusT B
```

#### `SingularityLab.Geometry.exists_near_right`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {X : Type u_2} [inst : TopologicalSpace X] {c : ℝ → X} {a b τ : ℝ},
  ContinuousOn c (Set.Icc a b) → τ ∈ Set.Icc a b → τ < b → ∀ {W : Set X}, W ∈ nhds (c τ) → ∃ u ∈ Set.Ioo τ b, c u ∈ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.DPlusT_subset_JFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {B : Set X}, S.DPlusT B ⊆ S.JFut B
```

#### `SingularityLab.Geometry.LorentzSpacetime.subset_interior_DPlus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    IsClosed Z → S.IFut Z ∩ S.IPast (S.DPlusT (S.EFut Z)) ⊆ interior (S.DPlus (S.EFut Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.DPlusT`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.isAchronal_EFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (Z : Set X), S.IsAchronal (S.EFut Z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_DPlus_of_chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    IsClosed Z → ∀ {y d : X}, y ∈ S.IFut Z → d ∈ S.DPlusT (S.EFut Z) → S.Chron y d → y ∈ S.DPlus (S.EFut Z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_isCompact_closure_DPlusT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty → IsClosed Z → S.IsAchronal Z → ¬IsCompact (closure (S.DPlusT (S.EFut Z)))
```

#### `SingularityLab.Geometry.LorentzSpacetime.JFut_EFut_subset`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (Z : Set X), S.JFut (S.EFut Z) ⊆ S.JFut Z
```

#### `SingularityLab.Geometry.LorentzSpacetime.DPlusT.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (B : Set X),
  S.DPlusT B = {x | ∀ (c : ℝ → X), S.IsPastInextTimelike c → c 0 = x → ∃ t ≤ 0, c t ∈ B}
```

#### `SingularityLab.Geometry.LorentzSpacetime.subset_DPlusT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (B : Set X), B ⊆ S.DPlusT B
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_mem_IFut_of_closure`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X} {w u : X},
  w ∈ closure (S.JFut Z) → S.Chron w u → u ∈ S.IFut Z
```

#### `SingularityLab.Geometry.LorentzSpacetime.mem_DPlusT_of_chron`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X} {y d : X},
  y ∈ S.IFut Z → d ∈ S.DPlusT (S.EFut Z) → S.Chron y d → y ∈ S.DPlusT (S.EFut Z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPlus`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_good_ray`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    IsClosed Z →
      ∀ {q : X},
        q ∈ S.IFut Z → q ∉ S.DPlusT (S.EFut Z) → ∃ γ, S.IsPastInextTimelike γ ∧ γ 0 = q ∧ ∀ t ≤ 0, γ t ∈ S.IFut Z
```

#### `SingularityLab.Geometry.LorentzSpacetime.closure_DPlusT_subset`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (Z : Set X), closure (S.DPlusT (S.EFut Z)) ⊆ closure (S.JFut Z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.DPlus`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.EFut_inter_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (Z : Set X), S.EFut Z ∩ S.IFut Z = ∅
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_ray_in_closure`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  IsClosed Z →
    ∀ {y : X},
      y ∈ S.IFut Z →
        ∀ {c : ℝ → X},
          S.IsPastInextCausal c →
            c 0 = y →
              (∀ t ≤ 0, c t ∉ S.EFut Z) → ∃ ĉ, S.IsPastInextCausal ĉ ∧ ĉ 0 = y ∧ ∀ t ≤ 0, ĉ t ∈ closure (S.JFut Z)
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_mem_closure_DPlusT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X} {γ : ℝ → X},
  S.IsPastInextTimelike γ → (∀ t ≤ 0, γ t ∈ S.IFut Z) → ∀ {s : ℝ}, s ≤ 0 → γ s ∉ closure (S.DPlusT (S.EFut Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.causallyDisconnected_of_trapped`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty →
      IsClosed Z →
        S.IsAchronal Z →
          IsCompact (S.EFut Z) →
            ∃ p q,
              Filter.Tendsto p Filter.atTop (Filter.cocompact X) ∧
                Filter.Tendsto q Filter.atTop (Filter.cocompact X) ∧
                  (∀ (n : ℕ), S.Chron (p n) (q n)) ∧
                    ∀ (n : ℕ) (c : ℝ → X) (a b : ℝ),
                      S.IsCausalCurve c a b → c a = p n → c b = q n → ∃ t ∈ Set.Icc a b, c t ∈ S.EFut Z
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_escaping_seq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty →
      IsClosed Z →
        S.IsAchronal Z →
          IsCompact (S.EFut Z) →
            ∃ a y d,
              (∀ (n : ℕ), a n ∈ S.EFut Z ∧ S.Chron (a n) (y n) ∧ S.Chron (y n) (d n) ∧ d n ∈ S.DPlusT (S.EFut Z)) ∧
                Filter.Tendsto y Filter.atTop (Filter.cocompact X)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HPlus_eq_empty_of_isCompact`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    IsClosed Z → S.IsAchronal Z → IsCompact (S.HPlus (S.EFut Z)) → S.HPlus (S.EFut Z) = ∅
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_mem_EFut_of_mem_IFut`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X} {x : X}, x ∈ S.IFut Z → x ∉ S.EFut Z
```

#### `SingularityLab.Geometry.LorentzSpacetime.subset_interior_DPlus.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_1} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X} (x : X)
  (motive : x ∈ S.IFut Z ∩ S.IPast (S.DPlusT (S.EFut Z)) → Prop) (x_1 : x ∈ S.IFut Z ∩ S.IPast (S.DPlusT (S.EFut Z))),
  (∀ (hy : x ∈ S.IFut Z) (w : X) (hd : w ∈ S.DPlusT (S.EFut Z)) (hyd : S.Chron x w), motive ⋯) → motive x_1
```

## 模块 `SingularityLab.Geometry.FutureTrappedCurve`（10 项）

#### `SingularityLab.Geometry.LorentzSpacetime.DMinusT`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → Set X
```

#### `SingularityLab.Geometry.LorentzSpacetime.revRay_of_chain`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {y q : ℕ → X} {L : (j : ℕ) → S.LCChart (q j)} {ρ : ℕ → ℝ},
  (∀ (j : ℕ), ρ j < (L j).D.r) →
    (∀ (j : ℕ), y j ∈ (L j).CB (ρ j) ∧ y (j + 1) ∈ (L j).CB (ρ j) ∧ (L j).Rel (y j) (y (j + 1)) ∧ y j ≠ y (j + 1)) →
      (¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) →
        ∃ β, S.rev.IsPastInextCausal β ∧ (∀ (j : ℕ), β (-↑j) = y j) ∧ ∀ u ≤ 0, ∃ j, S.Caus (β u) (y j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_futureInext_interior_DPlus`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty →
      IsClosed Z →
        S.IsAchronal Z →
          IsCompact (S.EFut Z) → ∃ γ, S.IsFutureInextTimelike γ ∧ ∀ t ≥ 0, γ t ∈ interior (S.DPlus (S.EFut Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.hp_2_12`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty →
      IsClosed Z →
        S.IsAchronal Z →
          IsCompact (S.EFut Z) → ∃ γ, S.IsFutureInextTimelike γ ∧ ∀ t ≥ 0, γ t ∈ interior (S.DPlusT (S.EFut Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.StronglyCausalAt.rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X}, S.StronglyCausalAt p → S.rev.StronglyCausalAt p
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureInextTimelike`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastInextTimelike_of_rev_future`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X},
  S.rev.IsFutureInextTimelike γ → S.IsPastInextTimelike fun t => γ (-t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureInextTimelike_of_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X},
  S.rev.IsPastInextTimelike c → S.IsFutureInextTimelike fun t => c (-t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.hp_2_12_past`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X},
  (∀ (p : X), S.StronglyCausalAt p) →
    Z.Nonempty →
      IsClosed Z →
        S.IsAchronal Z →
          IsCompact (S.EPast Z) → ∃ c, S.IsPastInextTimelike c ∧ ∀ t ≤ 0, c t ∈ interior (S.DMinusT (S.EPast Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_mem_IPast_of_closure`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {B : Set X} {w u : X},
  w ∈ closure (S.IPast B) → S.Chron u w → u ∈ S.IPast B
```

## 模块 `SingularityLab.Geometry.CausalLine`（71 项）

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          {u v : X} →
                            {ℓ : ℝ} →
                              {t : S.GSeg u v ℓ} →
                                {E' : Type u_1} →
                                  {inst' : NormedAddCommGroup E'} →
                                    {inst'_1 : NormedSpace ℝ E'} →
                                      {inst'_2 : FiniteDimensional ℝ E'} →
                                        {X' : Type u_2} →
                                          {inst'_3 : TopologicalSpace X'} →
                                            {inst'_4 : ChartedSpace E' X'} →
                                              {inst'_5 :
                                                  HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))} →
                                                {inst'_6 : T2Space X'} →
                                                  {inst'_7 : SecondCountableTopology X'} →
                                                    {inst'_8 : Fact (Module.finrank ℝ E' = 4)} →
                                                      {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                        {u' v' : X'} →
                                                          {ℓ' : ℝ} →
                                                            {t' : S'.GSeg u' v' ℓ'} →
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
                                                                                      u ≍ u' →
                                                                                        v ≍ v' →
                                                                                          ℓ = ℓ' →
                                                                                            t ≍ t' →
                                                                                              SingularityLab.Geometry.LorentzSpacetime.GSeg.noConfusionType
                                                                                                P t t'
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_end_nbhd_in`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∀ {W : Set X},
          W ∈ nhds (c b) →
            ∃ V ∈ nhds (c b),
              ∀ y ∈ V,
                ∃ c',
                  S.IsTimelikeCurve c' a b ∧
                    c' a = c a ∧
                      c' b = y ∧
                        S.properTime c a b - η < S.properTime c' a b ∧ ∀ t ∈ Set.Icc a b, c' t ∈ c '' Set.Icc a b ∪ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.y0`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x), self.y 0 = x
```

#### `SingularityLab.Geometry.LorentzSpacetime.TLs.trans_TL`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ₁ ℓ₂ : ℝ},
  S.TLs x y ℓ₁ → (∀ r < ℓ₂, S.TL y z r) → ∀ r < ℓ₁ + ℓ₂, S.TL x z r
```

#### `SingularityLab.Geometry.LorentzSpacetime.CLIn.of_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : Set X} {x y : X} {ℓ : ℝ}, S.rev.CLIn C x y ℓ → S.CLIn C y x ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {X : Type u_2} {inst_3 : TopologicalSpace X} {inst_4 : ChartedSpace E X}
  {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} {inst_6 : T2Space X}
  {inst_7 : SecondCountableTopology X} {inst_8 : Fact (Module.finrank ℝ E = 4)}
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  {y : ℕ → X} {t : ℕ → ℕ → ℝ} {ℓ : ℕ → ℝ} {seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)} {y0 : y 0 = x} {t0 : t 0 = a}
  {lim : ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))}
  {mono : ∀ (j : ℕ), ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n}
  {len : ∀ (j : ℕ), ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε}
  {noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)} {y_1 : ℕ → X} {t_1 : ℕ → ℕ → ℝ} {ℓ_1 : ℕ → ℝ}
  {seg_1 : (j : ℕ) → S.GSeg (y_1 j) (y_1 (j + 1)) (ℓ_1 j)} {y0_1 : y_1 0 = x} {t0_1 : t_1 0 = a}
  {lim_1 : ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t_1 j n)) (↑𝒰) (nhds (y_1 j))}
  {mono_1 : ∀ (j : ℕ), ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ t_1 j n ∧ t_1 j n ≤ t_1 (j + 1) n ∧ t_1 (j + 1) n ≤ b n}
  {len_1 : ∀ (j : ℕ), ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (t_1 j n) (t_1 (j + 1) n) < ℓ_1 j + ε}
  {noLim_1 : ¬∃ p, Filter.Tendsto y_1 Filter.atTop (nhds p)},
  { y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0, lim := lim, mono := mono, len := len, noLim := noLim } =
      { y := y_1, t := t_1, ℓ := ℓ_1, seg := seg_1, y0 := y0_1, t0 := t0_1, lim := lim_1, mono := mono_1, len := len_1,
        noLim := noLim_1 } →
    y = y_1 ∧ t = t_1 ∧ ℓ = ℓ_1 ∧ seg ≍ seg_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.t0`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x), self.t 0 = a
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.γ`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {u v : X} → {ℓ : ℝ} → S.GSeg u v ℓ → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.revS`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {u v : X} → {ℓ : ℝ} → S.rev.GSeg u v ℓ → S.GSeg v u ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.toGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : ℕ → Set X},
  (∀ (Q : Set X), IsCompact Q → ∀ᶠ (n : ℕ) in Filter.atTop, Q ⊆ C n) →
    ∀ {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ},
      (∀ (n : ℕ), S.IsCausalCurve (c n) (a n) (b n)) →
        (∀ (n : ℕ), c n (a n) = p n) →
          (∀ (n : ℕ), c n (b n) = q n) →
            (∀ (n : ℕ), ∀ t ∈ Set.Icc (a n) (b n), c n t ∈ C n) →
              (∀ (n : ℕ) (ℓ : ℝ), S.CLIn (C n) (p n) (q n) ℓ → ℓ < S.properTime (c n) (a n) (b n) + 1 / (↑n + 1)) →
                ∀ {𝒰 : Ultrafilter ℕ},
                  ↑𝒰 ≤ Filter.atTop →
                    ∀ {m : ℕ → ℝ},
                      (∀ (n : ℕ), a n ≤ m n) →
                        ∀ {x : X} (ch : S.Chain 𝒰 c m b x) {G : ℝ → X} {D : Set ℝ},
                          S.IsMaximalSpacetimeGeodesic G D →
                            0 ∈ D →
                              G 0 = x →
                                ∀ {μ : ℝ},
                                  0 < μ →
                                    SingularityLab.Geometry.vel G 0 = μ⁻¹ • SingularityLab.Geometry.vel (ch.seg 0).γ 0 →
                                      ∃ s,
                                        s 0 = 0 ∧
                                          StrictMono s ∧
                                            (∀ (j : ℕ), s j ∈ D ∧ G (s j) = ch.y j) ∧
                                              (∀ τ ∈ D, ∃ j, τ < s j) ∧
                                                ∀ (j : ℕ), S.properTime G 0 (s j) = ∑ l ∈ Finset.range j, ch.ℓ l
```

#### `SingularityLab.Geometry.LorentzSpacetime.CLIn.trans`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : Set X} {x y z : X} {ℓ₁ ℓ₂ : ℝ},
  S.CLIn C x y ℓ₁ → S.CLIn C y z ℓ₂ → S.CLIn C x z (ℓ₁ + ℓ₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_start_nbhd_in`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∀ {W : Set X},
          W ∈ nhds (c a) →
            ∃ U ∈ nhds (c a),
              ∀ x ∈ U,
                ∃ c',
                  S.IsTimelikeCurve c' a b ∧
                    c' a = x ∧
                      c' b = c b ∧
                        S.properTime c a b - η < S.properTime c' a b ∧ ∀ t ∈ Set.Icc a b, c' t ∈ c '' Set.Icc a b ∪ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.corner_TL'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u w w' v : X} {ℓ₁ ℓ₂ : ℝ} (σ₁ : S.GSeg u w ℓ₁)
  (σ₂ : S.GSeg w' v ℓ₂),
  w = w' →
    (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₂.γ 0 ≠ c • SingularityLab.Geometry.vel σ₁.γ 1) →
      S.TL u v (ℓ₁ + ℓ₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_add3`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b →
    a ≤ s → s ≤ t → t ≤ b → S.properTime c a b = S.properTime c a s + S.properTime c s t + S.properTime c t b
```

#### `SingularityLab.Geometry.LorentzSpacetime.quasiLimit_chain`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (𝒰 : Ultrafilter ℕ) (c : ℕ → ℝ → X) (a b : ℕ → ℝ),
  (∀ᶠ (n : ℕ) in ↑𝒰, S.IsCausalCurve (c n) (a n) (b n)) →
    ∀ {x : X},
      Filter.Tendsto (fun n => c n (a n)) (↑𝒰) (nhds x) →
        (∃ z, Filter.Tendsto (fun n => c n (b n)) (↑𝒰) (nhds z)) ∨ Nonempty (S.Chain 𝒰 c a b x)
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (γ : ℝ → X) (J : Set ℝ)
  (geo : S.IsSpacetimeGeodesic γ J) (sub : Set.Icc 0 1 ⊆ J) (start : γ 0 = u) (stop : γ 1 = v)
  (len : S.properTime γ 0 1 = ℓ) (cone : ∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s))
  (γ_1 : ℝ → X) (J_1 : Set ℝ) (geo_1 : S.IsSpacetimeGeodesic γ_1 J_1) (sub_1 : Set.Icc 0 1 ⊆ J_1) (start_1 : γ_1 0 = u)
  (stop_1 : γ_1 1 = v) (len_1 : S.properTime γ_1 0 1 = ℓ)
  (cone_1 : ∀ s ∈ Set.Icc 0 1, S.CCone (γ_1 s) (SingularityLab.Geometry.vel γ_1 s)),
  ({ γ := γ, J := J, geo := geo, sub := sub, start := start, stop := stop, len := len, cone := cone } =
      { γ := γ_1, J := J_1, geo := geo_1, sub := sub_1, start := start_1, stop := stop_1, len := len_1,
        cone := cone_1 }) =
    (γ = γ_1 ∧ J = J_1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.ℓ`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} → {c : ℕ → ℝ → X} → {a b : ℕ → ℝ} → {x : X} → S.Chain 𝒰 c a b x → ℕ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.rec`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {u v : X} →
                          {ℓ : ℝ} →
                            {motive : S.GSeg u v ℓ → Sort u} →
                              ((γ : ℝ → X) →
                                  (J : Set ℝ) →
                                    (geo : S.IsSpacetimeGeodesic γ J) →
                                      (sub : Set.Icc 0 1 ⊆ J) →
                                        (start : γ 0 = u) →
                                          (stop : γ 1 = v) →
                                            (len : S.properTime γ 0 1 = ℓ) →
                                              (cone :
                                                  ∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s)) →
                                                motive
                                                  { γ := γ, J := J, geo := geo, sub := sub, start := start,
                                                    stop := stop, len := len, cone := cone }) →
                                (t : S.GSeg u v ℓ) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mk`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} →
                          {c : ℕ → ℝ → X} →
                            {a b : ℕ → ℝ} →
                              {x : X} →
                                (y : ℕ → X) →
                                  (t : ℕ → ℕ → ℝ) →
                                    (ℓ : ℕ → ℝ) →
                                      ((j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) →
                                        y 0 = x →
                                          t 0 = a →
                                            (∀ (j : ℕ), Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))) →
                                              (∀ (j : ℕ),
                                                  ∀ᶠ (n : ℕ) in ↑𝒰,
                                                    a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n) →
                                                (∀ (j : ℕ),
                                                    ∀ ε > 0,
                                                      ∀ᶠ (n : ℕ) in ↑𝒰,
                                                        S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε) →
                                                  (¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) → S.Chain 𝒰 c a b x
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.tls`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {γ : ℝ → X} {J : Set ℝ},
  S.IsSpacetimeGeodesic γ J →
    ∀ {s t : ℝ},
      s ≤ t →
        Set.Icc s t ⊆ J →
          S.CCone (γ s) (SingularityLab.Geometry.vel γ s) →
            (∀ r < S.properTime γ s t, S.TL (γ s) (γ t) r) ∨ S.properTime γ s t = 0 ∧ S.Caus (γ s) (γ t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.no_causal_disconnection`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  (∀ (z : X), S.StronglyCausalAt z) →
    (∀ (G : ℝ → X) (D : Set ℝ),
        S.IsMaximalSpacetimeGeodesic G D →
          (∀ t ∈ D, S.CCone (G t) (SingularityLab.Geometry.vel G t)) →
            ∃ t₀ ∈ D, ∃ t₁ ∈ D, t₀ < t₁ ∧ S.IsConjugateAlong G D t₀ t₁) →
      ∀ {K : Set X},
        IsCompact K →
          ∀ {p q : ℕ → X},
            Filter.Tendsto p Filter.atTop (Filter.cocompact X) →
              Filter.Tendsto q Filter.atTop (Filter.cocompact X) →
                (∀ (n : ℕ), S.Chron (p n) (q n)) →
                  (∀ (n : ℕ) (c : ℝ → X) (a b : ℝ),
                      S.IsCausalCurve c a b → c a = p n → c b = q n → ∃ t ∈ Set.Icc a b, c t ∈ K) →
                    False
```

#### `SingularityLab.Geometry.vel_congr_of_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {σ τ : ℝ → X} {t : ℝ},
  σ =ᶠ[nhds t] τ → SingularityLab.Geometry.vel σ t = SingularityLab.Geometry.vel τ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.mk`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {u v : X} →
                          {ℓ : ℝ} →
                            (γ : ℝ → X) →
                              (J : Set ℝ) →
                                S.IsSpacetimeGeodesic γ J →
                                  Set.Icc 0 1 ⊆ J →
                                    γ 0 = u →
                                      γ 1 = v →
                                        S.properTime γ 0 1 = ℓ →
                                          (∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s)) →
                                            S.GSeg u v ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E} {inst_2 : FiniteDimensional ℝ E}
  {X : Type u_2} {inst_3 : TopologicalSpace X} {inst_4 : ChartedSpace E X}
  {inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))} {inst_6 : T2Space X}
  {inst_7 : SecondCountableTopology X} {inst_8 : Fact (Module.finrank ℝ E = 4)}
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} {γ : ℝ → X} {J : Set ℝ}
  {geo : S.IsSpacetimeGeodesic γ J} {sub : Set.Icc 0 1 ⊆ J} {start : γ 0 = u} {stop : γ 1 = v}
  {len : S.properTime γ 0 1 = ℓ} {cone : ∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s)}
  {γ_1 : ℝ → X} {J_1 : Set ℝ} {geo_1 : S.IsSpacetimeGeodesic γ_1 J_1} {sub_1 : Set.Icc 0 1 ⊆ J_1} {start_1 : γ_1 0 = u}
  {stop_1 : γ_1 1 = v} {len_1 : S.properTime γ_1 0 1 = ℓ}
  {cone_1 : ∀ s ∈ Set.Icc 0 1, S.CCone (γ_1 s) (SingularityLab.Geometry.vel γ_1 s)},
  { γ := γ, J := J, geo := geo, sub := sub, start := start, stop := stop, len := len, cone := cone } =
      { γ := γ_1, J := J_1, geo := geo_1, sub := sub_1, start := start_1, stop := stop_1, len := len_1,
        cone := cone_1 } →
    γ = γ_1 ∧ J = J_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.radial_cone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R →
    y ∈ L.R →
      L.Rel x y →
        x ≠ y → ∀ s ∈ Set.Icc 0 1, S.CCone (L.radialCurve x y s) (SingularityLab.Geometry.vel (L.radialCurve x y) s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.cone`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ),
  ∀ s ∈ Set.Icc 0 1, S.CCone (self.γ s) (SingularityLab.Geometry.vel self.γ s)
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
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
                          {𝒰 : Ultrafilter ℕ} →
                            {c : ℕ → ℝ → X} →
                              {a b : ℕ → ℝ} →
                                {x : X} →
                                  S.Chain 𝒰 c a b x →
                                    {E' : Type u_1} →
                                      [inst' : NormedAddCommGroup E'] →
                                        [inst'_1 : NormedSpace ℝ E'] →
                                          [inst'_2 : FiniteDimensional ℝ E'] →
                                            {X' : Type u_2} →
                                              [inst'_3 : TopologicalSpace X'] →
                                                [inst'_4 : ChartedSpace E' X'] →
                                                  [inst'_5 :
                                                      HasGroupoid X'
                                                        (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                                    [inst'_6 : T2Space X'] →
                                                      [inst'_7 : SecondCountableTopology X'] →
                                                        [inst'_8 : Fact (Module.finrank ℝ E' = 4)] →
                                                          {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                            {𝒰' : Ultrafilter ℕ} →
                                                              {c' : ℕ → ℝ → X'} →
                                                                {a' b' : ℕ → ℝ} →
                                                                  {x' : X'} → S'.Chain 𝒰' c' a' b' x' → Sort u
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.bound`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (ch : S.Chain 𝒰 c a b x) {a' : ℕ → ℝ},
  (∀ (n : ℕ), S.IsCausalCurve (c n) (a' n) (b n)) →
    (∀ (n : ℕ), a' n ≤ a n) →
      ∀ (k j : ℕ),
        k ≤ j →
          (∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ ch.t k n ∧ ch.t k n ≤ ch.t j n ∧ ch.t j n ≤ b n) ∧
            ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (ch.t k n) (ch.t j n) < ∑ l ∈ Finset.Ico k j, ch.ℓ l + ε
```

#### `SingularityLab.Geometry.LorentzSpacetime.clIn_restrict`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : Set X} {c : ℝ → X} {a b s t : ℝ},
  S.IsCausalCurve c a b →
    (∀ u ∈ Set.Icc a b, c u ∈ C) → a ≤ s → s ≤ t → t ≤ b → S.CLIn C (c s) (c t) (S.properTime c s t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                        {𝒰 : Ultrafilter ℕ} → {c : ℕ → ℝ → X} → {a b : ℕ → ℝ} → {x : X} → S.Chain 𝒰 c a b x → ℕ
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.gseg`

def；公理 [propext, Classical.choice, Quot.sound]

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
                          (L : S.LCChart p) →
                            {x y : X} →
                              x ∈ L.R →
                                y ∈ L.R →
                                  L.Rel x y →
                                    x ≠ y →
                                      S.GSeg x y (SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e y))
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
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
                          {u v : X} →
                            {ℓ : ℝ} →
                              S.GSeg u v ℓ →
                                {E' : Type u_1} →
                                  [inst' : NormedAddCommGroup E'] →
                                    [inst'_1 : NormedSpace ℝ E'] →
                                      [inst'_2 : FiniteDimensional ℝ E'] →
                                        {X' : Type u_2} →
                                          [inst'_3 : TopologicalSpace X'] →
                                            [inst'_4 : ChartedSpace E' X'] →
                                              [inst'_5 :
                                                  HasGroupoid X' (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E'))] →
                                                [inst'_6 : T2Space X'] →
                                                  [inst'_7 : SecondCountableTopology X'] →
                                                    [inst'_8 : Fact (Module.finrank ℝ E' = 4)] →
                                                      {S' : SingularityLab.Geometry.LorentzSpacetime E' X'} →
                                                        {u' v' : X'} → {ℓ' : ℝ} → S'.GSeg u' v' ℓ' → Sort u
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_nonneg_of_le`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} (σ : ℝ → X) {a b : ℝ}, a ≤ b → 0 ≤ S.properTime σ a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {u v : X} → {ℓ : ℝ} → S.GSeg u v ℓ → ℕ
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                        {u v : X} →
                          {ℓ : ℝ} →
                            {P : Sort u} →
                              {γ : ℝ → X} →
                                {J : Set ℝ} →
                                  {geo : S.IsSpacetimeGeodesic γ J} →
                                    {sub : Set.Icc 0 1 ⊆ J} →
                                      {start : γ 0 = u} →
                                        {stop : γ 1 = v} →
                                          {len : S.properTime γ 0 1 = ℓ} →
                                            {cone :
                                                ∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s)} →
                                              {γ' : ℝ → X} →
                                                {J' : Set ℝ} →
                                                  {geo' : S.IsSpacetimeGeodesic γ' J'} →
                                                    {sub' : Set.Icc 0 1 ⊆ J'} →
                                                      {start' : γ' 0 = u} →
                                                        {stop' : γ' 1 = v} →
                                                          {len' : S.properTime γ' 0 1 = ℓ} →
                                                            {cone' :
                                                                ∀ s ∈ Set.Icc 0 1,
                                                                  S.CCone (γ' s) (SingularityLab.Geometry.vel γ' s)} →
                                                              { γ := γ, J := J, geo := geo, sub := sub, start := start,
                                                                    stop := stop, len := len, cone := cone } =
                                                                  { γ := γ', J := J', geo := geo', sub := sub',
                                                                    start := start', stop := stop', len := len',
                                                                    cone := cone' } →
                                                                (γ ≍ γ' → J = J' → P) → P
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        Ultrafilter ℕ → (ℕ → ℝ → X) → (ℕ → ℝ) → (ℕ → ℝ) → X → Type u_2
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.lim`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x) (j : ℕ), Filter.Tendsto (fun n => c n (self.t j n)) (↑𝒰) (nhds (self.y j))
```

#### `SingularityLab.Geometry.LorentzSpacetime.TLs`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} →
                          {c : ℕ → ℝ → X} →
                            {a b : ℕ → ℝ} →
                              {x : X} →
                                {motive : S.Chain 𝒰 c a b x → Sort u} →
                                  (t : S.Chain 𝒰 c a b x) →
                                    ((y : ℕ → X) →
                                        (t : ℕ → ℕ → ℝ) →
                                          (ℓ : ℕ → ℝ) →
                                            (seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) →
                                              (y0 : y 0 = x) →
                                                (t0 : t 0 = a) →
                                                  (lim :
                                                      ∀ (j : ℕ),
                                                        Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))) →
                                                    (mono :
                                                        ∀ (j : ℕ),
                                                          ∀ᶠ (n : ℕ) in ↑𝒰,
                                                            a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n) →
                                                      (len :
                                                          ∀ (j : ℕ),
                                                            ∀ ε > 0,
                                                              ∀ᶠ (n : ℕ) in ↑𝒰,
                                                                S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε) →
                                                        (noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) →
                                                          motive
                                                            { y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0,
                                                              lim := lim, mono := mono, len := len, noLim := noLim }) →
                                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.CLIn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → Set X → X → X → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_TL_of_nearMax`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : ℕ → Set X},
  (∀ (Q : Set X), IsCompact Q → ∀ᶠ (n : ℕ) in Filter.atTop, Q ⊆ C n) →
    ∀ {p q : ℕ → X} {c : ℕ → ℝ → X} {a b : ℕ → ℝ},
      (∀ (n : ℕ), S.IsCausalCurve (c n) (a n) (b n)) →
        (∀ (n : ℕ), c n (a n) = p n) →
          (∀ (n : ℕ), c n (b n) = q n) →
            (∀ (n : ℕ), ∀ t ∈ Set.Icc (a n) (b n), c n t ∈ C n) →
              (∀ (n : ℕ) (ℓ : ℝ), S.CLIn (C n) (p n) (q n) ℓ → ℓ < S.properTime (c n) (a n) (b n) + 1 / (↑n + 1)) →
                ∀ (𝒰 : Ultrafilter ℕ),
                  ↑𝒰 ≤ Filter.atTop →
                    ∀ {u v : X} {T₁ T₂ : ℕ → ℝ} {ℓ : ℝ},
                      (∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ T₁ n ∧ T₁ n ≤ T₂ n ∧ T₂ n ≤ b n) →
                        Filter.Tendsto (fun n => c n (T₁ n)) (↑𝒰) (nhds u) →
                          Filter.Tendsto (fun n => c n (T₂ n)) (↑𝒰) (nhds v) →
                            (∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (T₁ n) (T₂ n) < ℓ + ε) → ¬S.TL u v ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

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
                                                                                                  a = a' → b = b' → ⋯
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {u v : X} →
                          {ℓ : ℝ} →
                            {motive : S.GSeg u v ℓ → Sort u} →
                              (t : S.GSeg u v ℓ) →
                                ((γ : ℝ → X) →
                                    (J : Set ℝ) →
                                      (geo : S.IsSpacetimeGeodesic γ J) →
                                        (sub : Set.Icc 0 1 ⊆ J) →
                                          (start : γ 0 = u) →
                                            (stop : γ 1 = v) →
                                              (len : S.properTime γ 0 1 = ℓ) →
                                                (cone :
                                                    ∀ s ∈ Set.Icc 0 1,
                                                      S.CCone (γ s) (SingularityLab.Geometry.vel γ s)) →
                                                  motive
                                                    { γ := γ, J := J, geo := geo, sub := sub, start := start,
                                                      stop := stop, len := len, cone := cone }) →
                                  motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_geodesic_diamond`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p q : X},
  S.Chron p q →
    IsCompact (S.JFut {p} ∩ S.JPast {q}) →
      (∀ x ∈ S.JFut {p} ∩ S.JPast {q}, S.StronglyCausalAt x) →
        ∃ v T,
          0 < T ∧
            T ∈ S.geodDom p v ∧
              S.geodAt p v T = q ∧
                (∀ t ∈ Set.Icc 0 T, S.TCone (S.geodAt p v t) (SingularityLab.Geometry.vel (S.geodAt p v) t)) ∧
                  ∀ (c : ℝ → X) (a b : ℝ),
                    S.IsCausalCurve c a b → c a = p → c b = q → S.properTime c a b ≤ S.properTime (S.geodAt p v) 0 T
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.sub`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ), Set.Icc 0 1 ⊆ self.J
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.noLim`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x), ¬∃ p, Filter.Tendsto self.y Filter.atTop (nhds p)
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.stop`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ), self.γ 1 = v
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.t`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} → {c : ℕ → ℝ → X} → {a b : ℕ → ℝ} → {x : X} → S.Chain 𝒰 c a b x → ℕ → ℕ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.start`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ), self.γ 0 = u
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime_split3`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {c : ℝ → X} {a b s t u : ℝ},
  S.IsCausalCurve c a b → a ≤ s → s ≤ t → t ≤ u → u ≤ b → S.properTime c s u = S.properTime c s t + S.properTime c t u
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.rec`

other；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} →
                          {c : ℕ → ℝ → X} →
                            {a b : ℕ → ℝ} →
                              {x : X} →
                                {motive : S.Chain 𝒰 c a b x → Sort u} →
                                  ((y : ℕ → X) →
                                      (t : ℕ → ℕ → ℝ) →
                                        (ℓ : ℕ → ℝ) →
                                          (seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) →
                                            (y0 : y 0 = x) →
                                              (t0 : t 0 = a) →
                                                (lim :
                                                    ∀ (j : ℕ),
                                                      Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))) →
                                                  (mono :
                                                      ∀ (j : ℕ),
                                                        ∀ᶠ (n : ℕ) in ↑𝒰,
                                                          a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n) →
                                                    (len :
                                                        ∀ (j : ℕ),
                                                          ∀ ε > 0,
                                                            ∀ᶠ (n : ℕ) in ↑𝒰,
                                                              S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε) →
                                                      (noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) →
                                                        motive
                                                          { y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0,
                                                            lim := lim, mono := mono, len := len, noLim := noLim }) →
                                    (t : S.Chain 𝒰 c a b x) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.CLIn.nonneg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {C : Set X} {x y : X} {ℓ : ℝ}, S.CLIn C x y ℓ → 0 ≤ ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  [inst_9 : SizeOf E] [inst_10 : SizeOf X] (y : ℕ → X) (t : ℕ → ℕ → ℝ) (ℓ : ℕ → ℝ)
  (seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) (y0 : y 0 = x) (t0 : t 0 = a)
  (lim : ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j)))
  (mono : ∀ (j : ℕ), ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n)
  (len : ∀ (j : ℕ), ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε)
  (noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)),
  sizeOf
      { y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0, lim := lim, mono := mono, len := len, noLim := noLim } =
    1 + sizeOf y0 + sizeOf t0
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_bound_CLIn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  (∀ (z : X), S.StronglyCausalAt z) → ∀ {K : Set X}, IsCompact K → ∀ (x y : X), ∃ B, ∀ (ℓ : ℝ), S.CLIn K x y ℓ → ℓ ≤ B
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.len`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x) (j : ℕ),
  ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (self.t j n) (self.t (j + 1) n) < self.ℓ j + ε
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg`

other；公理 [propext, Classical.choice, Quot.sound]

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → X → ℝ → Type u_2
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.len`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ),
  S.properTime self.γ 0 1 = ℓ
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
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
                                {P : Sort u} →
                                  {y : ℕ → X} →
                                    {t : ℕ → ℕ → ℝ} →
                                      {ℓ : ℕ → ℝ} →
                                        {seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)} →
                                          {y0 : y 0 = x} →
                                            {t0 : t 0 = a} →
                                              {lim :
                                                  ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))} →
                                                {mono :
                                                    ∀ (j : ℕ),
                                                      ∀ᶠ (n : ℕ) in ↑𝒰,
                                                        a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n} →
                                                  {len :
                                                      ∀ (j : ℕ),
                                                        ∀ ε > 0,
                                                          ∀ᶠ (n : ℕ) in ↑𝒰,
                                                            S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε} →
                                                    {noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)} →
                                                      {y' : ℕ → X} →
                                                        {t' : ℕ → ℕ → ℝ} →
                                                          {ℓ' : ℕ → ℝ} →
                                                            {seg' : (j : ℕ) → S.GSeg (y' j) (y' (j + 1)) (ℓ' j)} →
                                                              {y0' : y' 0 = x} →
                                                                {t0' : t' 0 = a} →
                                                                  {lim' :
                                                                      ∀ (j : ℕ),
                                                                        Filter.Tendsto (fun n => c n (t' j n)) (↑𝒰)
                                                                          (nhds (y' j))} →
                                                                    {mono' :
                                                                        ∀ (j : ℕ),
                                                                          ∀ᶠ (n : ℕ) in ↑𝒰,
                                                                            a n ≤ t' j n ∧
                                                                              t' j n ≤ t' (j + 1) n ∧
                                                                                t' (j + 1) n ≤ b n} →
                                                                      {len' :
                                                                          ∀ (j : ℕ),
                                                                            ∀ ε > 0,
                                                                              ∀ᶠ (n : ℕ) in ↑𝒰,
                                                                                S.properTime (c n) (t' j n)
                                                                                    (t' (j + 1) n) <
                                                                                  ℓ' j + ε} →
                                                                        {noLim' :
                                                                            ¬∃ p,
                                                                                Filter.Tendsto y' Filter.atTop
                                                                                  (nhds p)} →
                                                                          { y := y, t := t, ℓ := ℓ, seg := seg,
                                                                                y0 := y0, t0 := t0, lim := lim,
                                                                                mono := mono, len := len,
                                                                                noLim := noLim } =
                                                                              { y := y', t := t', ℓ := ℓ', seg := seg',
                                                                                y0 := y0', t0 := t0', lim := lim',
                                                                                mono := mono', len := len',
                                                                                noLim := noLim' } →
                                                                            (y ≍ y' →
                                                                                t = t' → ℓ = ℓ' → seg ≍ seg' → P) →
                                                                              P
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.J`

def；公理 [propext, Classical.choice, Quot.sound]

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
                      {S : SingularityLab.Geometry.LorentzSpacetime E X} → {u v : X} → {ℓ : ℝ} → S.GSeg u v ℓ → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.TL_trans_TLs`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {x y z : X} {ℓ₁ ℓ₂ : ℝ},
  (∀ r < ℓ₁, S.TL x y r) → S.TLs y z ℓ₂ → ∀ r < ℓ₁ + ℓ₂, S.TL x z r
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} →
                          {c : ℕ → ℝ → X} →
                            {a b : ℕ → ℝ} →
                              {x : X} →
                                {motive : S.Chain 𝒰 c a b x → Sort u} →
                                  (t : S.Chain 𝒰 c a b x) →
                                    ((y : ℕ → X) →
                                        (t : ℕ → ℕ → ℝ) →
                                          (ℓ : ℕ → ℝ) →
                                            (seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) →
                                              (y0 : y 0 = x) →
                                                (t0 : t 0 = a) →
                                                  (lim :
                                                      ∀ (j : ℕ),
                                                        Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j))) →
                                                    (mono :
                                                        ∀ (j : ℕ),
                                                          ∀ᶠ (n : ℕ) in ↑𝒰,
                                                            a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n) →
                                                      (len :
                                                          ∀ (j : ℕ),
                                                            ∀ ε > 0,
                                                              ∀ᶠ (n : ℕ) in ↑𝒰,
                                                                S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε) →
                                                        (noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) →
                                                          motive
                                                            { y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0,
                                                              lim := lim, mono := mono, len := len, noLim := noLim }) →
                                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (y : ℕ → X) (t : ℕ → ℕ → ℝ) (ℓ : ℕ → ℝ) (seg : (j : ℕ) → S.GSeg (y j) (y (j + 1)) (ℓ j)) (y0 : y 0 = x) (t0 : t 0 = a)
  (lim : ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t j n)) (↑𝒰) (nhds (y j)))
  (mono : ∀ (j : ℕ), ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ t j n ∧ t j n ≤ t (j + 1) n ∧ t (j + 1) n ≤ b n)
  (len : ∀ (j : ℕ), ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (t j n) (t (j + 1) n) < ℓ j + ε)
  (noLim : ¬∃ p, Filter.Tendsto y Filter.atTop (nhds p)) (y_1 : ℕ → X) (t_1 : ℕ → ℕ → ℝ) (ℓ_1 : ℕ → ℝ)
  (seg_1 : (j : ℕ) → S.GSeg (y_1 j) (y_1 (j + 1)) (ℓ_1 j)) (y0_1 : y_1 0 = x) (t0_1 : t_1 0 = a)
  (lim_1 : ∀ (j : ℕ), Filter.Tendsto (fun n => c n (t_1 j n)) (↑𝒰) (nhds (y_1 j)))
  (mono_1 : ∀ (j : ℕ), ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ t_1 j n ∧ t_1 j n ≤ t_1 (j + 1) n ∧ t_1 (j + 1) n ≤ b n)
  (len_1 : ∀ (j : ℕ), ∀ ε > 0, ∀ᶠ (n : ℕ) in ↑𝒰, S.properTime (c n) (t_1 j n) (t_1 (j + 1) n) < ℓ_1 j + ε)
  (noLim_1 : ¬∃ p, Filter.Tendsto y_1 Filter.atTop (nhds p)),
  ({ y := y, t := t, ℓ := ℓ, seg := seg, y0 := y0, t0 := t0, lim := lim, mono := mono, len := len, noLim := noLim } =
      { y := y_1, t := t_1, ℓ := ℓ_1, seg := seg_1, y0 := y0_1, t0 := t0_1, lim := lim_1, mono := mono_1, len := len_1,
        noLim := noLim_1 }) =
    (y = y_1 ∧ t = t_1 ∧ ℓ = ℓ_1 ∧ seg ≍ seg_1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.chron_open_len_in`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ → X} {a b : ℝ},
  S.IsTimelikeCurve c a b →
    ∀ {η : ℝ},
      0 < η →
        ∀ {W₁ W₂ : Set X},
          W₁ ∈ nhds (c a) →
            W₂ ∈ nhds (c b) →
              ∃ U ∈ nhds (c a),
                ∃ V ∈ nhds (c b),
                  ∀ x ∈ U,
                    ∀ y ∈ V,
                      ∃ c' a' b',
                        S.IsTimelikeCurve c' a' b' ∧
                          c' a' = x ∧
                            c' b' = y ∧
                              S.properTime c a b - η < S.properTime c' a' b' ∧
                                ∀ t ∈ Set.Icc a' b', c' t ∈ c '' Set.Icc a b ∪ W₁ ∪ W₂
```

#### `SingularityLab.Geometry.LorentzSpacetime.corner_TL`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u w v : X} {ℓ₁ ℓ₂ : ℝ} (σ₁ : S.GSeg u w ℓ₁) (σ₂ : S.GSeg w v ℓ₂),
  (∀ (c : ℝ), 0 < c → SingularityLab.Geometry.vel σ₂.γ 0 ≠ c • SingularityLab.Geometry.vel σ₁.γ 1) → S.TL u v (ℓ₁ + ℓ₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {u v : X} →
                          {ℓ : ℝ} →
                            {motive : S.GSeg u v ℓ → Sort u} →
                              (t : S.GSeg u v ℓ) →
                                ((γ : ℝ → X) →
                                    (J : Set ℝ) →
                                      (geo : S.IsSpacetimeGeodesic γ J) →
                                        (sub : Set.Icc 0 1 ⊆ J) →
                                          (start : γ 0 = u) →
                                            (stop : γ 1 = v) →
                                              (len : S.properTime γ 0 1 = ℓ) →
                                                (cone :
                                                    ∀ s ∈ Set.Icc 0 1,
                                                      S.CCone (γ s) (SingularityLab.Geometry.vel γ s)) →
                                                  motive
                                                    { γ := γ, J := J, geo := geo, sub := sub, start := start,
                                                      stop := stop, len := len, cone := cone }) →
                                  motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.geo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} (self : S.GSeg u v ℓ),
  S.IsSpacetimeGeodesic self.γ self.J
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.seg`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} →
                          {c : ℕ → ℝ → X} →
                            {a b : ℕ → ℝ} →
                              {x : X} →
                                (self : S.Chain 𝒰 c a b x) → (j : ℕ) → S.GSeg (self.y j) (self.y (j + 1)) (self.ℓ j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.LCChart.TL_of_relT`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {p : X} (L : S.LCChart p) {x y : X},
  x ∈ L.R →
    y ∈ L.R →
      L.RelT x y → ∀ {r : ℝ}, r < SingularityLab.Geometry.LorentzSpacetime.radRho L.D (↑L.e x) (↑L.e y) → S.TL x y r
```

#### `SingularityLab.Geometry.LorentzSpacetime.GSeg.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {u v : X} {ℓ : ℝ} [inst_9 : SizeOf E] [inst_10 : SizeOf X]
  (γ : ℝ → X) (J : Set ℝ) (geo : S.IsSpacetimeGeodesic γ J) (sub : Set.Icc 0 1 ⊆ J) (start : γ 0 = u) (stop : γ 1 = v)
  (len : S.properTime γ 0 1 = ℓ) (cone : ∀ s ∈ Set.Icc 0 1, S.CCone (γ s) (SingularityLab.Geometry.vel γ s)),
  sizeOf { γ := γ, J := J, geo := geo, sub := sub, start := start, stop := stop, len := len, cone := cone } =
    1 + sizeOf geo + sizeOf start + sizeOf stop + sizeOf len
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {𝒰 : Ultrafilter ℕ} {c : ℕ → ℝ → X} {a b : ℕ → ℝ} {x : X}
  (self : S.Chain 𝒰 c a b x) (j : ℕ),
  ∀ᶠ (n : ℕ) in ↑𝒰, a n ≤ self.t j n ∧ self.t j n ≤ self.t (j + 1) n ∧ self.t (j + 1) n ≤ b n
```

#### `SingularityLab.Geometry.LorentzSpacetime.Chain.y`

def；公理 [propext, Classical.choice, Quot.sound]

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
                        {𝒰 : Ultrafilter ℕ} → {c : ℕ → ℝ → X} → {a b : ℕ → ℝ} → {x : X} → S.Chain 𝒰 c a b x → ℕ → X
```

## 模块 `SingularityLab.Geometry.HawkingPenrose`（13 项）

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose_inext`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological →
    S.AllInextCausalGeodesicsConjugate → ∀ {Z : Set X}, S.IsFutureTrapped Z ∨ S.IsPastTrapped Z → False
```

#### `SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate.allCausal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X}, S.AllInextCausalGeodesicsConjugate → S.AllCausalGeodesicsConjugate
```

#### `SingularityLab.Geometry.LorentzSpacetime.AllInextCausalGeodesicsConjugate`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureTrapped.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (Z : Set X),
  S.IsFutureTrapped Z = (Z.Nonempty ∧ S.IsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.EFut Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.NoPastEndIn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → [TopologicalSpace X] → (ℝ → X) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.stronglyCausal_of_HP`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological → S.AllCausalGeodesicsConjugate → ∀ (p : X), S.StronglyCausalAt p
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastTrapped`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureTrapped`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.AllCausalGeodesicsConjugate`

def；公理 [propext, Classical.choice, Quot.sound]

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

#### `SingularityLab.Geometry.LorentzSpacetime.NoFutureEndIn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {X : Type u_2} → [TopologicalSpace X] → (ℝ → X) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X},
  S.IsChronological → S.AllCausalGeodesicsConjugate → ∀ {Z : Set X}, S.IsFutureTrapped Z ∨ S.IsPastTrapped Z → False
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsPastTrapped.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (Z : Set X),
  S.IsPastTrapped Z = (Z.Nonempty ∧ S.IsAchronal Z ∧ IsClosed Z ∧ IsCompact (S.EPast Z))
```

#### `SingularityLab.Geometry.LorentzSpacetime.isPastTrapped_iff_rev`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {Z : Set X}, S.IsPastTrapped Z ↔ S.rev.IsFutureTrapped Z
```

## SG-02 模块中 SG-03 新增的 C¹ 加强版声明（5 项；原定理陈述不变）

#### `SingularityLab.Geometry.LorentzSpacetime.expVar_c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b : ℝ},
      Set.Icc a b ⊆ I →
        ∀ {V Z : ℝ → E},
          (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t) →
            (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ Z) t) →
              ∃ δ > 0,
                ∀ s ∈ Set.Icc (-δ) δ,
                  ∀ t ∈ Set.Icc a b,
                    ContinuousAt (fun t => S.expVar γ V Z (s, t)) t ∧
                      ContDiffAt ℝ 1 (fun t' => ↑(chartAt E (S.expVar γ V Z (s, t))) (S.expVar γ V Z (s, t'))) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_longer_pw_c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {n : ℕ} {τ : ℕ → ℝ},
      (∀ k < n, τ k ≤ τ (k + 1)) →
        Set.Icc (τ 0) (τ n) ⊆ I →
          (∀ t ∈ Set.Icc (τ 0) (τ n), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
            (∀ t ∈ Set.Icc (τ 0) (τ n), S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
              ∀ {V : ℕ → ℝ → E},
                (∀ k < n,
                    ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                      ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (V k)) t) →
                  (∀ k < n,
                      ∀ t ∈ Set.Icc (τ k) (τ (k + 1)), S.gA γ (S.covDA γ (V k)) (SingularityLab.Geometry.vel γ) t = 0) →
                    (∀ (k : ℕ), k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1))) →
                      V 0 (τ 0) = 0 →
                        V (n - 1) (τ n) = 0 →
                          ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0 →
                            ∃ s,
                              s ≠ 0 ∧
                                (∀ k < n,
                                    S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (fun x => 0) (s, t)) (τ k)
                                      (τ (k + 1))) ∧
                                  (∀ k < n,
                                      ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                                        ContinuousAt (fun t => S.expVar γ (V k) (fun x => 0) (s, t)) t ∧
                                          ContDiffAt ℝ 1
                                            (fun t' =>
                                              ↑(chartAt E (S.expVar γ (V k) (fun x => 0) (s, t)))
                                                (S.expVar γ (V k) (fun x => 0) (s, t')))
                                            t) ∧
                                    S.expVar γ (V 0) (fun x => 0) (s, τ 0) = γ (τ 0) ∧
                                      S.expVar γ (V (n - 1)) (fun x => 0) (s, τ n) = γ (τ n) ∧
                                        (∀ (k : ℕ),
                                            k + 1 < n →
                                              S.expVar γ (V k) (fun x => 0) (s, τ (k + 1)) =
                                                S.expVar γ (V (k + 1)) (fun x => 0) (s, τ (k + 1))) ∧
                                          S.properTime γ (τ 0) (τ n) <
                                            ∑ k ∈ Finset.range n,
                                              S.properTime (fun t => S.expVar γ (V k) (fun x => 0) (s, t)) (τ k)
                                                (τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_maximal_of_conjugate_c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b t₀ t₁ : ℝ},
      Set.Icc a b ⊆ I →
        a ≤ t₀ →
          t₁ < b →
            S.IsConjugateAlong γ I t₀ t₁ →
              (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
                (∀ t ∈ Set.Icc a b, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
                  ∃ τ σ,
                    τ 0 = a ∧
                      τ 3 = b ∧
                        (∀ k < 3, τ k ≤ τ (k + 1)) ∧
                          (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
                            (∀ k < 3,
                                ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                                  ContinuousAt (σ k) t ∧ ContDiffAt ℝ 1 (fun t' => ↑(chartAt E (σ k t)) (σ k t')) t) ∧
                              σ 0 (τ 0) = γ a ∧
                                σ 2 (τ 3) = γ b ∧
                                  (∀ (k : ℕ), k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) ∧
                                    S.properTime γ a b < ∑ k ∈ Finset.range 3, S.properTime (σ k) (τ k) (τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_timelike_pw_null_c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {n : ℕ} {τ : ℕ → ℝ},
      (∀ k < n, τ k ≤ τ (k + 1)) →
        Set.Icc (τ 0) (τ n) ⊆ I →
          (∀ t ∈ Set.Icc (τ 0) (τ n), S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
            (∀ t ∈ Set.Icc (τ 0) (τ n), SingularityLab.Geometry.vel γ t ≠ 0) →
              (∀ t ∈ Set.Icc (τ 0) (τ n), S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
                ∀ {L : ℝ → E},
                  S.IsParallelAlong γ L I →
                    (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) L t = -1) →
                      ∀ {V : ℕ → ℝ → E},
                        (∀ k < n, SingularityLab.Geometry.SmoothAlong γ (V k) I) →
                          (∀ k < n,
                              ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                                S.gA γ (S.covDA γ (V k)) (SingularityLab.Geometry.vel γ) t = 0) →
                            (∀ (k : ℕ), k + 1 < n → V k (τ (k + 1)) = V (k + 1) (τ (k + 1))) →
                              V 0 (τ 0) = 0 →
                                V (n - 1) (τ n) = 0 →
                                  ∑ k ∈ Finset.range n, S.indexA γ (V k) (τ k) (τ (k + 1)) < 0 →
                                    ∃ Z s,
                                      s ≠ 0 ∧
                                        (∀ k < n,
                                            S.IsFutureTimelikeOn (fun t => S.expVar γ (V k) (Z k) (s, t)) (τ k)
                                              (τ (k + 1))) ∧
                                          (∀ k < n,
                                              ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                                                ContinuousAt (fun t => S.expVar γ (V k) (Z k) (s, t)) t ∧
                                                  ContDiffAt ℝ 1
                                                    (fun t' =>
                                                      ↑(chartAt E (S.expVar γ (V k) (Z k) (s, t)))
                                                        (S.expVar γ (V k) (Z k) (s, t')))
                                                    t) ∧
                                            S.expVar γ (V 0) (Z 0) (s, τ 0) = γ (τ 0) ∧
                                              S.expVar γ (V (n - 1)) (Z (n - 1)) (s, τ n) = γ (τ n) ∧
                                                ∀ (k : ℕ),
                                                  k + 1 < n →
                                                    S.expVar γ (V k) (Z k) (s, τ (k + 1)) =
                                                      S.expVar γ (V (k + 1)) (Z (k + 1)) (s, τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelike_of_conjugate_null_c1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {a b t₀ t₁ : ℝ},
      Set.Icc a b ⊆ I →
        a ≤ t₀ →
          t₁ < b →
            S.IsConjugateAlong γ I t₀ t₁ →
              S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0 →
                SingularityLab.Geometry.vel γ t₀ ≠ 0 →
                  (∀ t ∈ Set.Icc a b, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
                    ∃ τ σ,
                      τ 0 = a ∧
                        τ 3 = b ∧
                          (∀ k < 3, τ k ≤ τ (k + 1)) ∧
                            (∀ k < 3, S.IsFutureTimelikeOn (σ k) (τ k) (τ (k + 1))) ∧
                              (∀ k < 3,
                                  ∀ t ∈ Set.Icc (τ k) (τ (k + 1)),
                                    ContinuousAt (σ k) t ∧ ContDiffAt ℝ 1 (fun t' => ↑(chartAt E (σ k t)) (σ k t')) t) ∧
                                σ 0 (τ 0) = γ a ∧
                                  σ 2 (τ 3) = γ b ∧ ∀ (k : ℕ), k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))
```

审计结论行：`SG-AUDIT PASS: 2366 constants checked (1780 public listed); every axiom closure ⊆ [propext,`
