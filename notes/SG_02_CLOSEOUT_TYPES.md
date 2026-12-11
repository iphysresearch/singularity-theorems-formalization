# SG-02 收束完整类型附录（自动生成自 `logs/sg02c_run1/audit.log`）

收束新增 21 个模块（出现 21 个）中共 512 个公开声明；类型为 Lean 实际打印。

未出现的模块：无。

## 模块 `SingularityLab.Analysis.Nemytskii`（11 项）

#### `SingularityLab.Analysis.appL_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] {G : Type u_2} {H : Type u_3}
  [inst_2 : NormedAddCommGroup G] [inst_3 : NormedSpace ℝ G] [inst_4 : NormedAddCommGroup H] [inst_5 : NormedSpace ℝ H]
  (Φ : C(K, G →L[ℝ] H)) (α : C(K, G)) (τ : K), ((SingularityLab.Analysis.appL Φ) α) τ = (Φ τ) (α τ)
```

#### `SingularityLab.Analysis.contDiffAt_nem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] {G : Type u} [inst_2 : NormedAddCommGroup G]
  [inst_3 : NormedSpace ℝ G] [FiniteDimensional ℝ G] {W : Set G},
  IsOpen W →
    ∀ (n : ℕ) {H : Type u} [inst_5 : NormedAddCommGroup H] [inst_6 : NormedSpace ℝ H] {g : G → H},
      ContDiffOn ℝ (↑⊤) g W →
        ∀ {β : C(K, G)}, (∀ (τ : K), β τ ∈ W) → ContDiffAt ℝ (↑n) (SingularityLab.Analysis.nem g) β
```

#### `SingularityLab.Analysis.appL`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {K : Type u_1} →
  [inst : TopologicalSpace K] →
    [CompactSpace K] →
      {G : Type u_2} →
        {H : Type u_3} →
          [inst_2 : NormedAddCommGroup G] →
            [inst_3 : NormedSpace ℝ G] →
              [inst_4 : NormedAddCommGroup H] → [inst_5 : NormedSpace ℝ H] → C(K, G →L[ℝ] H) →L[ℝ] C(K, G) →L[ℝ] C(K, H)
```

#### `SingularityLab.Analysis.appL.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] {G : Type u_2} {H : Type u_3}
  [inst_2 : NormedAddCommGroup G] [inst_3 : NormedSpace ℝ G] [inst_4 : NormedAddCommGroup H] [inst_5 : NormedSpace ℝ H],
  SingularityLab.Analysis.appL = SingularityLab.Analysis.appL
```

#### `SingularityLab.Analysis.hasFDerivAt_nem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] {G : Type u_2} {H : Type u_3}
  [inst_2 : NormedAddCommGroup G] [inst_3 : NormedSpace ℝ G] [inst_4 : NormedAddCommGroup H] [inst_5 : NormedSpace ℝ H]
  [FiniteDimensional ℝ G] {g : G → H} {W : Set G},
  IsOpen W →
    ContDiffOn ℝ 1 g W →
      ∀ {β : C(K, G)},
        (∀ (τ : K), β τ ∈ W) →
          HasFDerivAt (SingularityLab.Analysis.nem g)
            (SingularityLab.Analysis.appL (SingularityLab.Analysis.nem (fderiv ℝ g) β)) β
```

#### `SingularityLab.Analysis.nem.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] {G : Type u_2} {H : Type u_3} [inst_1 : NormedAddCommGroup G]
  [inst_2 : NormedAddCommGroup H] (g : G → H) (α : C(K, G)),
  SingularityLab.Analysis.nem g α =
    if h : Continuous fun τ => g (α τ) then { toFun := fun τ => g (α τ), continuous_toFun := h } else 0
```

#### `SingularityLab.Analysis.contDiffAt_nem_top`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] {G H : Type u} [inst_2 : NormedAddCommGroup G]
  [inst_3 : NormedSpace ℝ G] [FiniteDimensional ℝ G] [inst_5 : NormedAddCommGroup H] [inst_6 : NormedSpace ℝ H]
  {W : Set G},
  IsOpen W →
    ∀ {g : G → H},
      ContDiffOn ℝ (↑⊤) g W →
        ∀ {β : C(K, G)}, (∀ (τ : K), β τ ∈ W) → ContDiffAt ℝ (↑⊤) (SingularityLab.Analysis.nem g) β
```

#### `SingularityLab.Analysis.nem_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] {G : Type u_2} {H : Type u_3}
  [inst_2 : NormedAddCommGroup G] [NormedSpace ℝ G] [inst_4 : NormedAddCommGroup H] [NormedSpace ℝ H] {g : G → H}
  {α : C(K, G)}, (Continuous fun τ => g (α τ)) → ∀ (τ : K), (SingularityLab.Analysis.nem g α) τ = g (α τ)
```

#### `SingularityLab.Analysis.isOpen_mapsTo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] {G : Type u_2} [inst_2 : NormedAddCommGroup G]
  [NormedSpace ℝ G] {W : Set G}, IsOpen W → IsOpen {α | ∀ (τ : K), α τ ∈ W}
```

#### `SingularityLab.Analysis.continuous_comp_of_mapsTo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] {G : Type u_2} {H : Type u_3}
  [inst_2 : NormedAddCommGroup G] [NormedSpace ℝ G] [inst_4 : NormedAddCommGroup H] [NormedSpace ℝ H] {g : G → H}
  {W : Set G}, ContinuousOn g W → ∀ {α : C(K, G)}, (∀ (τ : K), α τ ∈ W) → Continuous fun τ => g (α τ)
```

#### `SingularityLab.Analysis.nem`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {K : Type u_1} →
  [inst : TopologicalSpace K] →
    {G : Type u_2} →
      {H : Type u_3} → [inst_1 : NormedAddCommGroup G] → [inst_2 : NormedAddCommGroup H] → (G → H) → C(K, G) → C(K, H)
```

## 模块 `SingularityLab.Analysis.FlowSmooth`（17 项）

#### `SingularityLab.Analysis.norm_ext_le`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] [NormedSpace ℝ F] (α : C(↑(Set.Icc a b), F))
  (τ : ℝ), ‖SingularityLab.Analysis.ext hab α τ‖ ≤ ‖α‖
```

#### `SingularityLab.Analysis.ext.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] (α α_1 : C(↑(Set.Icc a b), F)),
  α = α_1 → ∀ (a_1 a_2 : ℝ), a_1 = a_2 → SingularityLab.Analysis.ext hab α a_1 = SingularityLab.Analysis.ext hab α_1 a_2
```

#### `SingularityLab.Analysis.constL_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] (x : F)
  (τ : ↑(Set.Icc a b)), (SingularityLab.Analysis.constL x) τ = x
```

#### `SingularityLab.Analysis.intL`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {a b : ℝ} →
  a ≤ b →
    {F : Type u_1} →
      [inst : NormedAddCommGroup F] → [inst_1 : NormedSpace ℝ F] → C(↑(Set.Icc a b), F) →L[ℝ] C(↑(Set.Icc a b), F)
```

#### `SingularityLab.Analysis.pairL`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {a b : ℝ} →
  {F : Type u_1} →
    [inst : NormedAddCommGroup F] →
      [inst_1 : NormedSpace ℝ F] →
        {P : Type u_2} →
          [inst_2 : NormedAddCommGroup P] →
            [inst_3 : NormedSpace ℝ P] → P × C(↑(Set.Icc a b), F) →L[ℝ] C(↑(Set.Icc a b), P × F)
```

#### `SingularityLab.Analysis.exists_smooth_solution`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {P : Type} {F : Type u} [inst : NormedAddCommGroup P] [inst_1 : NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : P × F → F} {W : Set (P × F)},
  IsOpen W →
    ContDiffOn ℝ (↑⊤) f W →
      ∀ {a b : ℝ},
        a ≤ b →
          0 ∈ Set.Icc a b →
            ∀ {p₀ : P} {α₀ : ℝ → F},
              (∀ τ ∈ Set.Icc a b, HasDerivAt α₀ (f (p₀, α₀ τ)) τ) →
                (∀ τ ∈ Set.Icc a b, (p₀, α₀ τ) ∈ W) →
                  ∃ U sol,
                    IsOpen U ∧
                      (p₀, α₀ 0) ∈ U ∧
                        (∀ q ∈ U,
                            sol q 0 = q.2 ∧
                              (∀ τ ∈ Set.Icc a b, (q.1, sol q τ) ∈ W) ∧
                                ∀ τ ∈ Set.Ioo a b, HasDerivAt (sol q) (f (q.1, sol q τ)) τ) ∧
                          (∀ τ ∈ Set.Icc a b, ContDiffAt ℝ (↑⊤) (fun q => sol q τ) (p₀, α₀ 0)) ∧
                            ∀ τ ∈ Set.Icc a b, sol (p₀, α₀ 0) τ = α₀ τ
```

#### `SingularityLab.Analysis.intL.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F],
  SingularityLab.Analysis.intL hab = SingularityLab.Analysis.intL hab
```

#### `SingularityLab.Analysis.uIcc_subset_Icc_of_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b τ : ℝ}, 0 ∈ Set.Icc a b → τ ∈ Set.Icc a b → Set.uIcc 0 τ ⊆ Set.Icc a b
```

#### `SingularityLab.Analysis.volterra_unique`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {a b : ℝ}
  {A : ℝ → F →L[ℝ] F},
  Continuous A →
    a ≤ b →
      0 ∈ Set.Icc a b →
        ∀ {u : ℝ → F},
          ContinuousOn u (Set.Icc a b) →
            (∀ τ ∈ Set.Icc a b, u τ = ∫ (s : ℝ) in 0..τ, (A s) (u s)) → ∀ τ ∈ Set.Icc a b, u τ = 0
```

#### `SingularityLab.Analysis.pairL_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {P : Type u_2}
  [inst_3 : NormedAddCommGroup P] [inst_4 : NormedSpace ℝ P] (q : P × C(↑(Set.Icc a b), F)) (τ : ↑(Set.Icc a b)),
  (SingularityLab.Analysis.pairL q) τ = (q.1, q.2 τ)
```

#### `SingularityLab.Analysis.constL`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {a b : ℝ} → {F : Type u_1} → [inst : NormedAddCommGroup F] → [inst_1 : NormedSpace ℝ F] → F →L[ℝ] C(↑(Set.Icc a b), F)
```

#### `SingularityLab.Analysis.ext_of_mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] [NormedSpace ℝ F] (α : C(↑(Set.Icc a b), F))
  {τ : ℝ} (hτ : τ ∈ Set.Icc a b), SingularityLab.Analysis.ext hab α τ = α ⟨τ, hτ⟩
```

#### `SingularityLab.Analysis.volterra_exists`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {a b : ℝ}
  {A : ℝ → F →L[ℝ] F},
  Continuous A →
    ∀ {g : ℝ → F},
      Continuous g →
        0 ∈ Set.Icc a b →
          ∃ u, ContinuousOn u (Set.Icc a b) ∧ ∀ τ ∈ Set.Icc a b, u τ = g τ + ∫ (s : ℝ) in 0..τ, (A s) (u s)
```

#### `SingularityLab.Analysis.intL_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [CompleteSpace F]
  (α : C(↑(Set.Icc a b), F)) (τ : ↑(Set.Icc a b)),
  ((SingularityLab.Analysis.intL hab) α) τ = ∫ (s : ℝ) in 0..↑τ, SingularityLab.Analysis.ext hab α s
```

#### `SingularityLab.Analysis.ext.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] (α : C(↑(Set.Icc a b), F)),
  SingularityLab.Analysis.ext hab α = Set.IccExtend hab ⇑α
```

#### `SingularityLab.Analysis.ext`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {a b : ℝ} → a ≤ b → {F : Type u_1} → [inst : NormedAddCommGroup F] → C(↑(Set.Icc a b), F) → ℝ → F
```

#### `SingularityLab.Analysis.continuous_ext`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {a b : ℝ} (hab : a ≤ b) {F : Type u_1} [inst : NormedAddCommGroup F] [NormedSpace ℝ F] (α : C(↑(Set.Icc a b), F)),
  Continuous (SingularityLab.Analysis.ext hab α)
```

## 模块 `SingularityLab.Analysis.ParamIntegral`（3 项）

#### `SingularityLab.Analysis.neg_of_deriv2_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {φ φ₁ φ₂ : ℝ → ℝ} {δ : ℝ},
  0 < δ →
    (∀ s ∈ Set.Icc (-δ) δ, HasDerivAt φ (φ₁ s) s) →
      (∀ s ∈ Set.Icc (-δ) δ, HasDerivAt φ₁ (φ₂ s) s) →
        φ 0 = 0 → φ₁ 0 = 0 → (∀ s ∈ Set.Icc (-δ) δ, φ₂ s < 0) → ∀ s ∈ Set.Icc (-δ) δ, s ≠ 0 → φ s < 0
```

#### `SingularityLab.Analysis.lt_of_deriv2_pos`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {L L₁ : ℝ → ℝ} {δ c : ℝ},
  0 < δ →
    (∀ s ∈ Set.Ioo (-δ) δ, HasDerivAt L (L₁ s) s) →
      L₁ 0 = 0 → 0 < c → HasDerivAt L₁ c 0 → ∃ ε > 0, ∀ (s : ℝ), s ≠ 0 → |s| < ε → L 0 < L s
```

#### `SingularityLab.Analysis.hasDerivAt_integral_param`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {f : ℝ × ℝ → ℝ} {a b δ : ℝ},
  a ≤ b →
    (∀ s ∈ Set.Icc (-δ) δ, ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 f (s, t)) →
      ∀ {s₀ : ℝ},
        s₀ ∈ Set.Ioo (-δ) δ →
          HasDerivAt (fun s => ∫ (t : ℝ) in a..b, f (s, t)) (∫ (t : ℝ) in a..b, (fderiv ℝ f (s₀, t)) (1, 0)) s₀
```

## 模块 `SingularityLab.Geometry.Along`（51 项）

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.chart_Ioo`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t ε : ℝ},
      0 < ε →
        Set.Ioo (t - ε) (t + ε) ⊆ I →
          (∀ s ∈ Set.Ioo (t - ε) (t + ε), γ s ∈ e.source) →
            (S.metric e he).IsGeodesic (fun s => ↑e (γ s)) (Set.Ioo (t - ε) (t + ε))
```

#### `SingularityLab.Geometry.differentiableAt_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e : OpenPartialHomeomorph X E}, e ∈ atlas E X → γ t ∈ e.source → DifferentiableAt ℝ (fun s => ↑e (γ s)) t
```

#### `SingularityLab.Geometry.transition_apply_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [ChartedSpace E X] {e e' : OpenPartialHomeomorph X E} {x : X},
  x ∈ e.source → ↑(SingularityLab.Geometry.transition e e') (↑e x) = ↑e' x
```

#### `SingularityLab.Geometry.vel`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.g_trD`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {x : X},
  x ∈ e.source →
    x ∈ e'.source →
      ∀ (u v : E),
        (((S.metric e he).g (↑e x)) u) v =
          (((S.metric e' he').g (↑e' x)) ((SingularityLab.Geometry.trD e e' x) u))
            ((SingularityLab.Geometry.trD e e' x) v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.met.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), S.met x = S.metric (chartAt E x) ⋯
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X),
  γ t ∈ e.source →
    S.gA γ V W t =
      (((S.metric e he).g (↑e (γ t))) (SingularityLab.Geometry.rep e γ V t)) (SingularityLab.Geometry.rep e γ W t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.rep_covDA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
      ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
        γ t ∈ e.source →
          SingularityLab.Geometry.rep e γ (S.covDA γ V) t =
            (S.metric e he).covD (fun s => ↑e (γ s)) (SingularityLab.Geometry.rep e γ V) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricA`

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

#### `SingularityLab.Geometry.LorentzSpacetime.met`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → SingularityLab.Geometry.LorentzMetric E
```

#### `SingularityLab.Geometry.LorentzSpacetime.riemA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {U V W : ℝ → E} {t : ℝ} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X),
  γ t ∈ e.source →
    SingularityLab.Geometry.rep e γ (S.riemA γ U V W) t =
      (S.metric e he).riem (↑e (γ t)) (SingularityLab.Geometry.rep e γ U t) (SingularityLab.Geometry.rep e γ V t)
        (SingularityLab.Geometry.rep e γ W t)
```

#### `SingularityLab.Geometry.differentiableAt_rep`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e e' : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        e' ∈ atlas E X →
          γ t ∈ e.source →
            γ t ∈ e'.source →
              DifferentiableAt ℝ (SingularityLab.Geometry.rep e γ V) t →
                DifferentiableAt ℝ (SingularityLab.Geometry.rep e' γ V) t
```

#### `SingularityLab.Geometry.LorentzMetric.covD_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ},
  γ₁ =ᶠ[nhds t] γ₂ → V₁ =ᶠ[nhds t] V₂ → M.covD γ₁ V₁ t = M.covD γ₂ V₂ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.covDA_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {t : ℝ}, t ∈ I → S.covDA γ (SingularityLab.Geometry.vel γ) t = 0
```

#### `SingularityLab.Geometry.eventually_mem_source`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  ContinuousAt γ t → ∀ {e : OpenPartialHomeomorph X E}, γ t ∈ e.source → ∀ᶠ (s : ℝ) in nhds t, γ s ∈ e.source
```

#### `SingularityLab.Geometry.LorentzSpacetime.riemA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → (ℝ → E) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.rep_add`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (e : OpenPartialHomeomorph X E) (γ : ℝ → X)
  (V W : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.rep e γ (V + W) t = SingularityLab.Geometry.rep e γ V t + SingularityLab.Geometry.rep e γ W t
```

#### `SingularityLab.Geometry.rep`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → OpenPartialHomeomorph X E → (ℝ → X) → (ℝ → E) → ℝ → E
```

#### `SingularityLab.Geometry.rep_pref`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {γ : ℝ → X} {W : ℝ → E} {t : ℝ},
      γ t ∈ e.source → SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.pref e γ W) t = W t
```

#### `SingularityLab.Geometry.continuousAt_rep`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e e' : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        e' ∈ atlas E X →
          γ t ∈ e.source →
            γ t ∈ e'.source →
              DifferentiableAt ℝ (SingularityLab.Geometry.rep e γ V) t →
                ContinuousAt (SingularityLab.Geometry.rep e' γ V) t
```

#### `SingularityLab.Geometry.trD_comp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' e'' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      e'' ∈ atlas E X →
        ∀ {x : X},
          x ∈ e.source →
            x ∈ e'.source →
              x ∈ e''.source →
                SingularityLab.Geometry.trD e' e'' x ∘SL SingularityLab.Geometry.trD e e' x =
                  SingularityLab.Geometry.trD e e'' x
```

#### `SingularityLab.Geometry.trD.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  (e e' : OpenPartialHomeomorph X E) (x : X),
  SingularityLab.Geometry.trD e e' x = fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) (↑e x)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.continuousAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {t : ℝ}, t ∈ I → ContinuousAt γ t
```

#### `SingularityLab.Geometry.trD_injective`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X → ∀ {x : X}, x ∈ e.source → x ∈ e'.source → Function.Injective ⇑(SingularityLab.Geometry.trD e e' x)
```

#### `SingularityLab.Geometry.deriv_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        γ t ∈ e.source → deriv (fun s => ↑e (γ s)) t = SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.vel γ) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V : ℝ → E) (t : ℝ),
  S.covDA γ V t =
    (S.met (γ t)).covD (fun s => ↑(chartAt E (γ t)) (γ s)) (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t
```

#### `SingularityLab.Geometry.pref`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → OpenPartialHomeomorph X E → (ℝ → X) → (ℝ → E) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ → E
```

#### `SingularityLab.Geometry.trD`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] → OpenPartialHomeomorph X E → OpenPartialHomeomorph X E → X → E →L[ℝ] E
```

#### `SingularityLab.Geometry.rep_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  ContinuousAt γ t →
    ∀ {e e' : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        e' ∈ atlas E X →
          γ t ∈ e.source →
            γ t ∈ e'.source →
              SingularityLab.Geometry.rep e' γ V =ᶠ[nhds t] fun s =>
                (SingularityLab.Geometry.trD e e' (γ s)) (SingularityLab.Geometry.rep e γ V s)
```

#### `SingularityLab.Geometry.differentiableAt_fderiv_transition`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ∀ {y : E},
        y ∈ (SingularityLab.Geometry.transition e e').source →
          DifferentiableAt ℝ (fderiv ℝ ↑(SingularityLab.Geometry.transition e e')) y
```

#### `SingularityLab.Geometry.chart_curve_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  ContinuousAt γ t →
    ∀ {e e' : OpenPartialHomeomorph X E},
      γ t ∈ e.source → (fun s => ↑e' (γ s)) =ᶠ[nhds t] fun s => ↑(SingularityLab.Geometry.transition e e') (↑e (γ s))
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.curveDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {t : ℝ}, t ∈ I → SingularityLab.Geometry.CurveDiffAt γ t
```

#### `SingularityLab.Geometry.mem_transition_source`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [ChartedSpace E X] {e e' : OpenPartialHomeomorph X E} {x : X},
  x ∈ e.source → x ∈ e'.source → ↑e x ∈ (SingularityLab.Geometry.transition e e').source
```

#### `SingularityLab.Geometry.LorentzSpacetime.riem_trD`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
  (he' : e' ∈ atlas E X) {x : X},
  x ∈ e.source →
    x ∈ e'.source →
      ∀ (u v w : E),
        (SingularityLab.Geometry.trD e e' x) ((S.metric e he).riem (↑e x) u v w) =
          (S.metric e' he').riem (↑e' x) ((SingularityLab.Geometry.trD e e' x) u)
            ((SingularityLab.Geometry.trD e e' x) v) ((SingularityLab.Geometry.trD e e' x) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  ContinuousAt γ t →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
      γ t ∈ e.source →
        S.gA γ V W =ᶠ[nhds t] fun s =>
          (((S.metric e he).g (↑e (γ s))) (SingularityLab.Geometry.rep e γ V s)) (SingularityLab.Geometry.rep e γ W s)
```

#### `SingularityLab.Geometry.transition_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [ChartedSpace E X] (e e' : OpenPartialHomeomorph X E) (y : E),
  ↑(SingularityLab.Geometry.transition e e') y = ↑e' (↑e.symm y)
```

#### `SingularityLab.Geometry.pref_rep`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
      γ t ∈ e.source → SingularityLab.Geometry.pref e γ (SingularityLab.Geometry.rep e γ V) t = V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_gA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
      DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t →
        HasDerivAt (S.gA γ V W) (S.gA γ (S.covDA γ V) W t + S.gA γ V (S.covDA γ W) t) t
```

#### `SingularityLab.Geometry.curveDiffAt_of_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  ContinuousAt γ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        γ t ∈ e.source → DifferentiableAt ℝ (fun s => ↑e (γ s)) t → SingularityLab.Geometry.CurveDiffAt γ t
```

#### `SingularityLab.Geometry.rep_chartAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.rep (chartAt E (γ t)) γ V t = V t
```

#### `SingularityLab.Geometry.trD_self`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e : OpenPartialHomeomorph X E} {x : X},
  x ∈ e.source → SingularityLab.Geometry.trD e e x = ContinuousLinearMap.id ℝ E
```

#### `SingularityLab.Geometry.CurveDiffAt`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → ℝ → Prop
```

#### `SingularityLab.Geometry.trD_inv`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    e' ∈ atlas E X →
      ∀ {x : X},
        x ∈ e.source →
          x ∈ e'.source → ∀ (u : E), (SingularityLab.Geometry.trD e' e x) ((SingularityLab.Geometry.trD e e' x) u) = u
```

#### `SingularityLab.Geometry.rep.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.rep e γ V t = (SingularityLab.Geometry.trD (chartAt E (γ t)) e (γ t)) (V t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_Ioo_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ : ℝ → X} {I : Set ℝ},
  IsOpen I →
    ∀ {t : ℝ},
      t ∈ I →
        ContinuousAt γ t →
          ∀ {e : OpenPartialHomeomorph X E},
            γ t ∈ e.source → ∃ ε > 0, Set.Ioo (t - ε) (t + ε) ⊆ I ∧ ∀ s ∈ Set.Ioo (t - ε) (t + ε), γ s ∈ e.source
```

#### `SingularityLab.Geometry.LorentzSpacetime.ricA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {t : ℝ} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X),
  γ t ∈ e.source →
    S.ricA γ t =
      (S.metric e he).ricci (↑e (γ t)) (SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.vel γ) t)
        (SingularityLab.Geometry.rep e γ (SingularityLab.Geometry.vel γ) t)
```

#### `SingularityLab.Geometry.transition_comp_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e e' e'' : OpenPartialHomeomorph X E} {x : X},
  x ∈ e.source →
    x ∈ e'.source →
      x ∈ e''.source →
        ↑(SingularityLab.Geometry.transition e e'') =ᶠ[nhds (↑e x)] fun y =>
          ↑(SingularityLab.Geometry.transition e' e'') (↑(SingularityLab.Geometry.transition e e') y)
```

#### `SingularityLab.Geometry.rep_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (c : ℝ)
  (V : ℝ → E) (t : ℝ), SingularityLab.Geometry.rep e γ (c • V) t = c • SingularityLab.Geometry.rep e γ V t
```

#### `SingularityLab.Geometry.hasDerivAt_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ : ℝ → X} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        γ t ∈ e.source →
          HasDerivAt (fun s => ↑e (γ s))
            ((SingularityLab.Geometry.trD (chartAt E (γ t)) e (γ t)) (SingularityLab.Geometry.vel γ t)) t
```

## 模块 `SingularityLab.Geometry.AlongODE`（49 项）

#### `SingularityLab.Geometry.LorentzSpacetime.geodesic_chart_pair`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ},
  S.IsSpacetimeGeodesic γ₁ I₁ →
    S.IsSpacetimeGeodesic γ₂ I₂ →
      ∀ {s : ℝ},
        s ∈ I₁ →
          s ∈ I₂ →
            γ₁ s = γ₂ s →
              ∃ ε > 0,
                Set.Ioo (s - ε) (s + ε) ⊆ I₁ ∩ I₂ ∧
                  (∀ r ∈ Set.Ioo (s - ε) (s + ε), γ₁ r ∈ (chartAt E (γ₁ s)).source ∧ γ₂ r ∈ (chartAt E (γ₁ s)).source) ∧
                    (S.metric (chartAt E (γ₁ s)) ⋯).IsGeodesic (fun r => ↑(chartAt E (γ₁ s)) (γ₁ r))
                        (Set.Ioo (s - ε) (s + ε)) ∧
                      (S.metric (chartAt E (γ₁ s)) ⋯).IsGeodesic (fun r => ↑(chartAt E (γ₁ s)) (γ₂ r))
                        (Set.Ioo (s - ε) (s + ε))
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) (t₀ : ℝ) (J : Set ℝ),
  let G := {J | ∃ γ', S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧ SingularityLab.Geometry.vel γ' t₀ = v};
  ∀ (motive : J ∈ G → Prop) (x : J ∈ G),
    (∀ (γ' : ℝ → X) (hγ' : S.IsSpacetimeGeodesic γ' J)
        (right : t₀ ∈ J ∧ γ' t₀ = p ∧ SingularityLab.Geometry.vel γ' t₀ = v), motive ⋯) →
      motive x
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ J₁ J₂ : ℝ → E} {I K : Set ℝ},
  M.IsGeodesic γ I →
    IsOpen K →
      K ⊆ I →
        M.IsJacobiField γ J₁ K →
          M.IsJacobiField γ J₂ K →
            ∀ {t₀ : ℝ}, t₀ ∈ K → J₁ t₀ = J₂ t₀ → M.covD γ J₁ t₀ = M.covD γ J₂ t₀ → J₁ =ᶠ[nhds t₀] J₂
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_parallelAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {t₀ : ℝ}, t₀ ∈ I → ∀ (v : E), ∃ V, S.IsParallelAlong γ V I ∧ V t₀ = v
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  V =ᶠ[nhds t] W → S.covDA γ V t = S.covDA γ W t
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ J : ℝ → E} {K K' : Set ℝ},
  M.IsJacobiField γ J K → K' ⊆ K → M.IsJacobiField γ J K'
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_spacetimeGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) (t₀ : ℝ),
  ∃ ε > 0, ∃ γ, γ t₀ = p ∧ SingularityLab.Geometry.vel γ t₀ = v ∧ S.IsSpacetimeGeodesic γ (Set.Ioo (t₀ - ε) (t₀ + ε))
```

#### `SingularityLab.Geometry.glue_exists`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {α : Type u_1} {β : Type u_2} {I : Set ℝ},
  IsPreconnected I →
    ∀ (Q : (ℝ → α) → ℝ → Prop) (init : (ℝ → α) → ℝ → β),
      (∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[nhds t] g → Q f t → Q g t) →
        (∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[nhds t] g → init f t = init g t) →
          (∀ t ∈ I,
              ∃ K,
                IsOpen K ∧
                  IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧ ∀ s ∈ K, ∀ (b : β), ∃ f, (∀ r ∈ K, Q f r) ∧ init f s = b) →
            (∀ {K : Set ℝ} {f g : ℝ → α},
                IsOpen K →
                  IsPreconnected K →
                    K ⊆ I → (∀ r ∈ K, Q f r) → (∀ r ∈ K, Q g r) → ∀ s ∈ K, init f s = init g s → Set.EqOn f g K) →
              ∀ {t₀ : ℝ}, t₀ ∈ I → ∀ (b : β), ∃ f, (∀ r ∈ I, Q f r) ∧ init f t₀ = b
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiSys_apply`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} (γ : ℝ → E) (t : ℝ) (q : E × E),
  (M.jacobiSys γ t) q =
    (q.2 - ((M.Γ (γ t)) (deriv γ t)) q.1, -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) - ((M.Γ (γ t)) (deriv γ t)) q.2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ParallelAt`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ → Prop
```

#### `SingularityLab.Geometry.subset_of_open_closed.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K : Set ℝ} (u : Set ℝ) (s : ℝ) (motive : s ∈ closure u ∩ K → Prop) (x : s ∈ closure u ∩ K),
  (∀ (hs : s ∈ closure u) (hsK : s ∈ K), motive ⋯) → motive x
```

#### `SingularityLab.Geometry.rep_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {e : OpenPartialHomeomorph X E} {γ : ℝ → X}
  {V W : ℝ → E} {t : ℝ}, V =ᶠ[nhds t] W → SingularityLab.Geometry.rep e γ V =ᶠ[nhds t] SingularityLab.Geometry.rep e γ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsMaximalSpacetimeGeodesic`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.continuousAt_jacobiSys`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ∀ {t : ℝ}, t ∈ I → ContinuousAt (M.jacobiSys γ) t
```

#### `SingularityLab.Geometry.glue_exists.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {I : Set ℝ} (u : Set ℝ) (t : ℝ) (motive : t ∈ I ∩ closure u → Prop) (x : t ∈ I ∩ closure u),
  (∀ (h1 : t ∈ I) (h2 : t ∈ closure u), motive ⋯) → motive x
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.eqOn.match_1_1`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_1} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] {γ₁ γ₂ : ℝ → X} (s ε r : ℝ),
  let A := {s | γ₁ s = γ₂ s ∧ SingularityLab.Geometry.vel γ₁ s = SingularityLab.Geometry.vel γ₂ s};
  ∀ (motive : r ∈ A ∧ s - ε < r ∧ r < s + ε → Prop) (x : r ∈ A ∧ s - ε < r ∧ r < s + ε),
    (∀ (hxr : γ₁ r = γ₂ r) (hvr : SingularityLab.Geometry.vel γ₁ r = SingularityLab.Geometry.vel γ₂ r)
        (hr : s - ε < r ∧ r < s + ε), motive ⋯) →
      motive x
```

#### `SingularityLab.Geometry.pref.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (W : ℝ → E) (t : ℝ),
  SingularityLab.Geometry.pref e γ W t = (SingularityLab.Geometry.trD e (chartAt E (γ t)) (γ t)) (W t)
```

#### `SingularityLab.Geometry.subset_of_open_closed`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K A : Set ℝ},
  IsPreconnected K →
    (∀ s ∈ K, s ∈ A → ∀ᶠ (r : ℝ) in nhds s, r ∈ A) →
      (∀ s ∈ K, (∃ᶠ (r : ℝ) in nhds s, r ∈ A) → s ∈ A) → ∀ {s₀ : ℝ}, s₀ ∈ K → s₀ ∈ A → K ⊆ A
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ),
  S.gA γ V W t = (((S.met (γ t)).g (↑(chartAt E (γ t)) (γ t))) (V t)) (W t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.riemA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (U V W : ℝ → E) (t : ℝ),
  S.riemA γ U V W t = (S.met (γ t)).riem (↑(chartAt E (γ t)) (γ t)) (U t) (V t) (W t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_jacobiAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ}, t₀ ∈ I → ∀ (j p : E), ∃ J, S.IsJacobiAlong γ J I ∧ J t₀ = j ∧ S.covDA γ J t₀ = p
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.eqOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {K : Set ℝ},
      IsOpen K →
        IsPreconnected K →
          K ⊆ I →
            ∀ {J₁ J₂ : ℝ → E},
              S.IsJacobiAlong γ J₁ K →
                S.IsJacobiAlong γ J₂ K →
                  ∀ {s : ℝ}, s ∈ K → J₁ s = J₂ s → S.covDA γ J₁ s = S.covDA γ J₂ s → Set.EqOn J₁ J₂ K
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_3`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) (t₀ : ℝ) (J : Set ℝ),
  let G := {J | ∃ γ', S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧ SingularityLab.Geometry.vel γ' t₀ = v};
  ∀ (motive : J ∈ G → Prop) (x : J ∈ G),
    (∀ (w : ℝ → X) (left : S.IsSpacetimeGeodesic w J) (h0 : t₀ ∈ J)
        (right : w t₀ = p ∧ SingularityLab.Geometry.vel w t₀ = v), motive ⋯) →
      motive x
```

#### `SingularityLab.Geometry.LorentzSpacetime.JacobiAt`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ → Prop
```

#### `SingularityLab.Geometry.isPreconnected_inter_real`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {K L : Set ℝ}, IsPreconnected K → IsPreconnected L → IsPreconnected (K ∩ L)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.congr_mono`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ γ' : ℝ → X} {I J : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    IsOpen J → IsPreconnected J → J.Nonempty → J ⊆ I → Set.EqOn γ γ' J → S.IsSpacetimeGeodesic γ' J
```

#### `SingularityLab.Geometry.LorentzSpacetime.isJacobiAlong_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I K : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    IsOpen K →
      K ⊆ I →
        ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
          (∀ s ∈ K, γ s ∈ e.source) →
            ∀ {J : ℝ → E},
              S.IsJacobiAlong γ J K ↔
                (S.metric e he).IsJacobiField (fun s => ↑e (γ s)) (SingularityLab.Geometry.rep e γ J) K
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong.gA_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V W : ℝ → E},
      S.IsParallelAlong γ V I → S.IsParallelAlong γ W I → ∀ {s t : ℝ}, s ∈ I → t ∈ I → S.gA γ V W s = S.gA γ V W t
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiSys`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → ℝ → E × E →L[ℝ] E × E
```

#### `SingularityLab.Geometry.LorentzSpacetime.ParallelAt.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  V =ᶠ[nhds t] W → S.ParallelAt γ V t → S.ParallelAt γ W t
```

#### `SingularityLab.Geometry.LorentzSpacetime.vel_eq_iff_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ₁ γ₂ : ℝ → X} {r : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ₁ r →
    SingularityLab.Geometry.CurveDiffAt γ₂ r →
      γ₁ r = γ₂ r →
        ∀ {e : OpenPartialHomeomorph X E},
          e ∈ atlas E X →
            γ₁ r ∈ e.source →
              (deriv (fun s => ↑e (γ₁ s)) r = deriv (fun s => ↑e (γ₂ s)) r ↔
                SingularityLab.Geometry.vel γ₁ r = SingularityLab.Geometry.vel γ₂ r)
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobi_local_solvable`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ t ∈ I,
      ∃ K,
        IsOpen K ∧
          IsPreconnected K ∧
            t ∈ K ∧ K ⊆ I ∧ ∀ s ∈ K, ∀ (b : E × E), ∃ J, (∀ r ∈ K, S.JacobiAt γ J r) ∧ (J s, S.covDA γ J s) = b
```

#### `SingularityLab.Geometry.vel_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {γ γ' : ℝ → X} {t : ℝ},
  γ =ᶠ[nhds t] γ' → SingularityLab.Geometry.vel γ t = SingularityLab.Geometry.vel γ' t
```

#### `SingularityLab.Geometry.LorentzSpacetime.rep_covDA_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I K : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    IsOpen K →
      K ⊆ I →
        ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
          (∀ s ∈ K, γ s ∈ e.source) →
            ∀ {J : ℝ → E},
              (∀ s ∈ K, DifferentiableAt ℝ (SingularityLab.Geometry.rep e γ J) s) →
                ∀ {t : ℝ},
                  t ∈ K →
                    SingularityLab.Geometry.rep e γ (S.covDA γ J) =ᶠ[nhds t]
                      (S.metric e he).covD (fun s => ↑e (γ s)) (SingularityLab.Geometry.rep e γ J)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.sum`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {ι : Type u_3} (s : Finset ι) (c : ι → ℝ) {J : ι → ℝ → E},
      (∀ j ∈ s, S.IsJacobiAlong γ (J j) I) →
        S.IsJacobiAlong γ (fun τ => ∑ j ∈ s, c j • J j τ) I ∧
          ∀ t ∈ I, S.covDA γ (fun τ => ∑ j ∈ s, c j • J j τ) t = ∑ j ∈ s, c j • S.covDA γ (J j) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ J J' : ℝ → E} {K : Set ℝ},
  IsOpen K → M.IsJacobiField γ J K → Set.EqOn J J' K → M.IsJacobiField γ J' K
```

#### `SingularityLab.Geometry.LorentzMetric.jacobiSys.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (γ γ_1 : ℝ → E), γ = γ_1 → ∀ (t t_1 : ℝ), t = t_1 → M.jacobiSys γ t = M_1.jacobiSys γ_1 t_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) (t₀ : ℝ),
  ∃ γ I,
    t₀ ∈ I ∧
      γ t₀ = p ∧
        SingularityLab.Geometry.vel γ t₀ = v ∧
          S.IsMaximalSpacetimeGeodesic γ I ∧
            ∀ (γ' : ℝ → X) (J : Set ℝ),
              S.IsSpacetimeGeodesic γ' J →
                t₀ ∈ J → γ' t₀ = p → SingularityLab.Geometry.vel γ' t₀ = v → J ⊆ I ∧ Set.EqOn γ' γ J
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ γ' : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → Set.EqOn γ γ' I → M.IsGeodesic γ' I
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.eqOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ},
  S.IsSpacetimeGeodesic γ₁ I₁ →
    S.IsSpacetimeGeodesic γ₂ I₂ →
      ∀ {t₀ : ℝ},
        t₀ ∈ I₁ →
          t₀ ∈ I₂ →
            γ₁ t₀ = γ₂ t₀ →
              SingularityLab.Geometry.vel γ₁ t₀ = SingularityLab.Geometry.vel γ₂ t₀ →
                Set.EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧
                  Set.EqOn (SingularityLab.Geometry.vel γ₁) (SingularityLab.Geometry.vel γ₂) (I₁ ∩ I₂)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_maximal_spacetimeGeodesic.match_1_5`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) (t₀ : ℝ) (J : Set ℝ),
  let G := {J | ∃ γ', S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧ SingularityLab.Geometry.vel γ' t₀ = v};
  ∀ (motive : J ∈ G → Prop) (x : J ∈ G),
    (∀ (w : ℝ → X) (hγ' : S.IsSpacetimeGeodesic w J) (right : t₀ ∈ J ∧ w t₀ = p ∧ SingularityLab.Geometry.vel w t₀ = v),
        motive ⋯) →
      motive x
```

#### `SingularityLab.Geometry.vel.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (γ : ℝ → X) (t : ℝ),
  SingularityLab.Geometry.vel γ t = deriv (fun s => ↑(chartAt E (γ t)) (γ s)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  V =ᶠ[nhds t] W → S.covDA γ V =ᶠ[nhds t] S.covDA γ W
```

#### `SingularityLab.Geometry.LorentzSpacetime.JacobiAt.congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {J J' : ℝ → E} {t : ℝ},
  J =ᶠ[nhds t] J' → S.JacobiAt γ J t → S.JacobiAt γ J' t
```

#### `SingularityLab.Geometry.LorentzSpacetime.parallelAt_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V : ℝ → E} {t : ℝ},
  SingularityLab.Geometry.CurveDiffAt γ t →
    ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
      γ t ∈ e.source →
        (S.ParallelAt γ V t ↔
          HasDerivAt (SingularityLab.Geometry.rep e γ V)
            (-(((S.metric e he).Γ (↑e (γ t))) (deriv (fun s => ↑e (γ s)) t)) (SingularityLab.Geometry.rep e γ V t)) t)
```

#### `SingularityLab.Geometry.linear_eventuallyEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_1} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {A : ℝ → F →L[ℝ] F} {t₀ : ℝ},
  ContinuousAt A t₀ →
    ∀ {α β : ℝ → F},
      (∀ᶠ (t : ℝ) in nhds t₀, HasDerivAt α ((A t) (α t)) t) →
        (∀ᶠ (t : ℝ) in nhds t₀, HasDerivAt β ((A t) (β t)) t) → α t₀ = β t₀ → α =ᶠ[nhds t₀] β
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong.eqOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {K : Set ℝ},
      IsOpen K →
        IsPreconnected K →
          K ⊆ I →
            ∀ {V W : ℝ → E},
              S.IsParallelAlong γ V K → S.IsParallelAlong γ W K → ∀ {s : ℝ}, s ∈ K → V s = W s → Set.EqOn V W K
```

## 模块 `SingularityLab.Geometry.AlongFrame`（79 项）

#### `SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V : ℝ → E) (t : ℝ),
  S.indexIntegrandA γ V t =
    S.gA γ (S.covDA γ V) (S.covDA γ V) t -
      S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.perp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → ∀ t ∈ I, ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.chartFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I L : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    ∀ {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X),
      SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
        (S.metric c hc).IsTimelikeFrame (fun s => ↑c (γ s)) (fun i => SingularityLab.Geometry.rep c γ (e i)) L
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.sub`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ}, SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → L ⊆ I
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_chartPiece`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t : ℝ},
      t ∈ I →
        ∃ ε > 0, SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I (chartAt E (γ t)) (Set.Ioo (t - ε) (t + ε))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I L : Set ℝ} {e : OpenPartialHomeomorph X E},
  SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L →
    S.IsSpacetimeGeodesic γ I → ∀ (he : e ∈ atlas E X), (S.metric e he).IsGeodesic (fun s => ↑e (γ s)) L
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_det_zero_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {a b : ℝ},
          a ∈ I →
            b ∈ I →
              a < b →
                (∀ (j : Fin d), J j a = 0) →
                  (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                    (S.jacobiMatA γ e J b).det = 0 → S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA`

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
                        {d : ℕ} → (ℝ → X) → (Fin d → ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.compsA`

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
                        {d : ℕ} → (ℝ → X) → (Fin d → ℝ → E) → (ℝ → E) → ℝ → Fin d → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} → [inst_1 : TopologicalSpace X] → (ℝ → X) → Set ℝ → OpenPartialHomeomorph X E → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA_trace_null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → Module.finrank ℝ E = d + 1 + 1 → ∀ {t : ℝ}, t ∈ I → (S.tidalA γ e t).trace = S.ricA γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.geod`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → S.IsSpacetimeGeodesic γ I
```

#### `SingularityLab.Geometry.LorentzSpacetime.matrix_data_of_local`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
      (∀ t ∈ I,
          ∀ ε > 0,
            SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I (chartAt E (γ t)) (Set.Ioo (t - ε) (t + ε)) →
              SingularityLab.MatrixODE.HasMDerivAt
                  ((S.metric (chartAt E (γ t)) ⋯).jacobiMat (fun r => ↑(chartAt E (γ t)) (γ r))
                    (fun i => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (e i)) fun j =>
                    SingularityLab.Geometry.rep (chartAt E (γ t)) γ (J j))
                  ((S.metric (chartAt E (γ t)) ⋯).jacobiMat' (fun r => ↑(chartAt E (γ t)) (γ r))
                    (fun i => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (e i))
                    (fun j => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (J j)) t)
                  t ∧
                SingularityLab.MatrixODE.HasMDerivAt
                  ((S.metric (chartAt E (γ t)) ⋯).jacobiMat' (fun r => ↑(chartAt E (γ t)) (γ r))
                    (fun i => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (e i)) fun j =>
                    SingularityLab.Geometry.rep (chartAt E (γ t)) γ (J j))
                  (-((S.metric (chartAt E (γ t)) ⋯).tidal (fun r => ↑(chartAt E (γ t)) (γ r))
                        (fun i => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (e i)) t *
                      (S.metric (chartAt E (γ t)) ⋯).jacobiMat (fun r => ↑(chartAt E (γ t)) (γ r))
                        (fun i => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (e i))
                        (fun j => SingularityLab.Geometry.rep (chartAt E (γ t)) γ (J j)) t))
                  t) →
        ∀ {t : ℝ},
          t ∈ I →
            SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t ∧
              SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J) (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.vel_ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ}, t₀ ∈ I → SingularityLab.Geometry.vel γ t₀ ≠ 0 → ∀ {t : ℝ}, t ∈ I → SingularityLab.Geometry.vel γ t ≠ 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.casesOn`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {l : ℝ → E} →
                              {e : Fin d → ℝ → E} →
                                {I : Set ℝ} →
                                  {motive : S.IsNullFrameAlong γ l e I → Sort u} →
                                    (t : S.IsNullFrameAlong γ l e I) →
                                      ((geod : S.IsSpacetimeGeodesic γ I) →
                                          (parallel_l : S.IsParallelAlong γ l I) →
                                            (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                              (null :
                                                  ∀ t ∈ I,
                                                    S.gA γ (SingularityLab.Geometry.vel γ)
                                                        (SingularityLab.Geometry.vel γ) t =
                                                      0) →
                                                (null_l : ∀ t ∈ I, S.gA γ l l t = 0) →
                                                  (cross : ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) l t = -1) →
                                                    (perp_k :
                                                        ∀ t ∈ I,
                                                          ∀ (i : Fin d),
                                                            S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                                      (perp_l : ∀ t ∈ I, ∀ (i : Fin d), S.gA γ l (e i) t = 0) →
                                                        (orthonormal :
                                                            ∀ t ∈ I,
                                                              ∀ (i j : Fin d),
                                                                S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                                          motive ⋯) →
                                        motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} (γ : ℝ → X) (e : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  S.tidalA γ e t i j = S.gA γ (e i) (S.riemA γ (e j) (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelike_matrix_data_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {t₀ : ℝ},
          t₀ ∈ I →
            (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                (∀ t ∈ I, SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
                  (∀ t ∈ I,
                      SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
                        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
                    ∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.orthonormal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → ∀ t ∈ I, ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.geod`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → S.IsSpacetimeGeodesic γ I
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_timelikeFrameAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    Module.finrank ℝ E = d + 1 →
      ∀ {t₀ : ℝ},
        t₀ ∈ I →
          S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = -1 →
            ∃ e, S.IsTimelikeFrameAlong γ e I
```

#### `SingularityLab.Geometry.LorentzSpacetime.point_source_matricesA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {a : ℝ},
  (∀ (i j : Fin d), S.gA γ (e i) (e j) a = if i = j then 1 else 0) →
    (∀ (j : Fin d), J j a = 0) →
      (∀ (j : Fin d), S.covDA γ (J j) a = e j a) → S.jacobiMatA γ e J a = 0 ∧ S.jacobiMatA' γ e J a = 1
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  S.jacobiMatA' γ e J t i j = S.gA γ (e i) (S.covDA γ (J j)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.gA_vel_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {s t : ℝ},
      s ∈ I →
        t ∈ I →
          S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) s =
            S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ},
  IsOpen L →
    IsPreconnected L →
      L.Nonempty → L ⊆ I → (∀ s ∈ L, γ s ∈ e.source) → SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L
```

#### `SingularityLab.Geometry.LorentzSpacetime.focusing_timelike_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ t₁ κ : ℝ} {a : ℝ → ℝ},
            Set.Icc t₀ t₁ ⊆ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  (S.jacobiMatA γ e J t₀).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                      SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(↑d * κ) →
                        ContinuousOn a (Set.Icc t₀ t₁) →
                          (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
                            (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ S.ricA γ t) →
                              ∫ (t : ℝ) in t₀..t₁, a t < κ →
                                1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) →
                                  ∃ t ∈ Set.Ioc t₀ t₁, (S.jacobiMatA γ e J t).det = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.parallel_l`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → S.IsParallelAlong γ l I
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {γ : ℝ → X} →
          {I : Set ℝ} →
            {e : OpenPartialHomeomorph X E} →
              {L : Set ℝ} →
                {motive : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → Sort u} →
                  (t : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L) →
                    ((isOpen : IsOpen L) →
                        (isPreconnected : IsPreconnected L) →
                          (nonempty : L.Nonempty) → (sub : L ⊆ I) → (mem : ∀ s ∈ L, γ s ∈ e.source) → motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.isOpen`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ}, SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → IsOpen L
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsConjugateAlong`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → Set ℝ → ℝ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'`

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
                        {d : ℕ} → (ℝ → X) → (Fin d → ℝ → E) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_indexA_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {a b : ℝ},
          a ≤ b →
            Set.Icc a b ⊆ I →
              (∀ (j : Fin d), J j a = 0) →
                (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                  ∀ {V : ℝ → E},
                    (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) V t = 0) →
                      (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ V) t = 0) →
                        (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t) →
                          (∀ t ∈ Set.Icc a b,
                              ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (S.covDA γ V)) t) →
                            V a = 0 → V b = 0 → S.indexA γ V a b < 0 → ∃ t ∈ Set.Ioc a b, S.IsConjugateAlong γ I a t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.chartFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I L : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    ∀ {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X),
      SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
        (S.metric c hc).IsNullFrame (fun s => ↑c (γ s)) (SingularityLab.Geometry.rep c γ l)
          (fun i => SingularityLab.Geometry.rep c γ (e i)) L
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_nullFrameAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    Module.finrank ℝ E = d + 1 + 1 →
      ∀ {t₀ : ℝ},
        t₀ ∈ I →
          S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0 →
            SingularityLab.Geometry.vel γ t₀ ≠ 0 → ∃ l e, S.IsNullFrameAlong γ l e I
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I L : Set ℝ} {c : OpenPartialHomeomorph X E}
  (hc : c ∈ atlas E X),
  S.IsSpacetimeGeodesic γ I →
    SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
      ∀ {V : ℝ → E} {s : ℝ},
        s ∈ L →
          DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ s)) γ V) s →
            S.indexIntegrandA γ V s =
              (S.metric c hc).indexIntegrandGeom (fun r => ↑c (γ r)) (SingularityLab.Geometry.rep c γ V) s
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    S.IsParallelAlong γ l I →
      (∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
        (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
          (∀ t ∈ I, S.gA γ l l t = 0) →
            (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) l t = -1) →
              (∀ t ∈ I, ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                (∀ t ∈ I, ∀ (i : Fin d), S.gA γ l (e i) t = 0) →
                  (∀ t ∈ I, ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0) → S.IsNullFrameAlong γ l e I
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.met_mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X), ↑(chartAt E x) x ∈ (S.met x).U
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.rec`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {e : Fin d → ℝ → E} →
                              {I : Set ℝ} →
                                {motive : S.IsTimelikeFrameAlong γ e I → Sort u} →
                                  ((geod : S.IsSpacetimeGeodesic γ I) →
                                      (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                        (unit :
                                            ∀ t ∈ I,
                                              S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t =
                                                -1) →
                                          (perp :
                                              ∀ t ∈ I,
                                                ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                            (orthonormal :
                                                ∀ t ∈ I,
                                                  ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                              motive ⋯) →
                                    (t : S.IsTimelikeFrameAlong γ e I) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.cross`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) l t = -1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.recOn`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {e : Fin d → ℝ → E} →
                              {I : Set ℝ} →
                                {motive : S.IsTimelikeFrameAlong γ e I → Sort u} →
                                  (t : S.IsTimelikeFrameAlong γ e I) →
                                    ((geod : S.IsSpacetimeGeodesic γ I) →
                                        (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                          (unit :
                                              ∀ t ∈ I,
                                                S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)
                                                    t =
                                                  -1) →
                                            (perp :
                                                ∀ t ∈ I,
                                                  ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                              (orthonormal :
                                                  ∀ t ∈ I,
                                                    ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                                motive ⋯) →
                                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.isPreconnected`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ},
  SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → IsPreconnected L
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
            a ∈ I →
              a < t₁ →
                Set.Icc t₁ t₂ ⊆ I →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J t₁).det ≠ 0 →
                        SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                          ContinuousOn α (Set.Icc t₁ t₂) →
                            (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                              (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                  1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                    ∃ b ∈ Set.Ioc t₁ t₂, S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.rec`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {l : ℝ → E} →
                              {e : Fin d → ℝ → E} →
                                {I : Set ℝ} →
                                  {motive : S.IsNullFrameAlong γ l e I → Sort u} →
                                    ((geod : S.IsSpacetimeGeodesic γ I) →
                                        (parallel_l : S.IsParallelAlong γ l I) →
                                          (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                            (null :
                                                ∀ t ∈ I,
                                                  S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)
                                                      t =
                                                    0) →
                                              (null_l : ∀ t ∈ I, S.gA γ l l t = 0) →
                                                (cross : ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) l t = -1) →
                                                  (perp_k :
                                                      ∀ t ∈ I,
                                                        ∀ (i : Fin d),
                                                          S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                                    (perp_l : ∀ t ∈ I, ∀ (i : Fin d), S.gA γ l (e i) t = 0) →
                                                      (orthonormal :
                                                          ∀ t ∈ I,
                                                            ∀ (i j : Fin d),
                                                              S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                                        motive ⋯) →
                                      (t : S.IsNullFrameAlong γ l e I) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong`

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
                        {d : ℕ} → (ℝ → X) → (ℝ → E) → (Fin d → ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_amplitude_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      d ≠ 0 →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ : ℝ},
            t₀ ∈ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  (S.jacobiMatA γ e J t₀).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                      ∀ {t : ℝ},
                        t ∈ I →
                          0 < SingularityLab.MatrixODE.detRatio (S.jacobiMatA γ e J) t₀ t →
                            HasDerivAt (SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀)
                                (SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ t *
                                    SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) /
                                  ↑d)
                                t ∧
                              HasDerivAt
                                (fun s =>
                                  SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ s *
                                      SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s) /
                                    ↑d)
                                (-(S.ricA γ t +
                                        SingularityLab.MatrixODE.frobSq
                                          (SingularityLab.MatrixODE.shear (S.jacobiMatA γ e J t)
                                            (S.jacobiMatA' γ e J t))) *
                                    SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ t /
                                  ↑d)
                                t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.perp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∀ {t₀ : ℝ},
          t₀ ∈ I →
            S.gA γ (SingularityLab.Geometry.vel γ) J t₀ = 0 →
              S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t₀ = 0 →
                ∀ {t : ℝ},
                  t ∈ I →
                    S.gA γ (SingularityLab.Geometry.vel γ) J t = 0 ∧
                      S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_tidalA_trace`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {e : Fin d → ℝ → E},
      (∀ (i : Fin d), S.IsParallelAlong γ (e i) I) → ∀ {t : ℝ}, t ∈ I → ContinuousAt (fun s => (S.tidalA γ e s).trace) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.jacobi_tangent`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ (a : ℝ),
      S.IsJacobiAlong γ (fun t => (t - a) • SingularityLab.Geometry.vel γ t) I ∧
        ∀ t ∈ I, S.covDA γ (fun t => (t - a) • SingularityLab.Geometry.vel γ t) t = SingularityLab.Geometry.vel γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → ∀ (i : Fin d), S.IsParallelAlong γ (e i) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.null_l`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, S.gA γ l l t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA_trace_timelike`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → Module.finrank ℝ E = d + 1 → ∀ {t : ℝ}, t ∈ I → (S.tidalA γ e t).trace = S.ricA γ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I L : Set ℝ}
  {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X),
  S.IsSpacetimeGeodesic γ I →
    SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
      ∀ {s : ℝ},
        s ∈ L →
          S.tidalA γ e s = (S.metric c hc).tidal (fun r => ↑c (γ r)) (fun i => SingularityLab.Geometry.rep c γ (e i)) s
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {γ : ℝ → X} →
          {I : Set ℝ} →
            {e : OpenPartialHomeomorph X E} →
              {L : Set ℝ} →
                {motive : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → Sort u} →
                  (t : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L) →
                    ((isOpen : IsOpen L) →
                        (isPreconnected : IsPreconnected L) →
                          (nonempty : L.Nonempty) → (sub : L ⊆ I) → (mem : ∀ s ∈ L, γ s ∈ e.source) → motive ⋯) →
                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.perp_k`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.null_matrix_data_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {t₀ : ℝ},
          t₀ ∈ I →
            (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                (∀ t ∈ I, SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA γ e J) (S.jacobiMatA' γ e J t) t) ∧
                  (∀ t ∈ I,
                      SingularityLab.MatrixODE.HasMDerivAt (S.jacobiMatA' γ e J)
                        (-(S.tidalA γ e t * S.jacobiMatA γ e J t)) t) ∧
                    ∀ t ∈ I, (S.tidalA γ e t).transpose = S.tidalA γ e t
```

#### `SingularityLab.Geometry.LorentzSpacetime.raychaudhuri_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      d ≠ 0 →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ : ℝ},
            t₀ ∈ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                    ∀ {t : ℝ},
                      t ∈ I →
                        (S.jacobiMatA γ e J t).det ≠ 0 →
                          HasDerivAt
                            (fun s => SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
                            (-(SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / ↑d) -
                                SingularityLab.MatrixODE.frobSq
                                  (SingularityLab.MatrixODE.shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) -
                              S.ricA γ t)
                            t
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} (γ : ℝ → X) (e J : Fin d → ℝ → E) (t : ℝ) (i j : Fin d),
  S.jacobiMatA γ e J t i j = S.gA γ (e i) (J j) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.compsA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} (γ : ℝ → X) (e : Fin d → ℝ → E) (V : ℝ → E) (t : ℝ)
  (i : Fin d), S.compsA γ e V t i = S.gA γ (e i) V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} →
      [inst_1 : TopologicalSpace X] →
        {γ : ℝ → X} →
          {I : Set ℝ} →
            {e : OpenPartialHomeomorph X E} →
              {L : Set ℝ} →
                {motive : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → Sort u} →
                  ((isOpen : IsOpen L) →
                      (isPreconnected : IsPreconnected L) →
                        (nonempty : L.Nonempty) → (sub : L ⊆ I) → (mem : ∀ s ∈ L, γ s ∈ e.source) → motive ⋯) →
                    (t : SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ (i : Fin d), S.IsParallelAlong γ (e i) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.tidalA`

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
                        {d : ℕ} → (ℝ → X) → (Fin d → ℝ → E) → ℝ → Matrix (Fin d) (Fin d) ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.perp_l`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, ∀ (i : Fin d), S.gA γ l (e i) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → {d : ℕ} → (ℝ → X) → (Fin d → ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_budget_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {a t₁ t₂ κ : ℝ} {α : ℝ → ℝ},
            a ∈ I →
              a < t₁ →
                Set.Icc t₁ t₂ ⊆ I →
                  (∀ (j : Fin d), J j a = 0) →
                    (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                      (S.jacobiMatA γ e J t₁).det ≠ 0 →
                        SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₁) (S.jacobiMatA' γ e J t₁) = -(↑d * κ) →
                          ContinuousOn α (Set.Icc t₁ t₂) →
                            (∀ t ∈ Set.Icc t₁ t₂, 0 ≤ α t) →
                              (∀ t ∈ Set.Icc t₁ t₂, -(↑d * α t) ≤ S.ricA γ t) →
                                ∫ (t : ℝ) in t₁..t₂, α t < κ →
                                  1 ≤ (κ - ∫ (t : ℝ) in t₁..t₂, α t) * (t₂ - t₁) →
                                    ∃ b ∈ Set.Ioc t₁ t₂, S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.parallel_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → S.IsParallelAlong γ (SingularityLab.Geometry.vel γ) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA'_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I L : Set ℝ}
  {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X),
  S.IsSpacetimeGeodesic γ I →
    (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
      SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
        ∀ {s : ℝ},
          s ∈ L →
            S.jacobiMatA' γ e J s =
              (S.metric c hc).jacobiMat' (fun r => ↑c (γ r)) (fun i => SingularityLab.Geometry.rep c γ (e i))
                (fun j => SingularityLab.Geometry.rep c γ (J j)) s
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_det_zero_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
        ∀ {a b : ℝ},
          a ∈ I →
            b ∈ I →
              a < b →
                (∀ (j : Fin d), J j a = 0) →
                  (∀ (j : Fin d), S.covDA γ (J j) a = e j a) →
                    (S.jacobiMatA γ e J b).det = 0 → S.IsConjugateAlong γ I a b
```

#### `SingularityLab.Geometry.LorentzSpacetime.focusing_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      0 < d →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ t₁ κ : ℝ} {a : ℝ → ℝ},
            Set.Icc t₀ t₁ ⊆ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  (S.jacobiMatA γ e J t₀).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                      SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = -(↑d * κ) →
                        ContinuousOn a (Set.Icc t₀ t₁) →
                          (∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a t) →
                            (∀ t ∈ Set.Icc t₀ t₁, -(↑d * a t) ≤ S.ricA γ t) →
                              ∫ (t : ℝ) in t₀..t₁, a t < κ →
                                1 ≤ (κ - ∫ (t : ℝ) in t₀..t₁, a t) * (t₁ - t₀) →
                                  ∃ t ∈ Set.Ioc t₀ t₁, (S.jacobiMatA γ e J t).det = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.recOn`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {l : ℝ → E} →
                              {e : Fin d → ℝ → E} →
                                {I : Set ℝ} →
                                  {motive : S.IsNullFrameAlong γ l e I → Sort u} →
                                    (t : S.IsNullFrameAlong γ l e I) →
                                      ((geod : S.IsSpacetimeGeodesic γ I) →
                                          (parallel_l : S.IsParallelAlong γ l I) →
                                            (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                              (null :
                                                  ∀ t ∈ I,
                                                    S.gA γ (SingularityLab.Geometry.vel γ)
                                                        (SingularityLab.Geometry.vel γ) t =
                                                      0) →
                                                (null_l : ∀ t ∈ I, S.gA γ l l t = 0) →
                                                  (cross : ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) l t = -1) →
                                                    (perp_k :
                                                        ∀ t ∈ I,
                                                          ∀ (i : Fin d),
                                                            S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                                      (perp_l : ∀ t ∈ I, ∀ (i : Fin d), S.gA γ l (e i) t = 0) →
                                                        (orthonormal :
                                                            ∀ t ∈ I,
                                                              ∀ (i j : Fin d),
                                                                S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                                          motive ⋯) →
                                        motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ},
  SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → ∀ s ∈ L, γ s ∈ e.source
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.casesOn`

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
                        {d : ℕ} →
                          {γ : ℝ → X} →
                            {e : Fin d → ℝ → E} →
                              {I : Set ℝ} →
                                {motive : S.IsTimelikeFrameAlong γ e I → Sort u} →
                                  (t : S.IsTimelikeFrameAlong γ e I) →
                                    ((geod : S.IsSpacetimeGeodesic γ I) →
                                        (parallel : ∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
                                          (unit :
                                              ∀ t ∈ I,
                                                S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)
                                                    t =
                                                  -1) →
                                            (perp :
                                                ∀ t ∈ I,
                                                  ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
                                              (orthonormal :
                                                  ∀ t ∈ I,
                                                    ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0) →
                                                motive ⋯) →
                                      motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong.orthonormal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I → ∀ t ∈ I, ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.raychaudhuri_timelike_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      d ≠ 0 →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ : ℝ},
            t₀ ∈ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                    ∀ {t : ℝ},
                      t ∈ I →
                        (S.jacobiMatA γ e J t).det ≠ 0 →
                          HasDerivAt
                            (fun s => SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s))
                            (-(SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) ^ 2 / ↑d) -
                                SingularityLab.MatrixODE.frobSq
                                  (SingularityLab.MatrixODE.shear (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t)) -
                              S.ricA γ t)
                            t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.unit`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsTimelikeFrameAlong γ e I → ∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  {S : SingularityLab.Geometry.LorentzSpacetime E X} {d : ℕ} {γ : ℝ → X} {e : Fin d → ℝ → E} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    (∀ (i : Fin d), S.IsParallelAlong γ (e i) I) →
      (∀ t ∈ I, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
        (∀ t ∈ I, ∀ (i : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (e i) t = 0) →
          (∀ t ∈ I, ∀ (i j : Fin d), S.gA γ (e i) (e j) t = if i = j then 1 else 0) → S.IsTimelikeFrameAlong γ e I
```

#### `SingularityLab.Geometry.LorentzSpacetime.ChartPiece.nonempty`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X] {γ : ℝ → X} {I : Set ℝ}
  {e : OpenPartialHomeomorph X E} {L : Set ℝ}, SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I e L → L.Nonempty
```

#### `SingularityLab.Geometry.LorentzSpacetime.jacobiMatA_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {e J : Fin d → ℝ → E} {I L : Set ℝ}
  {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X),
  SingularityLab.Geometry.LorentzSpacetime.ChartPiece γ I c L →
    ∀ {s : ℝ},
      s ∈ L →
        S.jacobiMatA γ e J s =
          (S.metric c hc).jacobiMat (fun r => ↑c (γ r)) (fun i => SingularityLab.Geometry.rep c γ (e i))
            (fun j => SingularityLab.Geometry.rep c γ (J j)) s
```

## 模块 `SingularityLab.Geometry.GeodesicFlow`（19 项）

#### `SingularityLab.Geometry.LorentzMetric.IsGeodesic.contDiffOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ}, M.IsGeodesic γ I → ContDiffOn ℝ (↑⊤) γ I
```

#### `SingularityLab.Geometry.LorentzMetric.flowDom`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → Set (ℝ × E × E)
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → ℝ × E × E → E × E
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffOn_geodesicField`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E), ContDiffOn ℝ (↑⊤) M.geodesicField (M.U ×ˢ Set.univ)
```

#### `SingularityLab.Geometry.LorentzMetric.geodesicField.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (q : E × E), M.geodesicField q = (q.2, -((M.Γ q.1) q.2) q.2)
```

#### `SingularityLab.Geometry.LorentzMetric.maxG_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) {z : E × E},
  z.1 ∈ M.U →
    0 ∈ (M.maxG z).2 ∧
      (M.maxG z).1 0 = z.1 ∧
        deriv (M.maxG z).1 0 = z.2 ∧
          M.IsMaximalGeodesic (M.maxG z).1 (M.maxG z).2 ∧
            ∀ (γ' : ℝ → E) (J : Set ℝ),
              M.IsGeodesic γ' J → 0 ∈ J → γ' 0 = z.1 → deriv γ' 0 = z.2 → J ⊆ (M.maxG z).2 ∧ Set.EqOn γ' (M.maxG z).1 J
```

#### `SingularityLab.Geometry.LorentzMetric.maxG.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E), M = M_1 → ∀ (z z_1 : E × E), z = z_1 → M.maxG z = M_1.maxG z_1
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod_contDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {q₀ : ℝ × E × E},
  q₀ ∈ M.flowDom → M.flowDom ∈ nhds q₀ ∧ ContDiffAt ℝ (↑⊤) M.flowGeod q₀
```

#### `SingularityLab.Geometry.LorentzMetric.geodesic_of_rescaled`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {T : ℝ} {β : ℝ → E × E} {J : Set ℝ},
  IsOpen J →
    IsPreconnected J →
      J.Nonempty →
        (∀ τ ∈ J, (β τ).1 ∈ M.U) →
          (∀ τ ∈ J, HasDerivAt β (T • M.geodesicField (β τ)) τ) →
            M.IsGeodesic (fun τ => (β τ).1) J ∧ ∀ τ ∈ J, deriv (fun τ => (β τ).1) τ = T • (β τ).2
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod_eq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {σ : ℝ → E} {J : Set ℝ},
  M.IsGeodesic σ J →
    0 ∈ J → ∀ {T : ℝ}, T ∈ J → (T, σ 0, deriv σ 0) ∈ M.flowDom ∧ M.flowGeod (T, σ 0, deriv σ 0) = (σ T, deriv σ T)
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (q : ℝ × E × E),
  M.flowGeod q = ((M.maxG q.2).1 q.1, deriv (M.maxG q.2).1 q.1)
```

#### `SingularityLab.Geometry.LorentzMetric.isOpen_flowDom`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E}, IsOpen M.flowDom
```

#### `SingularityLab.Geometry.LorentzMetric.maxG.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (z : E × E),
  M.maxG z = if h : z.1 ∈ M.U then (Classical.choose ⋯, Classical.choose ⋯) else (fun x => z.1, ∅)
```

#### `SingularityLab.Geometry.contDiffOn_linear`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_2} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {I : Set ℝ},
  IsOpen I →
    ∀ {A : ℝ → F →L[ℝ] F},
      ContDiffOn ℝ (↑⊤) A I → ∀ {x : ℝ → F}, (∀ t ∈ I, HasDerivAt x ((A t) (x t)) t) → ContDiffOn ℝ (↑⊤) x I
```

#### `SingularityLab.Geometry.LorentzMetric.isOpen_U_prod`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E), IsOpen (M.U ×ˢ Set.univ)
```

#### `SingularityLab.Geometry.LorentzMetric.maxG_geodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {z : E × E}, z.1 ∈ M.U → M.IsGeodesic (M.maxG z).1 (M.maxG z).2
```

#### `SingularityLab.Geometry.LorentzMetric.maxG`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E × E → (ℝ → E) × Set ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffOn_flowGeod`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E}, ContDiffOn ℝ (↑⊤) M.flowGeod M.flowDom
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {z : E × E}, z.1 ∈ M.U → (0, z) ∈ M.flowDom ∧ M.flowGeod (0, z) = z
```

## 模块 `SingularityLab.Geometry.SecondVariation`（22 项）

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsVariation F O → Sort u} →
              (t : M.IsVariation F O) →
                ((isOpen : IsOpen O) →
                    (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) → (mem_U : ∀ q ∈ O, F q ∈ M.U) → motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.deriv_fst`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → deriv (fun σ => F (σ, t)) s = (fderiv ℝ F (s, t)) (1, 0)
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.covDs_N`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O →
    ∀ {s t : ℝ},
      (s, t) ∈ O →
        M.covD (fun σ => F (σ, t)) (fun σ => (fderiv ℝ F (σ, t)) (0, 1)) s =
          ((fderiv ℝ (fderiv ℝ F) (s, t)) (1, 0)) (0, 1) +
            ((M.Γ (F (s, t))) ((fderiv ℝ F (s, t)) (1, 0))) ((fderiv ℝ F (s, t)) (0, 1))
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.differentiableAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ F q
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.hasDerivAt_energy`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O →
    ∀ {s t : ℝ},
      (s, t) ∈ O →
        HasDerivAt (fun σ => ((M.g (F (σ, t))) ((fderiv ℝ F (σ, t)) (0, 1))) ((fderiv ℝ F (σ, t)) (0, 1)))
          (2 *
            ((M.g (F (s, t)))
                (((fderiv ℝ (fderiv ℝ F) (s, t)) (1, 0)) (0, 1) +
                  ((M.Γ (F (s, t))) ((fderiv ℝ F (s, t)) (1, 0))) ((fderiv ℝ F (s, t)) (0, 1))))
              ((fderiv ℝ F (s, t)) (0, 1)))
          s
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.deriv_snd`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → deriv (fun τ => F (s, τ)) t = (fderiv ℝ F (s, t)) (0, 1)
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.acc.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (F : ℝ × ℝ → E)
  (M : SingularityLab.Geometry.LorentzMetric E) (τ : ℝ),
  SingularityLab.Geometry.LorentzMetric.IsVariation.acc F M τ =
    ((fderiv ℝ (fderiv ℝ F) (0, τ)) (1, 0)) (1, 0) +
      ((M.Γ (F (0, τ))) ((fderiv ℝ F (0, τ)) (1, 0))) ((fderiv ℝ F (0, τ)) (1, 0))
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.acc`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (ℝ × ℝ → E) → SingularityLab.Geometry.LorentzMetric E → ℝ → E
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsVariation F O → Sort u} →
              ((isOpen : IsOpen O) →
                  (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) → (mem_U : ∀ q ∈ O, F q ∈ M.U) → motive ⋯) →
                (t : M.IsVariation F O) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.eventually_mem_fst`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → ∀ᶠ (σ : ℝ) in nhds s, (σ, t) ∈ O
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  IsOpen O → (∀ q ∈ O, ContDiffAt ℝ 3 F q) → (∀ q ∈ O, F q ∈ M.U) → M.IsVariation F O
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F : ℝ × ℝ → E} →
          {O : Set (ℝ × ℝ)} →
            {motive : M.IsVariation F O → Sort u} →
              (t : M.IsVariation F O) →
                ((isOpen : IsOpen O) →
                    (contDiffAt : ∀ q ∈ O, ContDiffAt ℝ 3 F q) → (mem_U : ∀ q ∈ O, F q ∈ M.U) → motive ⋯) →
                  motive t
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.isOpen`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)}, M.IsVariation F O → IsOpen O
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.contDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ q ∈ O, ContDiffAt ℝ 3 F q
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.covDs_eq_covDt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O →
    ∀ {s t : ℝ},
      (s, t) ∈ O →
        M.covD (fun σ => F (σ, t)) (fun σ => (fderiv ℝ F (σ, t)) (0, 1)) s =
          M.covD (fun τ => F (s, τ)) (fun τ => (fderiv ℝ F (s, τ)) (1, 0)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.differentiableAt_fderiv2`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) q
```

#### `SingularityLab.Geometry.LorentzMetric.hasDerivAt_g_acc`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ A : ℝ → E} {t : ℝ},
  γ t ∈ M.U →
    HasDerivAt γ (deriv γ t) t →
      HasDerivAt (deriv γ) (-((M.Γ (γ t)) (deriv γ t)) (deriv γ t)) t →
        DifferentiableAt ℝ A t →
          HasDerivAt (fun τ => ((M.g (γ τ)) (A τ)) (deriv γ τ)) (((M.g (γ t)) (M.covD γ A t)) (deriv γ t)) t
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ × ℝ → E) → Set (ℝ × ℝ) → Prop
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.differentiableAt_fderiv`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {q : ℝ × ℝ}, q ∈ O → DifferentiableAt ℝ (fderiv ℝ F) q
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.hasDerivAt_energy_deriv`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O →
    ∀ {t : ℝ},
      (0, t) ∈ O →
        HasDerivAt
          (fun σ =>
            2 *
              ((M.g (F (σ, t)))
                  (((fderiv ℝ (fderiv ℝ F) (σ, t)) (1, 0)) (0, 1) +
                    ((M.Γ (F (σ, t))) ((fderiv ℝ F (σ, t)) (1, 0))) ((fderiv ℝ F (σ, t)) (0, 1))))
                ((fderiv ℝ F (σ, t)) (0, 1)))
          (2 *
            (M.indexIntegrandGeom (fun τ => F (0, τ)) (fun τ => (fderiv ℝ F (0, τ)) (1, 0)) t +
              ((M.g (F (0, t)))
                  (M.covD (fun τ => F (0, τ)) (SingularityLab.Geometry.LorentzMetric.IsVariation.acc F M) t))
                ((fderiv ℝ F (0, t)) (0, 1))))
          0
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.eventually_mem_snd`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ {s t : ℝ}, (s, t) ∈ O → ∀ᶠ (τ : ℝ) in nhds t, (s, τ) ∈ O
```

#### `SingularityLab.Geometry.LorentzMetric.IsVariation.mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F : ℝ × ℝ → E} {O : Set (ℝ × ℝ)},
  M.IsVariation F O → ∀ q ∈ O, F q ∈ M.U
```

## 模块 `SingularityLab.Geometry.ExpMap`（30 项）

#### `SingularityLab.Geometry.LorentzMetric.expC_nhds`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x₀ : E}, x₀ ∈ M.U → ∀ᶠ (q : E × E) in nhds (x₀, 0), (1, q) ∈ M.flowDom
```

#### `SingularityLab.Geometry.LorentzSpacetime.energyV`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ × ℝ → X) → ℝ × ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.expVar_local`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V Z : ℝ → E} {t₁ : ℝ},
      t₁ ∈ I →
        ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V) t₁ →
          ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z) t₁ →
            ∃ O,
              IsOpen O ∧
                (0, t₁) ∈ O ∧
                  (∀ q ∈ O,
                      q.2 ∈ I ∧
                        γ q.2 ∈ (chartAt E (γ t₁)).source ∧
                          S.expVar γ V Z q ∈ (chartAt E (γ t₁)).source ∧
                            ↑(chartAt E (γ t₁)) (S.expVar γ V Z q) =
                              (S.metric (chartAt E (γ t₁)) ⋯).expVarC (fun t => ↑(chartAt E (γ t₁)) (γ t))
                                (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V)
                                (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z) q) ∧
                    (S.metric (chartAt E (γ t₁)) ⋯).IsVariation
                        ((S.metric (chartAt E (γ t₁)) ⋯).expVarC (fun t => ↑(chartAt E (γ t₁)) (γ t))
                          (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V)
                          (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z))
                        O ∧
                      ∀ (t : ℝ),
                        (0, t) ∈ O →
                          (S.metric (chartAt E (γ t₁)) ⋯).expVarC (fun t => ↑(chartAt E (γ t₁)) (γ t))
                                (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V)
                                (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z) (0, t) =
                              ↑(chartAt E (γ t₁)) (γ t) ∧
                            (fderiv ℝ
                                    ((S.metric (chartAt E (γ t₁)) ⋯).expVarC (fun t => ↑(chartAt E (γ t₁)) (γ t))
                                      (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V)
                                      (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z))
                                    (0, t))
                                  (1, 0) =
                                SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V t ∧
                              SingularityLab.Geometry.LorentzMetric.IsVariation.acc
                                  ((S.metric (chartAt E (γ t₁)) ⋯).expVarC (fun t => ↑(chartAt E (γ t₁)) (γ t))
                                    (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V)
                                    (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z))
                                  (S.metric (chartAt E (γ t₁)) ⋯) t =
                                SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z t
```

#### `SingularityLab.Geometry.LorentzSpacetime.expVar`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ × ℝ → X
```

#### `SingularityLab.Geometry.LorentzMetric.isGeodesic_const`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E}, x ∈ M.U → M.IsGeodesic (fun x_1 => x) Set.univ
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv_expC_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E}, x ∈ M.U → ∀ (w : E), (fderiv ℝ (M.expC x) 0) w = w
```

#### `SingularityLab.Geometry.LorentzMetric.expVarC.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (γ V Z : ℝ → E) (q : ℝ × ℝ),
  M.expVarC γ V Z q = M.expC (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)
```

#### `SingularityLab.Geometry.LorentzSpacetime.expS`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → X → E → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.expS_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {p : X},
  p ∈ e.source →
    ∀ {w : E},
      (1, ↑e p, (SingularityLab.Geometry.trD (chartAt E p) e p) w) ∈ (S.metric e he).flowDom →
        1 ∈ S.geodDom p w ∧
          S.expS p w ∈ e.source ∧
            ↑e (S.expS p w) = (S.metric e he).expC (↑e p) ((SingularityLab.Geometry.trD (chartAt E p) e p) w)
```

#### `SingularityLab.Geometry.LorentzMetric.scurve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E},
  x ∈ M.U →
    ∀ (v z : E),
      HasDerivAt (fun s => M.expC x (s • v + (s ^ 2 / 2) • z)) v 0 ∧
        (∀ᶠ (s : ℝ) in nhds 0,
            HasDerivAt (fun s => M.expC x (s • v + (s ^ 2 / 2) • z))
              ((fderiv ℝ (M.expC x) (s • v + (s ^ 2 / 2) • z)) (v + s • z)) s) ∧
          HasDerivAt (fun s => (fderiv ℝ (M.expC x) (s • v + (s ^ 2 / 2) • z)) (v + s • z)) (-((M.Γ x) v) v + z) 0
```

#### `SingularityLab.Geometry.LorentzMetric.expVarC.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 →
    ∀ (γ γ_1 : ℝ → E),
      γ = γ_1 →
        ∀ (V V_1 : ℝ → E),
          V = V_1 →
            ∀ (Z Z_1 : ℝ → E), Z = Z_1 → ∀ (q q_1 : ℝ × ℝ), q = q_1 → M.expVarC γ V Z q = M_1.expVarC γ_1 V_1 Z_1 q_1
```

#### `SingularityLab.Geometry.LorentzMetric.expC_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E},
  x ∈ M.U → (fun r => M.expC x (r • w)) =ᶠ[nhds 0] (M.maxG (x, w)).1
```

#### `SingularityLab.Geometry.LorentzMetric.expC.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (x x_1 : E), x = x_1 → ∀ (w w_1 : E), w = w_1 → M.expC x w = M_1.expC x_1 w_1
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → ℝ → X
```

#### `SingularityLab.Geometry.LorentzMetric.expC.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x w : E), M.expC x w = (M.flowGeod (1, x, w)).1
```

#### `SingularityLab.Geometry.LorentzMetric.flowGeod.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (q q_1 : ℝ × E × E), q = q_1 → M.flowGeod q = M_1.flowGeod q_1
```

#### `SingularityLab.Geometry.LorentzMetric.flowDom.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  (M M_1 : SingularityLab.Geometry.LorentzMetric E),
  M = M_1 → ∀ (a a_1 : ℝ × E × E), a = a_1 → M.flowDom a = M_1.flowDom a_1
```

#### `SingularityLab.Geometry.LorentzMetric.differentiableAt_expC_right`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E}, (1, x, w) ∈ M.flowDom → DifferentiableAt ℝ (M.expC x) w
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffAt_expC`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {q : E × E},
  (1, q) ∈ M.flowDom → ContDiffAt ℝ (↑⊤) (fun q => M.expC q.1 q.2) q
```

#### `SingularityLab.Geometry.LorentzMetric.expVarC`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → (ℝ → E) → (ℝ → E) → (ℝ → E) → ℝ × ℝ → E
```

#### `SingularityLab.Geometry.LorentzMetric.expC_mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x w : E}, (1, x, w) ∈ M.flowDom → M.expC x w ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.expVarC_local`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ V Z : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I →
    ∀ {t₁ : ℝ},
      t₁ ∈ I →
        ContDiffAt ℝ 3 V t₁ →
          ContDiffAt ℝ 3 Z t₁ →
            ∃ O,
              IsOpen O ∧
                (0, t₁) ∈ O ∧
                  (∀ q ∈ O, q.2 ∈ I ∧ (1, γ q.2, q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2) ∈ M.flowDom) ∧
                    M.IsVariation (M.expVarC γ V Z) O ∧
                      ∀ (t : ℝ),
                        (0, t) ∈ O →
                          M.expVarC γ V Z (0, t) = γ t ∧
                            (fderiv ℝ (M.expVarC γ V Z) (0, t)) (1, 0) = V t ∧
                              SingularityLab.Geometry.LorentzMetric.IsVariation.acc (M.expVarC γ V Z) M t = Z t
```

#### `SingularityLab.Geometry.LorentzMetric.flowDom_one_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E}, x ∈ M.U → (1, x, 0) ∈ M.flowDom ∧ M.flowGeod (1, x, 0) = (x, 0)
```

#### `SingularityLab.Geometry.LorentzMetric.expC_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E}, x ∈ M.U → M.expC x 0 = x
```

#### `SingularityLab.Geometry.LorentzSpacetime.expS.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (w : E), S.expS p w = S.geodAt p w 1
```

#### `SingularityLab.Geometry.LorentzMetric.fderiv2_expC_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {x : E},
  x ∈ M.U → ∀ (w : E), ((fderiv ℝ (fderiv ℝ (M.expC x)) 0) w) w = -((M.Γ x) w) w
```

#### `SingularityLab.Geometry.LorentzSpacetime.expVar.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V Z : ℝ → E) (q : ℝ × ℝ),
  S.expVar γ V Z q = S.expS (γ q.2) (q.1 • V q.2 + (q.1 ^ 2 / 2) • Z q.2)
```

#### `SingularityLab.Geometry.LorentzMetric.expC`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → [FiniteDimensional ℝ E] → SingularityLab.Geometry.LorentzMetric E → E → E → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodDom`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → X → E → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E),
  0 ∈ S.geodDom p v ∧
    S.geodAt p v 0 = p ∧
      SingularityLab.Geometry.vel (S.geodAt p v) 0 = v ∧
        S.IsMaximalSpacetimeGeodesic (S.geodAt p v) (S.geodDom p v) ∧
          ∀ (γ' : ℝ → X) (J : Set ℝ),
            S.IsSpacetimeGeodesic γ' J →
              0 ∈ J → γ' 0 = p → SingularityLab.Geometry.vel γ' 0 = v → J ⊆ S.geodDom p v ∧ Set.EqOn γ' (S.geodAt p v) J
```

## 模块 `SingularityLab.Geometry.LengthVariation`（13 项）

#### `SingularityLab.Geometry.LorentzMetric.indexIntegrandGeom_congr`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ},
  γ₁ =ᶠ[nhds t] γ₂ → V₁ =ᶠ[nhds t] V₂ → M.indexIntegrandGeom γ₁ V₁ t = M.indexIntegrandGeom γ₂ V₂ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.energyV_derivs`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V Z : ℝ → E} {t₁ : ℝ},
      t₁ ∈ I →
        ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ V) t₁ →
          ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t₁)) γ Z) t₁ →
            ∃ O,
              IsOpen O ∧
                (0, t₁) ∈ O ∧
                  (∀ q ∈ O, q.2 ∈ I) ∧
                    (∀ q ∈ O, ContDiffAt ℝ 2 (S.energyV (S.expVar γ V Z)) q) ∧
                      (∀ q ∈ O, SingularityLab.Geometry.CurveDiffAt (fun t => S.expVar γ V Z (q.1, t)) q.2) ∧
                        ∀ (t : ℝ),
                          (0, t) ∈ O →
                            HasDerivAt (fun s => S.energyV (S.expVar γ V Z) (s, t))
                                (2 * S.gA γ (S.covDA γ V) (SingularityLab.Geometry.vel γ) t) 0 ∧
                              HasDerivAt (fun s => deriv (fun s' => S.energyV (S.expVar γ V Z) (s', t)) s)
                                (2 * (S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (SingularityLab.Geometry.vel γ) t))
                                0
```

#### `SingularityLab.Geometry.LorentzSpacetime.expS_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X), S.expS p 0 = p
```

#### `SingularityLab.Geometry.LorentzSpacetime.sqrt_neg_derivs`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E₀ E₀' : ℝ → ℝ} {e2 : ℝ},
  (∀ᶠ (s : ℝ) in nhds 0, HasDerivAt E₀ (E₀' s) s) →
    E₀ 0 = -1 →
      E₀' 0 = 0 →
        HasDerivAt E₀' e2 0 →
          HasDerivAt (fun s => √(-E₀ s)) 0 0 ∧ HasDerivAt (fun s => deriv (fun s' => √(-E₀ s')) s) (-e2 / 2) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.energyV_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ × ℝ → X} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X) {O : Set (ℝ × ℝ)} {Fe : ℝ × ℝ → E},
  (∀ q ∈ O, c q ∈ e.source ∧ ↑e (c q) = Fe q) →
    (S.metric e he).IsVariation Fe O →
      ∀ {q : ℝ × ℝ},
        q ∈ O → S.energyV c q = (((S.metric e he).g (Fe q)) ((fderiv ℝ Fe q) (0, 1))) ((fderiv ℝ Fe q) (0, 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.expVar_slice_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V Z : ℝ → E), (fun t => S.expVar γ V Z (0, t)) = γ
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiffAt_energyV`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ × ℝ → X} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X) {O : Set (ℝ × ℝ)} {Fe : ℝ × ℝ → E},
  (∀ q ∈ O, c q ∈ e.source ∧ ↑e (c q) = Fe q) →
    (S.metric e he).IsVariation Fe O → ∀ {q : ℝ × ℝ}, q ∈ O → ContDiffAt ℝ 2 (S.energyV c) q
```

#### `SingularityLab.Geometry.LorentzSpacetime.length_variation`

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
          (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
            ∀ {V Z : ℝ → E},
              (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t) →
                (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ Z) t) →
                  (∀ t ∈ Set.Icc a b, S.gA γ (S.covDA γ V) (SingularityLab.Geometry.vel γ) t = 0) →
                    ∃ δ > 0,
                      (∀ s ∈ Set.Icc (-δ) δ,
                          ∀ t ∈ Set.Icc a b,
                            S.energyV (S.expVar γ V Z) (s, t) < 0 ∧
                              SingularityLab.Geometry.CurveDiffAt (fun t => S.expVar γ V Z (s, t)) t) ∧
                        ∃ L₁,
                          (∀ s ∈ Set.Ioo (-δ) δ,
                              HasDerivAt (fun s => S.properTime (fun t => S.expVar γ V Z (s, t)) a b) (L₁ s) s) ∧
                            L₁ 0 = 0 ∧
                              HasDerivAt L₁
                                (-∫ (t : ℝ) in a..b,
                                    S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (SingularityLab.Geometry.vel γ) t)
                                0
```

#### `SingularityLab.Geometry.LorentzSpacetime.energyV.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (c : ℝ × ℝ → X) (q : ℝ × ℝ),
  S.energyV c q =
    S.gA (fun t => c (q.1, t)) (SingularityLab.Geometry.vel fun t => c (q.1, t))
      (SingularityLab.Geometry.vel fun t => c (q.1, t)) q.2
```

#### `SingularityLab.Geometry.LorentzSpacetime.length_variation_fixed`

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
          (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = -1) →
            ∀ {V : ℝ → E},
              (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 3 (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t) →
                (∀ t ∈ Set.Icc a b, S.gA γ (S.covDA γ V) (SingularityLab.Geometry.vel γ) t = 0) →
                  ∃ δ > 0,
                    (∀ s ∈ Set.Icc (-δ) δ,
                        ∀ t ∈ Set.Icc a b,
                          S.energyV (S.expVar γ V fun x => 0) (s, t) < 0 ∧
                            SingularityLab.Geometry.CurveDiffAt (fun t => S.expVar γ V (fun x => 0) (s, t)) t) ∧
                      ∃ L₁,
                        (∀ s ∈ Set.Ioo (-δ) δ,
                            HasDerivAt (fun s => S.properTime (fun t => S.expVar γ V (fun x => 0) (s, t)) a b) (L₁ s)
                              s) ∧
                          L₁ 0 = 0 ∧ HasDerivAt L₁ (-S.indexA γ V a b) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → ℝ → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.curve_of_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {c : ℝ × ℝ → X} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X) {O : Set (ℝ × ℝ)} {Fe : ℝ × ℝ → E},
  (∀ q ∈ O, c q ∈ e.source ∧ ↑e (c q) = Fe q) →
    (S.metric e he).IsVariation Fe O →
      ∀ {q : ℝ × ℝ},
        q ∈ O →
          SingularityLab.Geometry.CurveDiffAt (fun t => c (q.1, t)) q.2 ∧
            deriv (fun t => ↑e (c (q.1, t))) q.2 = (fderiv ℝ Fe q) (0, 1)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_delta_of_open`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {N : Set (ℝ × ℝ)},
  IsOpen N → ∀ {a b : ℝ}, (∀ t ∈ Set.Icc a b, (0, t) ∈ N) → ∃ δ > 0, ∀ s ∈ Set.Icc (-δ) δ, ∀ t ∈ Set.Icc a b, (s, t) ∈ N
```

## 模块 `SingularityLab.Geometry.Causal`（9 项）

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureVec_iff_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {x : X} {v : E},
  (((S.met x).g (↑(chartAt E x) x)) v) v ≤ 0 →
    v ≠ 0 →
      ∀ {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
        x ∈ e.source →
          (S.IsFutureVec x v ↔
            (((S.metric e he).g (↑e x)) (S.timeField e he (↑e x))) ((SingularityLab.Geometry.trD (chartAt E x) e x) v) <
              0)
```

#### `SingularityLab.Geometry.cone_same`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {u w v : E}, (b u) u < 0 → (b w) w < 0 → (b u) w < 0 → (b v) v ≤ 0 → v ≠ 0 → (b u) v < 0 → (b w) v < 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.isLorentzian_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {x : X},
  x ∈ e.source → SingularityLab.Geometry.IsLorentzian ((S.metric e he).g (↑e x))
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeAt.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X),
  S.timeAt x = S.timeField (chartAt E x) ⋯ (↑(chartAt E x) x)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureVec`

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureTimelikeOn`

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

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureVec.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (x : X) (v : E),
  S.IsFutureVec x v = ((((S.met x).g (↑(chartAt E x) x)) (S.timeAt x)) v < 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeAt`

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
                    [inst_8 : Fact (Module.finrank ℝ E = 4)] → SingularityLab.Geometry.LorentzSpacetime E X → X → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.timeField.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_3} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_4} [inst_3 : TopologicalSpace X] [inst_4 : T2Space X] [inst_5 : SecondCountableTopology X]
  [inst_6 : ChartedSpace E X] [inst_7 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))]
  [inst_8 : Fact (Module.finrank ℝ E = 4)] (self self_1 : SingularityLab.Geometry.LorentzSpacetime E X),
  self = self_1 →
    ∀ (e e_1 : OpenPartialHomeomorph X E) (e_e : e = e_1) (a : e ∈ atlas E X) (a_1 a_2 : E),
      a_1 = a_2 → self.timeField e a a_1 = self_1.timeField e_1 ⋯ a_2
```

## 模块 `SingularityLab.Geometry.NonMaximal`（4 项）

#### `SingularityLab.Geometry.LorentzSpacetime.expVar_future`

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
              (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t ≤ 0) →
                (∀ t ∈ Set.Icc a b, SingularityLab.Geometry.vel γ t ≠ 0) →
                  (∀ t ∈ Set.Icc a b, S.IsFutureVec (γ t) (SingularityLab.Geometry.vel γ t)) →
                    ∃ δ > 0,
                      ∀ s ∈ Set.Icc (-δ) δ,
                        ∀ t ∈ Set.Icc a b,
                          S.energyV (S.expVar γ V Z) (s, t) ≤ 0 →
                            SingularityLab.Geometry.vel (fun t => S.expVar γ V Z (s, t)) t ≠ 0 →
                              S.IsFutureVec (S.expVar γ V Z (s, t))
                                (SingularityLab.Geometry.vel (fun t => S.expVar γ V Z (s, t)) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_pos_le_all`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {n : ℕ} {f : ℕ → ℝ}, (∀ k < n, 0 < f k) → ∃ δ > 0, ∀ k < n, δ ≤ f k
```

#### `SingularityLab.Geometry.LorentzSpacetime.properTime.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (σ : ℝ → X) (a b : ℝ),
  S.properTime σ a b = ∫ (t : ℝ) in a..b, √(-S.gA σ (SingularityLab.Geometry.vel σ) (SingularityLab.Geometry.vel σ) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_longer_pw`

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

## 模块 `SingularityLab.Geometry.ConjugateNonMax`（30 项）

#### `SingularityLab.Geometry.LorentzSpacetime.indexA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V : ℝ → E) (a b : ℝ),
  S.indexA γ V a b = ∫ (t : ℝ) in a..b, S.indexIntegrandA γ V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothAlong_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ V I →
        ∀ {t : ℝ},
          t ∈ I →
            ∀ {e : OpenPartialHomeomorph X E},
              e ∈ atlas E X → γ t ∈ e.source → ContDiffAt ℝ 3 (SingularityLab.Geometry.rep e γ V) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {W : ℝ → E} {t : ℝ} (c : ℝ),
  DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t →
    S.indexIntegrandA γ (fun s => c • W s) t = c ^ 2 * S.indexIntegrandA γ W t
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_jacobi_pair`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J W : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∀ {t : ℝ},
          t ∈ I →
            DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t →
              HasDerivAt (S.gA γ (S.covDA γ J) W) (S.indexBilinA γ J W t) t
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffOn_jacobiSys`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → ContDiffOn ℝ (↑⊤) (M.jacobiSys γ) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.not_maximal_of_conjugate`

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
                            σ 0 (τ 0) = γ a ∧
                              σ 2 (τ 3) = γ b ∧
                                (∀ (k : ℕ), k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))) ∧
                                  S.properTime γ a b < ∑ k ∈ Finset.range 3, S.properTime (σ k) (τ k) (τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.contDiffOn`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ J : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → M.IsJacobiField γ J I → ContDiffOn ℝ (↑⊤) J I
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexBilinA`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → (ℝ → E) → ℝ → ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_add`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ},
  DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
    DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t →
      S.covDA γ (fun s => V s + W s) t = S.covDA γ V t + S.covDA γ W t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.affine`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {J : ℝ → E},
      S.IsJacobiAlong γ J I →
        ∀ {t₀ : ℝ},
          t₀ ∈ I →
            ∀ t ∈ I,
              S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t =
                  S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t₀ ∧
                S.gA γ (SingularityLab.Geometry.vel γ) J t =
                  S.gA γ (SingularityLab.Geometry.vel γ) J t₀ +
                    S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ J) t₀ * (t - t₀)
```

#### `SingularityLab.Geometry.LorentzMetric.IsJacobiField.hasDerivAt_sys`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ J : ℝ → E} {K : Set ℝ},
  M.IsJacobiField γ J K →
    ∀ {t : ℝ}, t ∈ K → HasDerivAt (fun s => (J s, M.covD γ J s)) ((M.jacobiSys γ t) (J t, M.covD γ J t)) t
```

#### `SingularityLab.Geometry.SmoothAlong`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ → X) → (ℝ → E) → Set ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong.smoothAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {V : ℝ → E}, S.IsParallelAlong γ V I → SingularityLab.Geometry.SmoothAlong γ V I
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexBilinA.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (V W : ℝ → E) (t : ℝ),
  S.indexBilinA γ V W t =
    S.gA γ (S.covDA γ V) (S.covDA γ W) t -
      S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) W t
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_indexIntegrandA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E}, SingularityLab.Geometry.SmoothAlong γ V I → ∀ {t : ℝ}, t ∈ I → ContinuousAt (S.indexIntegrandA γ V) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V : ℝ → E} {φ : ℝ → ℝ} {t : ℝ},
  DifferentiableAt ℝ φ t →
    DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
      S.covDA γ (fun s => φ s • V s) t = deriv φ t • V t + φ t • S.covDA γ V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiffAt_trD`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t : ℝ},
      t ∈ I →
        ∀ {e e' : OpenPartialHomeomorph X E},
          e ∈ atlas E X →
            e' ∈ atlas E X →
              γ t ∈ e.source →
                γ t ∈ e'.source →
                  ContDiffAt ℝ 3 (fun s => fderiv ℝ (↑(SingularityLab.Geometry.transition e e')) (↑e (γ s))) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {t : ℝ}, S.covDA γ (fun x => 0) t = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.gA_riemA_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} (V W : ℝ → E) (t : ℝ),
  S.gA γ (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) W t =
    S.gA γ (S.riemA γ W (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)) V t
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_indexBilinA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V W : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ V I →
        SingularityLab.Geometry.SmoothAlong γ W I → ∀ {t : ℝ}, t ∈ I → ContinuousAt (S.indexBilinA γ V W) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_rep_riemA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ V I →
        ∀ {t : ℝ},
          t ∈ I →
            ContinuousAt
              (SingularityLab.Geometry.rep (chartAt E (γ t)) γ
                (S.riemA γ V (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ)))
              t
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → S.IsJacobiAlong γ (fun x => 0) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.indexIntegrandA_add_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (ε : ℝ),
  DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
    DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t →
      S.indexIntegrandA γ (fun s => V s + ε • W s) t =
        S.indexIntegrandA γ V t + 2 * ε * S.indexBilinA γ V W t + ε ^ 2 * S.indexIntegrandA γ W t
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_rep_covDA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ V I →
        ∀ {t : ℝ}, t ∈ I → ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (S.covDA γ V)) t
```

#### `SingularityLab.Geometry.LorentzMetric.contDiffOn_parallel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {γ V : ℝ → E} {I : Set ℝ},
  M.IsGeodesic γ I → (∀ t ∈ I, HasDerivAt V (-((M.Γ (γ t)) (deriv γ t)) (V t)) t) → ContDiffOn ℝ (↑⊤) V I
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothAlong_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {φ : ℝ → ℝ},
  SingularityLab.Geometry.SmoothAlong γ V I →
    ContDiff ℝ 3 φ → SingularityLab.Geometry.SmoothAlong γ (fun s => φ s • V s) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothAlong_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ : ℝ → X} {I : Set ℝ}, SingularityLab.Geometry.SmoothAlong γ (fun x => 0) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.smoothAlong`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {J : ℝ → E}, S.IsJacobiAlong γ J I → SingularityLab.Geometry.SmoothAlong γ J I
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothAlong_add`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ : ℝ → X} {I : Set ℝ} {V W : ℝ → E},
  SingularityLab.Geometry.SmoothAlong γ V I →
    SingularityLab.Geometry.SmoothAlong γ W I → SingularityLab.Geometry.SmoothAlong γ (fun s => V s + W s) I
```

#### `SingularityLab.Geometry.LorentzSpacetime.continuousAt_gA_of_rep`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t : ℝ},
      t ∈ I →
        ∀ {V W : ℝ → E},
          ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
            ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ W) t → ContinuousAt (S.gA γ V W) t
```

## 模块 `SingularityLab.Geometry.NullNonMax`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetime.exists_timelike_pw_null`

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
                                          S.expVar γ (V 0) (Z 0) (s, τ 0) = γ (τ 0) ∧
                                            S.expVar γ (V (n - 1)) (Z (n - 1)) (s, τ n) = γ (τ n) ∧
                                              ∀ (k : ℕ),
                                                k + 1 < n →
                                                  S.expVar γ (V k) (Z k) (s, τ (k + 1)) =
                                                    S.expVar γ (V (k + 1)) (Z (k + 1)) (s, τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiffAt_deriv_of_contDiffAt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {F : Type u_3} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {f : ℝ → F} {t : ℝ},
  ContDiffAt ℝ 3 f t → ContDiffAt ℝ 2 (deriv f) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.contDiffAt_indexIntegrandA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {V : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ V I → ∀ {t : ℝ}, t ∈ I → ContDiffAt ℝ 2 (S.indexIntegrandA γ V) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.timelike_of_conjugate_null`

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
                              σ 0 (τ 0) = γ a ∧
                                σ 2 (τ 3) = γ b ∧ ∀ (k : ℕ), k + 1 < 3 → σ k (τ (k + 1)) = σ (k + 1) (τ (k + 1))
```

#### `SingularityLab.Geometry.LorentzSpacetime.energy_neg_null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {α β : ℝ},
      Set.Icc α β ⊆ I →
        (∀ t ∈ Set.Icc α β, S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t = 0) →
          ∀ {V Z : ℝ → E},
            SingularityLab.Geometry.SmoothAlong γ V I →
              SingularityLab.Geometry.SmoothAlong γ Z I →
                (∀ t ∈ Set.Icc α β, S.gA γ (S.covDA γ V) (SingularityLab.Geometry.vel γ) t = 0) →
                  ∀ {c₀ : ℝ},
                    c₀ < 0 →
                      (∀ t ∈ Set.Icc α β,
                          S.indexIntegrandA γ V t + S.gA γ (S.covDA γ Z) (SingularityLab.Geometry.vel γ) t = c₀) →
                        ∃ δ > 0,
                          ∀ s ∈ Set.Icc (-δ) δ,
                            ∀ t ∈ Set.Icc α β,
                              (s ≠ 0 → S.energyV (S.expVar γ V Z) (s, t) < 0) ∧
                                SingularityLab.Geometry.CurveDiffAt (fun t => S.expVar γ V Z (s, t)) t
```

#### `SingularityLab.Geometry.LorentzSpacetime.smoothAlong_smul'`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {φ : ℝ → ℝ},
  SingularityLab.Geometry.SmoothAlong γ V I →
    (∀ t ∈ I, ContDiffAt ℝ 3 φ t) → SingularityLab.Geometry.SmoothAlong γ (fun s => φ s • V s) I
```

## 模块 `SingularityLab.Geometry.GeodesicFamily`（18 项）

#### `SingularityLab.Geometry.LorentzSpacetime.GoodPt`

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
                      SingularityLab.Geometry.LorentzSpacetime E X → (ℝ → X) → (ℝ → E) → ℝ × ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.isOpen_goodPt`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : ℝ → X) (v : ℝ → E), IsOpen {q | S.GoodPt p v q}
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataV`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {X : Type u_2} →
        [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → OpenPartialHomeomorph X E → (ℝ → E × E) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.JacobiAt.congr_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ₁ γ₂ : ℝ → X} {J : ℝ → E} {t : ℝ},
  γ₁ =ᶠ[nhds t] γ₂ → S.JacobiAt γ₁ J t → S.JacobiAt γ₂ J t
```

#### `SingularityLab.Geometry.LorentzSpacetime.goodPt_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : ℝ → X} {v : ℝ → E} {q : ℝ × ℝ},
  S.GoodPt p v q →
    ∀ {e : OpenPartialHomeomorph X E},
      e ∈ atlas E X →
        S.geodAt (p q.1) (v q.1) q.2 ∈ e.source →
          ∃ W,
            IsOpen W ∧
              q ∈ W ∧
                (∀ q' ∈ W, q'.2 ∈ S.geodDom (p q'.1) (v q'.1) ∧ S.geodAt (p q'.1) (v q'.1) q'.2 ∈ e.source) ∧
                  ContDiffOn ℝ (↑⊤) (fun q' => ↑e (S.geodAt (p q'.1) (v q'.1) q'.2)) W
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt_isGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E),
  S.IsSpacetimeGeodesic (S.geodAt p v) (S.geodDom p v)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isGeodesicVariation_of_box`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : ℝ → X} {v : ℝ → E} {e : OpenPartialHomeomorph X E}
  (he : e ∈ atlas E X) {W : Set (ℝ × ℝ)},
  IsOpen W →
    (∀ q ∈ W, q.2 ∈ S.geodDom (p q.1) (v q.1) ∧ S.geodAt (p q.1) (v q.1) q.2 ∈ e.source) →
      ContDiffOn ℝ (↑⊤) (fun q => ↑e (S.geodAt (p q.1) (v q.1) q.2)) W →
        (S.metric e he).IsGeodesicVariation (fun q => ↑e (S.geodAt (p q.1) (v q.1) q.2)) W
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt_extend`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : X} {v : E} {ψ : ℝ → X} {J : Set ℝ},
  S.IsSpacetimeGeodesic ψ J →
    ∀ {t₂ : ℝ},
      t₂ ∈ J →
        t₂ ∈ S.geodDom p v →
          ψ t₂ = S.geodAt p v t₂ →
            SingularityLab.Geometry.vel ψ t₂ = SingularityLab.Geometry.vel (S.geodAt p v) t₂ →
              J ⊆ S.geodDom p v ∧ Set.EqOn ψ (S.geodAt p v) J
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_geodesicVariation_of_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    0 ∈ I →
      ∀ {J : ℝ → E},
        S.IsJacobiAlong γ J I →
          ∃ c O,
            IsOpen O ∧
              (∀ t ∈ I, (0, t) ∈ O) ∧
                (∀ t ∈ I, c (0, t) = γ t) ∧
                  (∀ q ∈ O, ∃ K, q.2 ∈ K ∧ S.IsSpacetimeGeodesic (fun t => c (q.1, t)) K) ∧
                    (∀ q ∈ O,
                        ∃ e,
                          ∃ (he : e ∈ atlas E X),
                            ∃ W,
                              IsOpen W ∧
                                q ∈ W ∧
                                  (∀ q' ∈ W, c q' ∈ e.source) ∧
                                    (S.metric e he).IsGeodesicVariation (fun q' => ↑e (c q')) W) ∧
                      ∀ t ∈ I, SingularityLab.Geometry.LorentzSpacetime.varField c t = J t
```

#### `SingularityLab.Geometry.LorentzSpacetime.goodPt_step`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {p : ℝ → X} {v : ℝ → E} {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {t₁ t₂ ε : ℝ},
      0 < ε →
        Set.Ioo (t₁ - ε) (t₁ + ε) ⊆ S.geodDom (p 0) (v 0) →
          (∀ t ∈ Set.Ioo (t₁ - ε) (t₁ + ε), S.geodAt (p 0) (v 0) t ∈ e.source) →
            t₂ ∈ Set.Ioo (t₁ - ε) (t₁ + ε) →
              ∀ {st : ℝ → E × E} {U₀ : Set ℝ},
                IsOpen U₀ →
                  0 ∈ U₀ →
                    ContDiffOn ℝ (↑⊤) st U₀ →
                      (∀ s ∈ U₀,
                          t₂ ∈ S.geodDom (p s) (v s) ∧
                            S.geodAt (p s) (v s) t₂ ∈ e.source ∧
                              ↑e (S.geodAt (p s) (v s) t₂) = (st s).1 ∧
                                deriv (fun τ => ↑e (S.geodAt (p s) (v s) τ)) t₂ = (st s).2) →
                        S.GoodPt p v (0, t₁)
```

#### `SingularityLab.Geometry.LorentzSpacetime.data_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e₀ : OpenPartialHomeomorph X E},
  e₀ ∈ atlas E X →
    ∀ {z : ℝ → E × E} {s : ℝ},
      (z s).1 ∈ e₀.target →
        0 ∈
            S.geodDom (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s)
              (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s) ∧
          S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s)
                (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s) 0 ∈
              e₀.source ∧
            ↑e₀
                  (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s)
                    (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s) 0) =
                (z s).1 ∧
              deriv
                  (fun τ =>
                    ↑e₀
                      (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s)
                        (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s) τ))
                  0 =
                (z s).2
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_congr_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ₁ γ₂ : ℝ → X} {V : ℝ → E} {s : ℝ},
  γ₁ =ᶠ[nhds s] γ₂ → S.covDA γ₁ V s = S.covDA γ₂ V s
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodFamily_jacobi`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e₀ : OpenPartialHomeomorph X E} (he₀ : e₀ ∈ atlas E X)
  {z : ℝ → E × E} {U₀ : Set ℝ},
  IsOpen U₀ →
    0 ∈ U₀ →
      ContDiffOn ℝ (↑⊤) z U₀ →
        (∀ s ∈ U₀, (z s).1 ∈ e₀.target) →
          S.IsJacobiAlong
              (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0))
              (SingularityLab.Geometry.LorentzSpacetime.varField fun q =>
                S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z q.1)
                  (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z q.1) q.2)
              (S.geodDom (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0)) ∧
            SingularityLab.Geometry.rep e₀
                  (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                    (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0))
                  (SingularityLab.Geometry.LorentzSpacetime.varField fun q =>
                    S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z q.1)
                      (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z q.1) q.2)
                  0 =
                deriv (fun s => (z s).1) 0 ∧
              SingularityLab.Geometry.rep e₀
                  (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                    (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0))
                  (S.covDA
                    (S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                      (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0))
                    (SingularityLab.Geometry.LorentzSpacetime.varField fun q =>
                      S.geodAt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z q.1)
                        (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z q.1) q.2))
                  0 =
                (S.metric e₀ he₀).covD (fun s => (z s).1) (fun s => (z s).2) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodFamily_good`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {e₀ : OpenPartialHomeomorph X E},
  e₀ ∈ atlas E X →
    ∀ {z : ℝ → E × E} {U₀ : Set ℝ},
      IsOpen U₀ →
        0 ∈ U₀ →
          ContDiffOn ℝ (↑⊤) z U₀ →
            (∀ s ∈ U₀, (z s).1 ∈ e₀.target) →
              ∀
                t ∈
                  S.geodDom (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z 0)
                    (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z 0),
                S.GoodPt (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z)
                  (SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z) (0, t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.varField`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {X : Type u_2} → [inst_2 : TopologicalSpace X] → [ChartedSpace E X] → (ℝ × ℝ → X) → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataP`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    {X : Type u_2} → [inst_1 : TopologicalSpace X] → OpenPartialHomeomorph X E → (ℝ → E × E) → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.rep_congr_curve`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [T2Space X] [SecondCountableTopology X]
  [Fact (Module.finrank ℝ E = 4)] {e : OpenPartialHomeomorph X E} {γ₁ γ₂ : ℝ → X} {V : ℝ → E} {t : ℝ},
  γ₁ =ᶠ[nhds t] γ₂ → SingularityLab.Geometry.rep e γ₁ V =ᶠ[nhds t] SingularityLab.Geometry.rep e γ₂ V
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataP.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {X : Type u_2} [inst_1 : TopologicalSpace X]
  (e₀ : OpenPartialHomeomorph X E) (z : ℝ → E × E) (s : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s = ↑e₀.symm (z s).1
```

## 模块 `SingularityLab.Geometry.NullSurface`（45 项）

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.k`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} → [inst_2 : NormedAddCommGroup F₂] → [inst_3 : NormedSpace ℝ F₂] → M.NullNormalPatch F₂ → F₂ → E
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.accel`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {F₂ : Type u_2} →
        [inst_2 : NormedAddCommGroup F₂] →
          [inst_3 : NormedSpace ℝ F₂] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.NullNormalPatch F₂ → F₂ → F₂ → E
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.recOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} →
          [inst_2 : NormedAddCommGroup F₂] →
            [inst_3 : NormedSpace ℝ F₂] →
              {motive : M.NullNormalPatch F₂ → Sort u} →
                (t : M.NullNormalPatch F₂) →
                  ((V : Set F₂) →
                      (isOpen_V : IsOpen V) →
                        (φ k : F₂ → E) →
                          (smooth_φ : ContDiffOn ℝ (↑⊤) φ V) →
                            (smooth_k : ContDiffOn ℝ (↑⊤) k V) →
                              (finiteDimensional : FiniteDimensional ℝ F₂) →
                                (dim_two : Module.finrank ℝ F₂ = 2) →
                                  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                    (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                      (spacelike :
                                          ∀ y ∈ V,
                                            ∀ (u : F₂),
                                              u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)) →
                                        (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0) →
                                          (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) →
                                            (ne_zero : ∀ y ∈ V, k y ≠ 0) →
                                              motive
                                                { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ,
                                                  smooth_k := smooth_k, finiteDimensional := finiteDimensional,
                                                  dim_two := dim_two, immersion := immersion, mem_U := mem_U,
                                                  spacelike := spacelike, normal := normal, null := null,
                                                  ne_zero := ne_zero }) →
                    motive t
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_rescale`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} {f : F₂ → ℝ},
  y ∈ P.V →
    DifferentiableAt ℝ f y →
      ∀ (u : F₂),
        (fderiv ℝ (fun z => f z • P.k z) y) u + ((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) (f y • P.k y) =
          (fderiv ℝ f y) u • P.k y + f y • P.weingarten y u
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rec`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} →
          [inst_2 : NormedAddCommGroup F₂] →
            [inst_3 : NormedSpace ℝ F₂] →
              {motive : M.NullNormalPatch F₂ → Sort u} →
                ((V : Set F₂) →
                    (isOpen_V : IsOpen V) →
                      (φ k : F₂ → E) →
                        (smooth_φ : ContDiffOn ℝ (↑⊤) φ V) →
                          (smooth_k : ContDiffOn ℝ (↑⊤) k V) →
                            (finiteDimensional : FiniteDimensional ℝ F₂) →
                              (dim_two : Module.finrank ℝ F₂ = 2) →
                                (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                  (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                    (spacelike :
                                        ∀ y ∈ V,
                                          ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)) →
                                      (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0) →
                                        (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) →
                                          (ne_zero : ∀ y ∈ V, k y ≠ 0) →
                                            motive
                                              { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ,
                                                smooth_k := smooth_k, finiteDimensional := finiteDimensional,
                                                dim_two := dim_two, immersion := immersion, mem_U := mem_U,
                                                spacelike := spacelike, normal := normal, null := null,
                                                ne_zero := ne_zero }) →
                  (t : M.NullNormalPatch F₂) → motive t
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂}, y ∈ P.V → ∀ (u v : F₂), P.secondFF y u v = P.secondFF y v u
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.hasDerivAt_g_comp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} {X Y : F₂ → E},
  y ∈ P.V →
    DifferentiableAt ℝ X y →
      DifferentiableAt ℝ Y y →
        ∀ (u : F₂),
          HasDerivAt (fun s => ((M.g (P.φ (y + s • u))) (X (y + s • u))) (Y (y + s • u)))
            (((M.g (P.φ y)) (((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) (X y))) (Y y) +
                  ((M.g (P.φ y)) (X y)) (((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) (Y y)) +
                ((M.g (P.φ y)) ((fderiv ℝ X y) u)) (Y y) +
              ((M.g (P.φ y)) (X y)) ((fderiv ℝ Y y) u))
            0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF_rescale`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} {f : F₂ → ℝ} (u v : F₂),
  ((M.g (P.φ y)) (f y • P.k y))
      (((fderiv ℝ (fderiv ℝ P.φ) y) u) v + ((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) ((fderiv ℝ P.φ y) v)) =
    f y * P.secondFF y u v
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      SingularityLab.Geometry.LorentzMetric E →
        (F₂ : Type u_3) → [inst : NormedAddCommGroup F₂] → [NormedSpace ℝ F₂] → Type (max u_1 u_3)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.eventually_line`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂}, y ∈ P.V → ∀ (u : F₂), ∀ᶠ (s : ℝ) in nhds 0, y + s • u ∈ P.V
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_perp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂}, y ∈ P.V → ∀ (u : F₂), ((M.g (P.φ y)) (P.k y)) (P.weingarten y u) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.normal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂),
  ∀ y ∈ self.V, ∀ (u : F₂), ((M.g (self.φ y)) (self.k y)) ((fderiv ℝ self.φ y) u) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ∀ y ∈ self.V, ((M.g (self.φ y)) (self.k y)) (self.k y) = 0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.isOpen_V`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), IsOpen self.V
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.finiteDimensional`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), FiniteDimensional ℝ F₂
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_secondFF`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂},
  y ∈ P.V → ∀ (u v : F₂), ((M.g (P.φ y)) (P.weingarten y u)) ((fderiv ℝ P.φ y) v) = -P.secondFF y u v
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.V`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} → [inst_2 : NormedAddCommGroup F₂] → [inst_3 : NormedSpace ℝ F₂] → M.NullNormalPatch F₂ → Set F₂
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.sizeOf_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] [inst_4 : SizeOf E] [inst_5 : SizeOf F₂] (V : Set F₂) (isOpen_V : IsOpen V) (φ k : F₂ → E)
  (smooth_φ : ContDiffOn ℝ (↑⊤) φ V) (smooth_k : ContDiffOn ℝ (↑⊤) k V) (finiteDimensional : FiniteDimensional ℝ F₂)
  (dim_two : Module.finrank ℝ F₂ = 2) (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y))
  (mem_U : ∀ y ∈ V, φ y ∈ M.U)
  (spacelike : ∀ y ∈ V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u))
  (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0)
  (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) (ne_zero : ∀ y ∈ V, k y ≠ 0),
  sizeOf
      { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ, smooth_k := smooth_k,
        finiteDimensional := finiteDimensional, dim_two := dim_two, immersion := immersion, mem_U := mem_U,
        spacelike := spacelike, normal := normal, null := null, ne_zero := ne_zero } =
    1 + sizeOf isOpen_V + sizeOf finiteDimensional + sizeOf dim_two
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {P : Sort u} →
  {E : Type u_1} →
    {inst : NormedAddCommGroup E} →
      {inst_1 : NormedSpace ℝ E} →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {F₂ : Type u_3} →
            {inst_2 : NormedAddCommGroup F₂} →
              {inst_3 : NormedSpace ℝ F₂} →
                {t : M.NullNormalPatch F₂} →
                  {E' : Type u_1} →
                    {inst' : NormedAddCommGroup E'} →
                      {inst'_1 : NormedSpace ℝ E'} →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} →
                          {F₂' : Type u_3} →
                            {inst'_2 : NormedAddCommGroup F₂'} →
                              {inst'_3 : NormedSpace ℝ F₂'} →
                                {t' : M'.NullNormalPatch F₂'} →
                                  E = E' →
                                    inst ≍ inst' →
                                      inst_1 ≍ inst'_1 →
                                        M ≍ M' →
                                          F₂ = F₂' →
                                            inst_2 ≍ inst'_2 →
                                              inst_3 ≍ inst'_3 →
                                                t ≍ t' →
                                                  SingularityLab.Geometry.LorentzMetric.NullNormalPatch.noConfusionType
                                                    P t t'
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.smooth_φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ContDiffOn ℝ (↑⊤) self.φ self.V
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mem_U`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ∀ y ∈ self.V, self.φ y ∈ M.U
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.contDiffAt_φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂}, y ∈ P.V → ContDiffAt ℝ (↑⊤) P.φ y
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {F₂ : Type u_2} →
        [inst_2 : NormedAddCommGroup F₂] →
          [inst_3 : NormedSpace ℝ F₂] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.NullNormalPatch F₂ → F₂ → F₂ → F₂ → ℝ
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.noConfusionType`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  Sort u →
  {E : Type u_1} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        {M : SingularityLab.Geometry.LorentzMetric E} →
          {F₂ : Type u_3} →
            [inst_2 : NormedAddCommGroup F₂] →
              [inst_3 : NormedSpace ℝ F₂] →
                M.NullNormalPatch F₂ →
                  {E' : Type u_1} →
                    [inst' : NormedAddCommGroup E'] →
                      [inst'_1 : NormedSpace ℝ E'] →
                        {M' : SingularityLab.Geometry.LorentzMetric E'} →
                          {F₂' : Type u_3} →
                            [inst'_2 : NormedAddCommGroup F₂'] →
                              [inst'_3 : NormedSpace ℝ F₂'] → M'.NullNormalPatch F₂' → Sort u
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.dim_two`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), Module.finrank ℝ F₂ = 2
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.contDiffAt_k`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂}, y ∈ P.V → ContDiffAt ℝ (↑⊤) P.k y
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₂ : Type u_2}
  [inst_2 : NormedAddCommGroup F₂] [inst_3 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) (y u : F₂),
  P.weingarten y u = (fderiv ℝ P.k y) u + ((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) (P.k y)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_sum`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} {ι : Type u_3} (s : Finset ι) (c : ι → ℝ) (u : ι → F₂),
  P.weingarten y (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • P.weingarten y (u i)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.ne_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ∀ y ∈ self.V, self.k y ≠ 0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.secondFF.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₂ : Type u_2}
  [inst_2 : NormedAddCommGroup F₂] [inst_3 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) (y u v : F₂),
  P.secondFF y u v =
    ((M.g (P.φ y)) (P.k y))
      (((fderiv ℝ (fderiv ℝ P.φ) y) u) v + ((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) u)) ((fderiv ℝ P.φ y) v))
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.accel_secondFF`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) (y w : F₂), ((M.g (P.φ y)) (P.k y)) (P.accel y w) = P.secondFF y w w
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} →
          [inst_2 : NormedAddCommGroup F₂] →
            [inst_3 : NormedSpace ℝ F₂] →
              (V : Set F₂) →
                IsOpen V →
                  (φ k : F₂ → E) →
                    ContDiffOn ℝ (↑⊤) φ V →
                      ContDiffOn ℝ (↑⊤) k V →
                        FiniteDimensional ℝ F₂ →
                          Module.finrank ℝ F₂ = 2 →
                            (∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                              (∀ y ∈ V, φ y ∈ M.U) →
                                (∀ y ∈ V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)) →
                                  (∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0) →
                                    (∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) → (∀ y ∈ V, k y ≠ 0) → M.NullNormalPatch F₂
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {F₂ : Type u_2} →
        [inst_2 : NormedAddCommGroup F₂] →
          [inst_3 : NormedSpace ℝ F₂] →
            {M : SingularityLab.Geometry.LorentzMetric E} → M.NullNormalPatch F₂ → F₂ → F₂ → E
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.casesOn`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} →
          [inst_2 : NormedAddCommGroup F₂] →
            [inst_3 : NormedSpace ℝ F₂] →
              {motive : M.NullNormalPatch F₂ → Sort u} →
                (t : M.NullNormalPatch F₂) →
                  ((V : Set F₂) →
                      (isOpen_V : IsOpen V) →
                        (φ k : F₂ → E) →
                          (smooth_φ : ContDiffOn ℝ (↑⊤) φ V) →
                            (smooth_k : ContDiffOn ℝ (↑⊤) k V) →
                              (finiteDimensional : FiniteDimensional ℝ F₂) →
                                (dim_two : Module.finrank ℝ F₂ = 2) →
                                  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) →
                                    (mem_U : ∀ y ∈ V, φ y ∈ M.U) →
                                      (spacelike :
                                          ∀ y ∈ V,
                                            ∀ (u : F₂),
                                              u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)) →
                                        (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0) →
                                          (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) →
                                            (ne_zero : ∀ y ∈ V, k y ≠ 0) →
                                              motive
                                                { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ,
                                                  smooth_k := smooth_k, finiteDimensional := finiteDimensional,
                                                  dim_two := dim_two, immersion := immersion, mem_U := mem_U,
                                                  spacelike := spacelike, normal := normal, null := null,
                                                  ne_zero := ne_zero }) →
                    motive t
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_symm`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂},
  y ∈ P.V →
    ∀ (u v : F₂),
      ((M.g (P.φ y)) (P.weingarten y u)) ((fderiv ℝ P.φ y) v) = ((M.g (P.φ y)) (P.weingarten y v)) ((fderiv ℝ P.φ y) u)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.smooth_k`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ContDiffOn ℝ (↑⊤) self.k self.V
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.spacelike`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂),
  ∀ y ∈ self.V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (self.φ y)) ((fderiv ℝ self.φ y) u)) ((fderiv ℝ self.φ y) u)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.φ`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} → [inst_2 : NormedAddCommGroup F₂] → [inst_3 : NormedSpace ℝ F₂] → M.NullNormalPatch F₂ → F₂ → E
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.injEq`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (V : Set F₂) (isOpen_V : IsOpen V) (φ k : F₂ → E) (smooth_φ : ContDiffOn ℝ (↑⊤) φ V)
  (smooth_k : ContDiffOn ℝ (↑⊤) k V) (finiteDimensional : FiniteDimensional ℝ F₂) (dim_two : Module.finrank ℝ F₂ = 2)
  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) (mem_U : ∀ y ∈ V, φ y ∈ M.U)
  (spacelike : ∀ y ∈ V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u))
  (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0)
  (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) (ne_zero : ∀ y ∈ V, k y ≠ 0) (V_1 : Set F₂) (isOpen_V_1 : IsOpen V_1)
  (φ_1 k_1 : F₂ → E) (smooth_φ_1 : ContDiffOn ℝ (↑⊤) φ_1 V_1) (smooth_k_1 : ContDiffOn ℝ (↑⊤) k_1 V_1)
  (finiteDimensional_1 : FiniteDimensional ℝ F₂) (dim_two_1 : Module.finrank ℝ F₂ = 2)
  (immersion_1 : ∀ y ∈ V_1, Function.Injective ⇑(fderiv ℝ φ_1 y)) (mem_U_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U)
  (spacelike_1 : ∀ y ∈ V_1, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ_1 y)) ((fderiv ℝ φ_1 y) u)) ((fderiv ℝ φ_1 y) u))
  (normal_1 : ∀ y ∈ V_1, ∀ (u : F₂), ((M.g (φ_1 y)) (k_1 y)) ((fderiv ℝ φ_1 y) u) = 0)
  (null_1 : ∀ y ∈ V_1, ((M.g (φ_1 y)) (k_1 y)) (k_1 y) = 0) (ne_zero_1 : ∀ y ∈ V_1, k_1 y ≠ 0),
  ({ V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ, smooth_k := smooth_k,
        finiteDimensional := finiteDimensional, dim_two := dim_two, immersion := immersion, mem_U := mem_U,
        spacelike := spacelike, normal := normal, null := null, ne_zero := ne_zero } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, k := k_1, smooth_φ := smooth_φ_1, smooth_k := smooth_k_1,
        finiteDimensional := finiteDimensional_1, dim_two := dim_two_1, immersion := immersion_1, mem_U := mem_U_1,
        spacelike := spacelike_1, normal := normal_1, null := null_1, ne_zero := ne_zero_1 }) =
    (V = V_1 ∧ φ = φ_1 ∧ k = k_1)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} (c : ℝ) (u : F₂), P.weingarten y (c • u) = c • P.weingarten y u
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.ctorIdx`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} → {inst_2 : NormedAddCommGroup F₂} → {inst_3 : NormedSpace ℝ F₂} → M.NullNormalPatch F₂ → ℕ
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.noConfusion`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {inst : NormedAddCommGroup E} →
    {inst_1 : NormedSpace ℝ E} →
      {M : SingularityLab.Geometry.LorentzMetric E} →
        {F₂ : Type u_3} →
          {inst_2 : NormedAddCommGroup F₂} →
            {inst_3 : NormedSpace ℝ F₂} →
              {P : Sort u} →
                {V : Set F₂} →
                  {isOpen_V : IsOpen V} →
                    {φ k : F₂ → E} →
                      {smooth_φ : ContDiffOn ℝ (↑⊤) φ V} →
                        {smooth_k : ContDiffOn ℝ (↑⊤) k V} →
                          {finiteDimensional : FiniteDimensional ℝ F₂} →
                            {dim_two : Module.finrank ℝ F₂ = 2} →
                              {immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)} →
                                {mem_U : ∀ y ∈ V, φ y ∈ M.U} →
                                  {spacelike :
                                      ∀ y ∈ V,
                                        ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)} →
                                    {normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0} →
                                      {null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0} →
                                        {ne_zero : ∀ y ∈ V, k y ≠ 0} →
                                          {V' : Set F₂} →
                                            {isOpen_V' : IsOpen V'} →
                                              {φ' k' : F₂ → E} →
                                                {smooth_φ' : ContDiffOn ℝ (↑⊤) φ' V'} →
                                                  {smooth_k' : ContDiffOn ℝ (↑⊤) k' V'} →
                                                    {finiteDimensional' : FiniteDimensional ℝ F₂} →
                                                      {dim_two' : Module.finrank ℝ F₂ = 2} →
                                                        {immersion' : ∀ y ∈ V', Function.Injective ⇑(fderiv ℝ φ' y)} →
                                                          {mem_U' : ∀ y ∈ V', φ' y ∈ M.U} →
                                                            {spacelike' :
                                                                ∀ y ∈ V',
                                                                  ∀ (u : F₂),
                                                                    u ≠ 0 →
                                                                      0 <
                                                                        ((M.g (φ' y)) ((fderiv ℝ φ' y) u))
                                                                          ((fderiv ℝ φ' y) u)} →
                                                              {normal' :
                                                                  ∀ y ∈ V',
                                                                    ∀ (u : F₂),
                                                                      ((M.g (φ' y)) (k' y)) ((fderiv ℝ φ' y) u) = 0} →
                                                                {null' : ∀ y ∈ V', ((M.g (φ' y)) (k' y)) (k' y) = 0} →
                                                                  {ne_zero' : ∀ y ∈ V', k' y ≠ 0} →
                                                                    { V := V, isOpen_V := isOpen_V, φ := φ, k := k,
                                                                          smooth_φ := smooth_φ, smooth_k := smooth_k,
                                                                          finiteDimensional := finiteDimensional,
                                                                          dim_two := dim_two, immersion := immersion,
                                                                          mem_U := mem_U, spacelike := spacelike,
                                                                          normal := normal, null := null,
                                                                          ne_zero := ne_zero } =
                                                                        { V := V', isOpen_V := isOpen_V', φ := φ',
                                                                          k := k', smooth_φ := smooth_φ',
                                                                          smooth_k := smooth_k',
                                                                          finiteDimensional := finiteDimensional',
                                                                          dim_two := dim_two', immersion := immersion',
                                                                          mem_U := mem_U', spacelike := spacelike',
                                                                          normal := normal', null := null',
                                                                          ne_zero := ne_zero' } →
                                                                      (V ≍ V' → φ ≍ φ' → k ≍ k' → P) → P
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.immersion`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (self : M.NullNormalPatch F₂), ∀ y ∈ self.V, Function.Injective ⇑(fderiv ℝ self.φ y)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.weingarten_add`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_2}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y : F₂} (u v : F₂), P.weingarten y (u + v) = P.weingarten y u + P.weingarten y v
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.inj`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {inst : NormedAddCommGroup E} {inst_1 : NormedSpace ℝ E}
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} {inst_2 : NormedAddCommGroup F₂}
  {inst_3 : NormedSpace ℝ F₂} {V : Set F₂} {isOpen_V : IsOpen V} {φ k : F₂ → E} {smooth_φ : ContDiffOn ℝ (↑⊤) φ V}
  {smooth_k : ContDiffOn ℝ (↑⊤) k V} {finiteDimensional : FiniteDimensional ℝ F₂} {dim_two : Module.finrank ℝ F₂ = 2}
  {immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)} {mem_U : ∀ y ∈ V, φ y ∈ M.U}
  {spacelike : ∀ y ∈ V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u)}
  {normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0}
  {null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0} {ne_zero : ∀ y ∈ V, k y ≠ 0} {V_1 : Set F₂} {isOpen_V_1 : IsOpen V_1}
  {φ_1 k_1 : F₂ → E} {smooth_φ_1 : ContDiffOn ℝ (↑⊤) φ_1 V_1} {smooth_k_1 : ContDiffOn ℝ (↑⊤) k_1 V_1}
  {finiteDimensional_1 : FiniteDimensional ℝ F₂} {dim_two_1 : Module.finrank ℝ F₂ = 2}
  {immersion_1 : ∀ y ∈ V_1, Function.Injective ⇑(fderiv ℝ φ_1 y)} {mem_U_1 : ∀ y ∈ V_1, φ_1 y ∈ M.U}
  {spacelike_1 : ∀ y ∈ V_1, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ_1 y)) ((fderiv ℝ φ_1 y) u)) ((fderiv ℝ φ_1 y) u)}
  {normal_1 : ∀ y ∈ V_1, ∀ (u : F₂), ((M.g (φ_1 y)) (k_1 y)) ((fderiv ℝ φ_1 y) u) = 0}
  {null_1 : ∀ y ∈ V_1, ((M.g (φ_1 y)) (k_1 y)) (k_1 y) = 0} {ne_zero_1 : ∀ y ∈ V_1, k_1 y ≠ 0},
  { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ, smooth_k := smooth_k,
        finiteDimensional := finiteDimensional, dim_two := dim_two, immersion := immersion, mem_U := mem_U,
        spacelike := spacelike, normal := normal, null := null, ne_zero := ne_zero } =
      { V := V_1, isOpen_V := isOpen_V_1, φ := φ_1, k := k_1, smooth_φ := smooth_φ_1, smooth_k := smooth_k_1,
        finiteDimensional := finiteDimensional_1, dim_two := dim_two_1, immersion := immersion_1, mem_U := mem_U_1,
        spacelike := spacelike_1, normal := normal_1, null := null_1, ne_zero := ne_zero_1 } →
    V = V_1 ∧ φ = φ_1 ∧ k = k_1
```

## 模块 `SingularityLab.Geometry.NullFocal`（36 项）

#### `SingularityLab.Geometry.LorentzSpacetime.normalJac_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V →
    ∀ (v : F₂),
      S.IsJacobiAlong (S.normalGeod P y₀) (S.normalJac P y₀ v) (S.normalDom P y₀) ∧
        SingularityLab.Geometry.rep e (S.normalGeod P y₀) (S.normalJac P y₀ v) 0 = (fderiv ℝ P.φ y₀) v ∧
          SingularityLab.Geometry.rep e (S.normalGeod P y₀) (S.covDA (S.normalGeod P y₀) (S.normalJac P y₀ v)) 0 =
            P.weingarten y₀ v
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalJac_sum`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V →
    ∀ {ι : Type u_4} (s : Finset ι) (c : ι → ℝ) (u : ι → F₂),
      Set.EqOn (S.normalJac P y₀ (∑ i ∈ s, c i • u i)) (fun t => ∑ i ∈ s, c i • S.normalJac P y₀ (u i) t)
        (S.normalDom P y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.gA0`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ (X_1 Y : ℝ → E),
      S.gA (S.normalGeod P y₀) X_1 Y 0 =
        (((S.metric e he).g (P.φ y₀)) (SingularityLab.Geometry.rep e (S.normalGeod P y₀) X_1 0))
          (SingularityLab.Geometry.rep e (S.normalGeod P y₀) Y 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataV.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {X : Type u_2} [inst_2 : TopologicalSpace X]
  [inst_3 : ChartedSpace E X] (e₀ : OpenPartialHomeomorph X E) (z : ℝ → E × E) (s : ℝ),
  SingularityLab.Geometry.LorentzSpacetime.dataV e₀ z s =
    (SingularityLab.Geometry.trD e₀ (chartAt E (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s))
        (SingularityLab.Geometry.LorentzSpacetime.dataP e₀ z s))
      (z s).2
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V →
    0 ∈ S.normalDom P y₀ ∧
      S.normalGeod P y₀ 0 ∈ e.source ∧
        ↑e (S.normalGeod P y₀ 0) = P.φ y₀ ∧
          SingularityLab.Geometry.rep e (S.normalGeod P y₀) (SingularityLab.Geometry.vel (S.normalGeod P y₀)) 0 = P.k y₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.φ_mem_target`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y : F₂},
  y ∈ P.V → P.φ y ∈ e.target
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalData.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂) (s : ℝ),
  S.normalData P y₀ v s = (P.φ (y₀ + s • v), P.k (y₀ + s • v))
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.isNullFocal_iff_det`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ {b : ℝ},
      b ∈ S.normalDom P y₀ →
        0 < b →
          (S.IsNullFocal P y₀ b ↔ (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) b).det = 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.recOn`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {P : (S.metric e he).NullNormalPatch F₂} →
                                    {y₀ : F₂} →
                                      {u : Fin 2 → F₂} →
                                        {l : ℝ → E} →
                                          {f : Fin 2 → ℝ → E} →
                                            {motive : S.ScreenData P y₀ u l f → Sort u} →
                                              (t : S.ScreenData P y₀ u l f) →
                                                ((mem : y₀ ∈ P.V) →
                                                    (frame :
                                                        S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀)) →
                                                      (init :
                                                          ∀ (j : Fin 2),
                                                            SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 =
                                                              (fderiv ℝ P.φ y₀) (u j)) →
                                                        (orth :
                                                            ∀ (i j : Fin 2),
                                                              (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i)))
                                                                  ((fderiv ℝ P.φ y₀) (u j)) =
                                                                if i = j then 1 else 0) →
                                                          motive ⋯) →
                                                  motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.expand_orthonormal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂}
  {u : Fin 2 → F₂},
  (∀ (i j : Fin 2),
      (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i))) ((fderiv ℝ P.φ y₀) (u j)) = if i = j then 1 else 0) →
    ∀ (v : F₂), v = ∑ j, (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) v)) ((fderiv ℝ P.φ y₀) (u j)) • u j
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.rec`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {P : (S.metric e he).NullNormalPatch F₂} →
                                    {y₀ : F₂} →
                                      {u : Fin 2 → F₂} →
                                        {l : ℝ → E} →
                                          {f : Fin 2 → ℝ → E} →
                                            {motive : S.ScreenData P y₀ u l f → Sort u} →
                                              ((mem : y₀ ∈ P.V) →
                                                  (frame :
                                                      S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀)) →
                                                    (init :
                                                        ∀ (j : Fin 2),
                                                          SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 =
                                                            (fderiv ℝ P.φ y₀) (u j)) →
                                                      (orth :
                                                          ∀ (i j : Fin 2),
                                                            (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i)))
                                                                ((fderiv ℝ P.φ y₀) (u j)) =
                                                              if i = j then 1 else 0) →
                                                        motive ⋯) →
                                                (t : S.ScreenData P y₀ u l f) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.nullFocal_of_index_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ {b : ℝ},
      0 < b →
        Set.Icc 0 b ⊆ S.normalDom P y₀ →
          ∀ {V : ℝ → E},
            SingularityLab.Geometry.SmoothAlong (S.normalGeod P y₀) V (S.normalDom P y₀) →
              (∀ t ∈ Set.Icc 0 b, S.gA (S.normalGeod P y₀) (SingularityLab.Geometry.vel (S.normalGeod P y₀)) V t = 0) →
                (∀ t ∈ Set.Icc 0 b,
                    S.gA (S.normalGeod P y₀) (SingularityLab.Geometry.vel (S.normalGeod P y₀))
                        (S.covDA (S.normalGeod P y₀) V) t =
                      0) →
                  ∀ {w : F₂},
                    SingularityLab.Geometry.rep e (S.normalGeod P y₀) V 0 = (fderiv ℝ P.φ y₀) w →
                      V b = 0 →
                        S.indexA (S.normalGeod P y₀) V 0 b - P.secondFF y₀ w w < 0 →
                          ∃ t ∈ Set.Ioc 0 b, S.IsNullFocal P y₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E}, S.ScreenData P y₀ u l f → y₀ ∈ P.V
```

#### `SingularityLab.Geometry.LorentzSpacetime.secondFF_sum`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y : F₂) (c : Fin 2 → ℝ)
  (u : Fin 2 → F₂), P.secondFF y (∑ j, c j • u j) (∑ j, c j • u j) = ∑ i, ∑ j, c i * c j * P.secondFF y (u i) (u j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_nullFrameAlong_of`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {t₀ : ℝ},
      t₀ ∈ I →
        ∀ {l₀ : E} {f₀ : Fin d → E},
          S.gA γ (SingularityLab.Geometry.vel γ) (SingularityLab.Geometry.vel γ) t₀ = 0 →
            (((S.met (γ t₀)).g (↑(chartAt E (γ t₀)) (γ t₀))) l₀) l₀ = 0 →
              (((S.met (γ t₀)).g (↑(chartAt E (γ t₀)) (γ t₀))) (SingularityLab.Geometry.vel γ t₀)) l₀ = -1 →
                (∀ (i : Fin d),
                    (((S.met (γ t₀)).g (↑(chartAt E (γ t₀)) (γ t₀))) (SingularityLab.Geometry.vel γ t₀)) (f₀ i) = 0) →
                  (∀ (i : Fin d), (((S.met (γ t₀)).g (↑(chartAt E (γ t₀)) (γ t₀))) l₀) (f₀ i) = 0) →
                    (∀ (i j : Fin d),
                        (((S.met (γ t₀)).g (↑(chartAt E (γ t₀)) (γ t₀))) (f₀ i)) (f₀ j) = if i = j then 1 else 0) →
                      ∃ l f, S.IsNullFrameAlong γ l f I ∧ l t₀ = l₀ ∧ ∀ (i : Fin d), f i t₀ = f₀ i
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.nullFocal_of_budget`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ {t₁ κ : ℝ} {a : ℝ → ℝ},
      Set.Icc 0 t₁ ⊆ S.normalDom P y₀ →
        ∑ j, P.secondFF y₀ (u j) (u j) = 2 * κ →
          ContinuousOn a (Set.Icc 0 t₁) →
            (∀ t ∈ Set.Icc 0 t₁, 0 ≤ a t) →
              (∀ t ∈ Set.Icc 0 t₁, -(2 * a t) ≤ S.ricA (S.normalGeod P y₀) t) →
                ∫ (t : ℝ) in 0..t₁, a t < κ →
                  1 ≤ (κ - ∫ (t : ℝ) in 0..t₁, a t) * (t₁ - 0) → ∃ b ∈ Set.Ioc 0 t₁, S.IsNullFocal P y₀ b
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsNullFocal`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_screenFrame`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V →
    ∃ u l f,
      S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀) ∧
        (∀ (j : Fin 2), SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 = (fderiv ℝ P.φ y₀) (u j)) ∧
          ∀ (i j : Fin 2),
            (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i))) ((fderiv ℝ P.φ y₀) (u j)) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod_isGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y₀ : F₂),
  S.IsSpacetimeGeodesic (S.normalGeod P y₀) (S.normalDom P y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.frame`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f → S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_screenData`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V → ∃ u l f, S.ScreenData P y₀ u l f
```

#### `SingularityLab.Geometry.LorentzSpacetime.index_frame_null_local`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {l : ℝ → E} {f : Fin 2 → ℝ → E},
      S.IsNullFrameAlong γ l f I →
        ∀ {V : ℝ → E} {t : ℝ},
          t ∈ I →
            S.gA γ (SingularityLab.Geometry.vel γ) V t = 0 →
              S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ V) t = 0 →
                DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
                  ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (S.covDA γ V)) t →
                    ContinuousAt (S.tidalA γ f) t ∧
                      SingularityLab.MatrixODE.HasVDerivAt (S.compsA γ f V) (S.compsA γ f (S.covDA γ V) t) t ∧
                        ContinuousAt (S.compsA γ f (S.covDA γ V)) t ∧
                          S.indexIntegrandA γ V t =
                            SingularityLab.MatrixODE.indexIntegrand (S.tidalA γ f t) (S.compsA γ f V t)
                              (S.compsA γ f (S.covDA γ V) t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalFam`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → F₂ → ℝ × ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.init`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ (j : Fin 2), SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 = (fderiv ℝ P.φ y₀) (u j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalDom`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  (S.metric e he).NullNormalPatch F₂ →
                                    F₂ → (Fin 2 → F₂) → (ℝ → E) → (Fin 2 → ℝ → E) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalJac`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → F₂ → ℝ → E
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalData_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂),
  S.normalData P y₀ v 0 = (P.φ y₀, P.k y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataP_normal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂),
  SingularityLab.Geometry.LorentzSpacetime.dataP e (S.normalData P y₀ v) 0 = ↑e.symm (P.φ y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalData`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → F₂ → ℝ → E × E
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  y₀ ∈ P.V →
    S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀) →
      (∀ (j : Fin 2), SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 = (fderiv ℝ P.φ y₀) (u j)) →
        (∀ (i j : Fin 2),
            (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i))) ((fderiv ℝ P.φ y₀) (u j)) =
              if i = j then 1 else 0) →
          S.ScreenData P y₀ u l f
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.orth`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ (i j : Fin 2),
      (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i))) ((fderiv ℝ P.φ y₀) (u j)) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → F₂ → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.casesOn`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {P : (S.metric e he).NullNormalPatch F₂} →
                                    {y₀ : F₂} →
                                      {u : Fin 2 → F₂} →
                                        {l : ℝ → E} →
                                          {f : Fin 2 → ℝ → E} →
                                            {motive : S.ScreenData P y₀ u l f → Sort u} →
                                              (t : S.ScreenData P y₀ u l f) →
                                                ((mem : y₀ ∈ P.V) →
                                                    (frame :
                                                        S.IsNullFrameAlong (S.normalGeod P y₀) l f (S.normalDom P y₀)) →
                                                      (init :
                                                          ∀ (j : Fin 2),
                                                            SingularityLab.Geometry.rep e (S.normalGeod P y₀) (f j) 0 =
                                                              (fderiv ℝ P.φ y₀) (u j)) →
                                                        (orth :
                                                            ∀ (i j : Fin 2),
                                                              (((S.metric e he).g (P.φ y₀)) ((fderiv ℝ P.φ y₀) (u i)))
                                                                  ((fderiv ℝ P.φ y₀) (u j)) =
                                                                if i = j then 1 else 0) →
                                                          motive ⋯) →
                                                  motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataV_normal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) (y₀ v : F₂),
  SingularityLab.Geometry.LorentzSpacetime.dataV e (S.normalData P y₀ v) 0 =
    (SingularityLab.Geometry.trD e (chartAt E (↑e.symm (P.φ y₀))) (↑e.symm (P.φ y₀))) (P.k y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.init_data`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    (∀ (j : Fin 2),
        S.gA (S.normalGeod P y₀) (SingularityLab.Geometry.vel (S.normalGeod P y₀)) (S.normalJac P y₀ (u j)) 0 = 0) ∧
      (∀ (j : Fin 2),
          S.gA (S.normalGeod P y₀) (SingularityLab.Geometry.vel (S.normalGeod P y₀))
              (S.covDA (S.normalGeod P y₀) (S.normalJac P y₀ (u j))) 0 =
            0) ∧
        S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 = 1 ∧
          (S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0 =
              Matrix.of fun i j => -P.secondFF y₀ (u j) (u i)) ∧
            SingularityLab.MatrixODE.wronskian (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0)
                  (S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0) =
                0 ∧
              SingularityLab.MatrixODE.theta (S.jacobiMatA (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0)
                  (S.jacobiMatA' (S.normalGeod P y₀) f (fun j => S.normalJac P y₀ (u j)) 0) =
                -∑ j, P.secondFF y₀ (u j) (u j)
```

## 模块 `SingularityLab.Geometry.EnergyVariation`（6 项）

#### `SingularityLab.Geometry.LorentzSpacetime.energy_variation`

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
          ∀ {V Z : ℝ → E},
            SingularityLab.Geometry.SmoothAlong γ V I →
              SingularityLab.Geometry.SmoothAlong γ Z I →
                ∃ δ > 0,
                  ∃ E₁,
                    (∀ s ∈ Set.Ioo (-δ) δ,
                        HasDerivAt (fun s => ∫ (t : ℝ) in a..b, S.energyV (S.expVar γ V Z) (s, t)) (E₁ s) s) ∧
                      E₁ 0 =
                          2 *
                            (S.gA γ V (SingularityLab.Geometry.vel γ) b - S.gA γ V (SingularityLab.Geometry.vel γ) a) ∧
                        HasDerivAt E₁
                          (2 *
                            (S.indexA γ V a b +
                              (S.gA γ Z (SingularityLab.Geometry.vel γ) b -
                                S.gA γ Z (SingularityLab.Geometry.vel γ) a)))
                          0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.accel.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₂ : Type u_2}
  [inst_2 : NormedAddCommGroup F₂] [inst_3 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) (y w : F₂),
  P.accel y w = ((fderiv ℝ (fderiv ℝ P.φ) y) w) w + ((M.Γ (P.φ y)) ((fderiv ℝ P.φ y) w)) ((fderiv ℝ P.φ y) w)
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.surface_osculation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ {V Z : ℝ → E} {w : F₂},
      SingularityLab.Geometry.rep e (S.normalGeod P y₀) V 0 = (fderiv ℝ P.φ y₀) w →
        SingularityLab.Geometry.rep e (S.normalGeod P y₀) Z 0 = P.accel y₀ w →
          S.expVar (S.normalGeod P y₀) V Z (0, 0) = ↑e.symm (P.φ (y₀ + 0 • w)) ∧
            SingularityLab.Geometry.vel (fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0)) 0 =
                SingularityLab.Geometry.vel (fun s => ↑e.symm (P.φ (y₀ + s • w))) 0 ∧
              S.covDA (fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0))
                  (SingularityLab.Geometry.vel fun s => S.expVar (S.normalGeod P y₀) V Z (s, 0)) 0 =
                S.covDA (fun s => ↑e.symm (P.φ (y₀ + s • w)))
                  (SingularityLab.Geometry.vel fun s => ↑e.symm (P.φ (y₀ + s • w))) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.ScreenData.surface_energy_variation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {P : (S.metric e he).NullNormalPatch F₂} {y₀ : F₂}
  {u : Fin 2 → F₂} {l : ℝ → E} {f : Fin 2 → ℝ → E},
  S.ScreenData P y₀ u l f →
    ∀ {b : ℝ},
      0 < b →
        Set.Icc 0 b ⊆ S.normalDom P y₀ →
          ∀ {V Z : ℝ → E},
            SingularityLab.Geometry.SmoothAlong (S.normalGeod P y₀) V (S.normalDom P y₀) →
              SingularityLab.Geometry.SmoothAlong (S.normalGeod P y₀) Z (S.normalDom P y₀) →
                ∀ {w : F₂},
                  SingularityLab.Geometry.rep e (S.normalGeod P y₀) V 0 = (fderiv ℝ P.φ y₀) w →
                    SingularityLab.Geometry.rep e (S.normalGeod P y₀) Z 0 = P.accel y₀ w →
                      V b = 0 →
                        Z b = 0 →
                          ∃ δ > 0,
                            ∃ E₁,
                              (∀ s ∈ Set.Ioo (-δ) δ,
                                  HasDerivAt
                                    (fun s => ∫ (t : ℝ) in 0..b, S.energyV (S.expVar (S.normalGeod P y₀) V Z) (s, t))
                                    (E₁ s) s) ∧
                                E₁ 0 = 0 ∧
                                  HasDerivAt E₁ (2 * (S.indexA (S.normalGeod P y₀) V 0 b - P.secondFF y₀ w w)) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.vel_covDA_eq_of_chart`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {σ τ : ℝ → X} {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X),
  σ 0 = τ 0 →
    σ 0 ∈ e.source →
      SingularityLab.Geometry.CurveDiffAt σ 0 →
        SingularityLab.Geometry.CurveDiffAt τ 0 →
          ∀ {A B : ℝ → E} {a b : E},
            SingularityLab.Geometry.rep e σ (SingularityLab.Geometry.vel σ) =ᶠ[nhds 0] A →
              SingularityLab.Geometry.rep e τ (SingularityLab.Geometry.vel τ) =ᶠ[nhds 0] B →
                A 0 = B 0 →
                  HasDerivAt A a 0 →
                    HasDerivAt B b 0 →
                      a + (((S.metric e he).Γ (↑e (σ 0))) (A 0)) (A 0) =
                          b + (((S.metric e he).Γ (↑e (σ 0))) (B 0)) (B 0) →
                        SingularityLab.Geometry.vel σ 0 = SingularityLab.Geometry.vel τ 0 ∧
                          S.covDA σ (SingularityLab.Geometry.vel σ) 0 = S.covDA τ (SingularityLab.Geometry.vel τ) 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.integral_gA_covDA`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I →
    ∀ {W : ℝ → E},
      SingularityLab.Geometry.SmoothAlong γ W I →
        ∀ {a b : ℝ},
          a ≤ b →
            Set.Icc a b ⊆ I →
              ∫ (t : ℝ) in a..b, S.gA γ (S.covDA γ W) (SingularityLab.Geometry.vel γ) t =
                S.gA γ W (SingularityLab.Geometry.vel γ) b - S.gA γ W (SingularityLab.Geometry.vel γ) a
```

## 模块 `SingularityLab.Geometry.NullNormalPair`（23 项）

#### `SingularityLab.Geometry.LorentzSpacetime.normalJac_rescale`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ}
  {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} {y₀ : F₂},
  y₀ ∈ P.V →
    ∀ (v : F₂),
      Set.EqOn (S.normalJac (P.rescale f hf hpos) y₀ v)
        (fun t =>
          S.normalJac P y₀ v (f y₀ * t) +
            ((fderiv ℝ f y₀) v / f y₀) •
              (t - 0) • SingularityLab.Geometry.vel (S.normalGeod (P.rescale f hf hpos) y₀) t)
        (S.normalDom (P.rescale f hf hpos) y₀)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale_secondFF`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_3}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {f : F₂ → ℝ} {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} (y u v : F₂),
  (P.rescale f hf hpos).secondFF y u v = f y * P.secondFF y u v
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod_rescale_vel`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ}
  {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} {y₀ : F₂},
  y₀ ∈ P.V →
    ∀ {t : ℝ},
      t ∈ S.normalDom (P.rescale f hf hpos) y₀ →
        SingularityLab.Geometry.vel (S.normalGeod (P.rescale f hf hpos) y₀) t =
          f y₀ • SingularityLab.Geometry.vel (S.normalGeod P y₀) (f y₀ * t)
```

#### `SingularityLab.Geometry.LorentzMetric.riem_smul_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : SingularityLab.Geometry.LorentzMetric E) (x u v w : E) (c : ℝ),
  M.riem x u (c • v) (c • w) = (c * c) • M.riem x u v w
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.exists_partner`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_3}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V → ∃ P₂, P₂.V ⊆ P.V ∧ y₀ ∈ P₂.V ∧ P₂.φ = P.φ ∧ ∀ y ∈ P₂.V, ((M.g (P.φ y)) (P.k y)) (P₂.k y) = -1
```

#### `SingularityLab.Geometry.IsLorentzian.future_of_null_pair`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    ∀ {T k l : E}, (b T) T < 0 → (b k) k = 0 → (b l) l = 0 → k ≠ 0 → l ≠ 0 → (b k) l < 0 → (b T) k < 0 → (b T) l < 0
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale_weingarten`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_3}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) {f : F₂ → ℝ} {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} {y : F₂},
  y ∈ P.V → ∀ (u : F₂), (P.rescale f hf hpos).weingarten y u = (fderiv ℝ f y) u • P.k y + f y • P.weingarten y u
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic.comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ},
  S.IsSpacetimeGeodesic γ I → ∀ {c : ℝ}, c ≠ 0 → S.IsSpacetimeGeodesic (fun s => γ (c * s)) ((fun x => c * x) ⁻¹' I)
```

#### `SingularityLab.Geometry.LorentzSpacetime.covDA_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (γ : ℝ → X) (W : ℝ → E) (c t : ℝ),
  S.covDA (fun s => γ (c * s)) (fun s => W (c * s)) t = c • S.covDA γ W (c * t)
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong.comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {I : Set ℝ} {J : ℝ → E},
  S.IsJacobiAlong γ J I → ∀ (c : ℝ), S.IsJacobiAlong (fun s => γ (c * s)) (fun s => J (c * s)) ((fun x => c * x) ⁻¹' I)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₂ : Type u_3}
  [inst_2 : NormedAddCommGroup F₂] [inst_3 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P P_1 : M.NullNormalPatch F₂) (e_P : P = P_1) (f f_1 : F₂ → ℝ) (e_f : f = f_1) (hf : ContDiffOn ℝ (↑⊤) f P.V)
  (hpos : ∀ y ∈ P.V, 0 < f y), P.rescale f hf hpos = P_1.rescale f_1 ⋯ ⋯
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {F₂ : Type u_3}
  [inst_2 : NormedAddCommGroup F₂] [inst_3 : NormedSpace ℝ F₂] {M : SingularityLab.Geometry.LorentzMetric E}
  (P : M.NullNormalPatch F₂) (f : F₂ → ℝ) (hf : ContDiffOn ℝ (↑⊤) f P.V) (hpos : ∀ y ∈ P.V, 0 < f y),
  P.rescale f hf hpos =
    { V := P.V, isOpen_V := ⋯, φ := P.φ, k := fun y => f y • P.k y, smooth_φ := ⋯, smooth_k := ⋯,
      finiteDimensional := ⋯, dim_two := ⋯, immersion := ⋯, mem_U := ⋯, spacelike := ⋯, normal := ⋯, null := ⋯,
      ne_zero := ⋯ }
```

#### `SingularityLab.Geometry.IsLorentzian.null_normal_dichotomy`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {F₂ : Type u_3}
  [inst_3 : NormedAddCommGroup F₂] [inst_4 : NormedSpace ℝ F₂] {b : E →L[ℝ] E →L[ℝ] ℝ},
  SingularityLab.Geometry.IsLorentzian b →
    Module.finrank ℝ E = 4 →
      ∀ [FiniteDimensional ℝ F₂],
        Module.finrank ℝ F₂ = 2 →
          ∀ {D : F₂ →L[ℝ] E},
            Function.Injective ⇑D →
              ∀ {k l : E},
                (b k) k = 0 →
                  (b l) l = 0 →
                    (b k) l = -1 →
                      (∀ (u : F₂), (b k) (D u) = 0) →
                        (∀ (u : F₂), (b l) (D u) = 0) →
                          ∀ {n : E}, (∀ (u : F₂), (b n) (D u) = 0) → (b n) n = 0 → (∃ α, n = α • k) ∨ ∃ β, n = β • l
```

#### `SingularityLab.Geometry.vel_comp_mul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] (γ : ℝ → X) (c t : ℝ),
  SingularityLab.Geometry.vel (fun s => γ (c * s)) t = c • SingularityLab.Geometry.vel γ (c * t)
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.mk.congr_simp`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {M : SingularityLab.Geometry.LorentzMetric E} {F₂ : Type u_3} [inst_2 : NormedAddCommGroup F₂]
  [inst_3 : NormedSpace ℝ F₂] (V V_1 : Set F₂) (e_V : V = V_1) (isOpen_V : IsOpen V) (φ φ_1 : F₂ → E) (e_φ : φ = φ_1)
  (k k_1 : F₂ → E) (e_k : k = k_1) (smooth_φ : ContDiffOn ℝ (↑⊤) φ V) (smooth_k : ContDiffOn ℝ (↑⊤) k V)
  (finiteDimensional : FiniteDimensional ℝ F₂) (dim_two : Module.finrank ℝ F₂ = 2)
  (immersion : ∀ y ∈ V, Function.Injective ⇑(fderiv ℝ φ y)) (mem_U : ∀ y ∈ V, φ y ∈ M.U)
  (spacelike : ∀ y ∈ V, ∀ (u : F₂), u ≠ 0 → 0 < ((M.g (φ y)) ((fderiv ℝ φ y) u)) ((fderiv ℝ φ y) u))
  (normal : ∀ y ∈ V, ∀ (u : F₂), ((M.g (φ y)) (k y)) ((fderiv ℝ φ y) u) = 0)
  (null : ∀ y ∈ V, ((M.g (φ y)) (k y)) (k y) = 0) (ne_zero : ∀ y ∈ V, k y ≠ 0),
  { V := V, isOpen_V := isOpen_V, φ := φ, k := k, smooth_φ := smooth_φ, smooth_k := smooth_k,
      finiteDimensional := finiteDimensional, dim_two := dim_two, immersion := immersion, mem_U := mem_U,
      spacelike := spacelike, normal := normal, null := null, ne_zero := ne_zero } =
    { V := V_1, isOpen_V := ⋯, φ := φ_1, k := k_1, smooth_φ := ⋯, smooth_k := ⋯, finiteDimensional := finiteDimensional,
      dim_two := dim_two, immersion := ⋯, mem_U := ⋯, spacelike := ⋯, normal := ⋯, null := ⋯, ne_zero := ⋯ }
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFutureNullPatch`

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
                {F₂ : Type u_3} →
                  [inst_6 : NormedAddCommGroup F₂] →
                    [inst_7 : NormedSpace ℝ F₂] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} → (S.metric e he).NullNormalPatch F₂ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.geodAt_smul`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (p : X) (v : E) {c : ℝ},
  c ≠ 0 →
    S.geodDom p (c • v) = (fun x => c * x) ⁻¹' S.geodDom p v ∧
      Set.EqOn (S.geodAt p (c • v)) (fun t => S.geodAt p v (c * t)) (S.geodDom p (c • v))
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod_rescale`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ}
  {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y},
  ∀ y₀ ∈ P.V,
    S.normalDom (P.rescale f hf hpos) y₀ = (fun x => f y₀ * x) ⁻¹' S.normalDom P y₀ ∧
      Set.EqOn (S.normalGeod (P.rescale f hf hpos) y₀) (fun t => S.normalGeod P y₀ (f y₀ * t))
        (S.normalDom (P.rescale f hf hpos) y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFutureVec_normalGeod_iff`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {y₀ : F₂},
  y₀ ∈ P.V →
    (S.IsFutureVec (S.normalGeod P y₀ 0) (SingularityLab.Geometry.vel (S.normalGeod P y₀) 0) ↔
      (((S.metric e he).g (P.φ y₀)) (S.timeField e he (P.φ y₀))) (P.k y₀) < 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_future_partner`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂),
  S.IsFutureNullPatch P →
    ∀ {y₀ : F₂},
      y₀ ∈ P.V →
        ∃ P₂,
          P₂.V ⊆ P.V ∧
            y₀ ∈ P₂.V ∧
              P₂.φ = P.φ ∧
                S.IsFutureNullPatch P₂ ∧
                  (∀ y ∈ P₂.V, (((S.metric e he).g (P.φ y)) (P.k y)) (P₂.k y) = -1) ∧
                    ∀ y ∈ P₂.V,
                      ∀ (n : E),
                        (∀ (u : F₂), (((S.metric e he).g (P.φ y)) n) ((fderiv ℝ P.φ y) u) = 0) →
                          (((S.metric e he).g (P.φ y)) n) n = 0 →
                            (((S.metric e he).g (P.φ y)) (S.timeField e he (P.φ y))) n < 0 →
                              (∃ α, 0 < α ∧ n = α • P.k y) ∨ ∃ β, 0 < β ∧ n = β • P₂.k y
```

#### `SingularityLab.Geometry.LorentzMetric.NullNormalPatch.rescale`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {F₂ : Type u_3} →
        [inst_2 : NormedAddCommGroup F₂] →
          [inst_3 : NormedSpace ℝ F₂] →
            {M : SingularityLab.Geometry.LorentzMetric E} →
              (P : M.NullNormalPatch F₂) →
                (f : F₂ → ℝ) → ContDiffOn ℝ (↑⊤) f P.V → (∀ y ∈ P.V, 0 < f y) → M.NullNormalPatch F₂
```

#### `SingularityLab.Geometry.LorentzSpacetime.normalGeod_rescale_eventually`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ}
  {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} {y₀ : F₂},
  y₀ ∈ P.V →
    ∀ {t : ℝ},
      t ∈ S.normalDom (P.rescale f hf hpos) y₀ →
        (fun s => S.normalGeod P y₀ (f y₀ * s)) =ᶠ[nhds t] S.normalGeod (P.rescale f hf hpos) y₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.isNullFocal_rescale`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {F₂ : Type u_3}
  [inst_6 : NormedAddCommGroup F₂] [inst_7 : NormedSpace ℝ F₂] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (P : (S.metric e he).NullNormalPatch F₂) {f : F₂ → ℝ}
  {hf : ContDiffOn ℝ (↑⊤) f P.V} {hpos : ∀ y ∈ P.V, 0 < f y} {y₀ : F₂},
  y₀ ∈ P.V → ∀ {b : ℝ}, S.IsNullFocal (P.rescale f hf hpos) y₀ b ↔ S.IsNullFocal P y₀ (f y₀ * b)
```

## 模块 `SingularityLab.Geometry.HyperFocal`（15 项）

#### `SingularityLab.Geometry.LorentzSpacetime.dataV_surf`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3} [inst_6 : NormedAddCommGroup Fs]
  [inst_7 : NormedSpace ℝ Fs] [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
  {e : OpenPartialHomeomorph X E} {φ N : Fs → E} (y₀ v : Fs),
  SingularityLab.Geometry.LorentzSpacetime.dataV e (SingularityLab.Geometry.LorentzSpacetime.surfData φ N y₀ v) 0 =
    (SingularityLab.Geometry.trD e (chartAt E (↑e.symm (φ y₀))) (↑e.symm (φ y₀))) (N y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfData`

def；公理 [propext, Classical.choice, Quot.sound]

```lean
  {E : Type u_1} →
  {Fs : Type u_3} → [inst : NormedAddCommGroup Fs] → [NormedSpace ℝ Fs] → (Fs → E) → (Fs → E) → Fs → Fs → ℝ → E × E
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFocalAlong_of_isFocal`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (Hs : (S.metric e he).HypersurfacePatch Fs) {γc : ℝ → E}
  {I : Set ℝ} {y₀ : Fs} {b : ℝ},
  SingularityLab.Geometry.LorentzMetric.IsFocal Hs γc I 0 y₀ b → S.IsFocalAlong he Hs y₀ b
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfJac_spec`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {φ N : Fs → E} {V : Set Fs},
  IsOpen V →
    ContDiffOn ℝ (↑⊤) φ V →
      ContDiffOn ℝ (↑⊤) N V →
        (∀ y ∈ V, φ y ∈ e.target) →
          ∀ {y₀ : Fs},
            y₀ ∈ V →
              ∀ (v : Fs),
                S.IsJacobiAlong (S.surfGeod e φ N y₀)
                    (SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e φ N y₀ v)) (S.surfDom e φ N y₀) ∧
                  SingularityLab.Geometry.rep e (S.surfGeod e φ N y₀)
                        (SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e φ N y₀ v)) 0 =
                      (fderiv ℝ φ y₀) v ∧
                    SingularityLab.Geometry.rep e (S.surfGeod e φ N y₀)
                        (S.covDA (S.surfGeod e φ N y₀)
                          (SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e φ N y₀ v)))
                        0 =
                      (fderiv ℝ N y₀) v + (((S.metric e he).Γ (φ y₀)) ((fderiv ℝ φ y₀) v)) (N y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfData.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} {Fs : Type u_3} [inst : NormedAddCommGroup Fs] [inst_1 : NormedSpace ℝ Fs] (φ N : Fs → E) (y₀ v : Fs)
  (s : ℝ), SingularityLab.Geometry.LorentzSpacetime.surfData φ N y₀ v s = (φ (y₀ + s • v), N (y₀ + s • v))
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfGeod_isGeodesic`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {φ N : Fs → E} (y₀ : Fs),
  S.IsSpacetimeGeodesic (S.surfGeod e φ N y₀) (S.surfDom e φ N y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfGeod.eq_1`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3} [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) (e : OpenPartialHomeomorph X E) (φ N : Fs → E) (y₀ : Fs),
  S.surfGeod e φ N y₀ =
    S.geodAt (↑e.symm (φ y₀)) ((SingularityLab.Geometry.trD e (chartAt E (↑e.symm (φ y₀))) (↑e.symm (φ y₀))) (N y₀))
```

#### `SingularityLab.Geometry.LorentzSpacetime.isFocalAlong_iff_variation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (Hs : (S.metric e he).HypersurfacePatch Fs),
  ContDiffOn ℝ (↑⊤) Hs.φ Hs.V →
    ContDiffOn ℝ (↑⊤) Hs.N Hs.V →
      ∀ {y₀ : Fs} {b : ℝ},
        S.IsFocalAlong he Hs y₀ b ↔
          y₀ ∈ Hs.V ∧
            0 < b ∧
              b ∈ S.surfDom e Hs.φ Hs.N y₀ ∧
                ∃ w,
                  (fderiv ℝ Hs.φ y₀) w ≠ 0 ∧
                    SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ w) b = 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfDom`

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
                {Fs : Type u_3} →
                  [inst_6 : T2Space X] →
                    [inst_7 : SecondCountableTopology X] →
                      [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                        SingularityLab.Geometry.LorentzSpacetime E X →
                          OpenPartialHomeomorph X E → (Fs → E) → (Fs → E) → Fs → Set ℝ
```

#### `SingularityLab.Geometry.LorentzSpacetime.dataP_surf`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type u_2}
  [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3} [inst_6 : NormedAddCommGroup Fs]
  [inst_7 : NormedSpace ℝ Fs] [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
  {e : OpenPartialHomeomorph X E} {φ N : Fs → E} (y₀ v : Fs),
  SingularityLab.Geometry.LorentzSpacetime.dataP e (SingularityLab.Geometry.LorentzSpacetime.surfData φ N y₀ v) 0 =
    ↑e.symm (φ y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfGeod_zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E},
  e ∈ atlas E X →
    ∀ {φ N : Fs → E} {y₀ : Fs},
      φ y₀ ∈ e.target →
        0 ∈ S.surfDom e φ N y₀ ∧
          S.surfGeod e φ N y₀ 0 ∈ e.source ∧
            ↑e (S.surfGeod e φ N y₀ 0) = φ y₀ ∧
              SingularityLab.Geometry.rep e (S.surfGeod e φ N y₀) (SingularityLab.Geometry.vel (S.surfGeod e φ N y₀))
                  0 =
                N y₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfGeod`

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
                {Fs : Type u_3} →
                  [inst_6 : T2Space X] →
                    [inst_7 : SecondCountableTopology X] →
                      [inst_8 : Fact (Module.finrank ℝ E = 4)] →
                        SingularityLab.Geometry.LorentzSpacetime E X →
                          OpenPartialHomeomorph X E → (Fs → E) → (Fs → E) → Fs → ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.IsFocalAlong`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [inst_7 : NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                (he : e ∈ atlas E X) → (S.metric e he).HypersurfacePatch Fs → Fs → ℝ → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.surfFam`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            SingularityLab.Geometry.LorentzSpacetime E X →
                              OpenPartialHomeomorph X E → (Fs → E) → (Fs → E) → Fs → Fs → ℝ × ℝ → X
```

#### `SingularityLab.Geometry.LorentzSpacetime.HypersurfacePatch.mem_target`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (Hs : (S.metric e he).HypersurfacePatch Fs) {y : Fs},
  y ∈ Hs.V → Hs.φ y ∈ e.target
```

## 模块 `SingularityLab.Geometry.HyperFocalAlong`（26 项）

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.mem`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E}, S.HyperData Hs y₀ u f → y₀ ∈ Hs.V
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.isFocalAlong_iff_det`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ {b : ℝ},
      b ∈ S.surfDom e Hs.φ Hs.N y₀ →
        0 < b →
          (S.IsFocalAlong he Hs y₀ b ↔
            (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
                  (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) b).det =
              0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.smooth_φ`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E}, S.HyperData Hs y₀ u f → ContDiffOn ℝ (↑⊤) Hs.φ Hs.V
```

#### `SingularityLab.Geometry.LorentzSpacetime.exists_hyperData`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (Hs : (S.metric e he).HypersurfacePatch Fs) {y₀ : Fs},
  y₀ ∈ Hs.V → ContDiffOn ℝ (↑⊤) Hs.φ Hs.V → ContDiffOn ℝ (↑⊤) Hs.N Hs.V → ∃ u f, S.HyperData Hs y₀ u f
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.frame`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f → S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f (S.surfDom e Hs.φ Hs.N y₀)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.focalAlong_of_index_neg`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ {b : ℝ},
      0 < b →
        Set.Icc 0 b ⊆ S.surfDom e Hs.φ Hs.N y₀ →
          ∀ {V : ℝ → E},
            SingularityLab.Geometry.SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) V (S.surfDom e Hs.φ Hs.N y₀) →
              (∀ t ∈ Set.Icc 0 b,
                  S.gA (S.surfGeod e Hs.φ Hs.N y₀) (SingularityLab.Geometry.vel (S.surfGeod e Hs.φ Hs.N y₀)) V t = 0) →
                (∀ t ∈ Set.Icc 0 b,
                    S.gA (S.surfGeod e Hs.φ Hs.N y₀) (SingularityLab.Geometry.vel (S.surfGeod e Hs.φ Hs.N y₀))
                        (S.covDA (S.surfGeod e Hs.φ Hs.N y₀) V) t =
                      0) →
                  ∀ {w : Fs},
                    SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) V 0 = (fderiv ℝ Hs.φ y₀) w →
                      V b = 0 →
                        S.indexA (S.surfGeod e Hs.φ Hs.N y₀) V 0 b - Hs.secondFF y₀ w w < 0 →
                          ∃ t ∈ Set.Ioc 0 b, S.IsFocalAlong he Hs y₀ t
```

#### `SingularityLab.Geometry.LorentzSpacetime.finrank_three_of_patch`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (Hs' : (S.metric e he).HypersurfacePatch Fs),
  Module.finrank ℝ Fs = 3
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.recOn`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [inst_7 : NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {Hs : (S.metric e he).HypersurfacePatch Fs} →
                                    {y₀ : Fs} →
                                      {u : Fin 3 → Fs} →
                                        {f : Fin 3 → ℝ → E} →
                                          {motive : S.HyperData Hs y₀ u f → Sort u} →
                                            (t : S.HyperData Hs y₀ u f) →
                                              ((mem : y₀ ∈ Hs.V) →
                                                  (smooth_φ : ContDiffOn ℝ (↑⊤) Hs.φ Hs.V) →
                                                    (smooth_N : ContDiffOn ℝ (↑⊤) Hs.N Hs.V) →
                                                      (frame :
                                                          S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f
                                                            (S.surfDom e Hs.φ Hs.N y₀)) →
                                                        (init :
                                                            ∀ (j : Fin 3),
                                                              SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀)
                                                                  (f j) 0 =
                                                                (fderiv ℝ Hs.φ y₀) (u j)) →
                                                          (orth :
                                                              ∀ (i j : Fin 3),
                                                                (((S.metric e he).g (Hs.φ y₀))
                                                                      ((fderiv ℝ Hs.φ y₀) (u i)))
                                                                    ((fderiv ℝ Hs.φ y₀) (u j)) =
                                                                  if i = j then 1 else 0) →
                                                            motive ⋯) →
                                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.zero`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    0 ∈ S.surfDom e Hs.φ Hs.N y₀ ∧
      S.surfGeod e Hs.φ Hs.N y₀ 0 ∈ e.source ∧
        ↑e (S.surfGeod e Hs.φ Hs.N y₀ 0) = Hs.φ y₀ ∧
          SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀)
              (SingularityLab.Geometry.vel (S.surfGeod e Hs.φ Hs.N y₀)) 0 =
            Hs.N y₀
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.init_data`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    (∀ (j : Fin 3),
        S.gA (S.surfGeod e Hs.φ Hs.N y₀) (SingularityLab.Geometry.vel (S.surfGeod e Hs.φ Hs.N y₀))
            (SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 =
          0) ∧
      (∀ (j : Fin 3),
          S.gA (S.surfGeod e Hs.φ Hs.N y₀) (SingularityLab.Geometry.vel (S.surfGeod e Hs.φ Hs.N y₀))
              (S.covDA (S.surfGeod e Hs.φ Hs.N y₀)
                (SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))))
              0 =
            0) ∧
        S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
              (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 =
            1 ∧
          (S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
                (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0 =
              Matrix.of fun i j => -Hs.secondFF y₀ (u j) (u i)) ∧
            SingularityLab.MatrixODE.wronskian
                  (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
                    (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0)
                  (S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
                    (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0) =
                0 ∧
              SingularityLab.MatrixODE.theta
                  (S.jacobiMatA (S.surfGeod e Hs.φ Hs.N y₀) f
                    (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0)
                  (S.jacobiMatA' (S.surfGeod e Hs.φ Hs.N y₀) f
                    (fun j => SingularityLab.Geometry.LorentzSpacetime.varField (S.surfFam e Hs.φ Hs.N y₀ (u j))) 0) =
                -∑ j, Hs.secondFF y₀ (u j) (u j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.rec`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [inst_7 : NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {Hs : (S.metric e he).HypersurfacePatch Fs} →
                                    {y₀ : Fs} →
                                      {u : Fin 3 → Fs} →
                                        {f : Fin 3 → ℝ → E} →
                                          {motive : S.HyperData Hs y₀ u f → Sort u} →
                                            ((mem : y₀ ∈ Hs.V) →
                                                (smooth_φ : ContDiffOn ℝ (↑⊤) Hs.φ Hs.V) →
                                                  (smooth_N : ContDiffOn ℝ (↑⊤) Hs.N Hs.V) →
                                                    (frame :
                                                        S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f
                                                          (S.surfDom e Hs.φ Hs.N y₀)) →
                                                      (init :
                                                          ∀ (j : Fin 3),
                                                            SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀)
                                                                (f j) 0 =
                                                              (fderiv ℝ Hs.φ y₀) (u j)) →
                                                        (orth :
                                                            ∀ (i j : Fin 3),
                                                              (((S.metric e he).g (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) (u i)))
                                                                  ((fderiv ℝ Hs.φ y₀) (u j)) =
                                                                if i = j then 1 else 0) →
                                                          motive ⋯) →
                                              (t : S.HyperData Hs y₀ u f) → motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [inst_7 : NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            (S : SingularityLab.Geometry.LorentzSpacetime E X) →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  (S.metric e he).HypersurfacePatch Fs → Fs → (Fin 3 → Fs) → (Fin 3 → ℝ → E) → Prop
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.target`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E}, S.HyperData Hs y₀ u f → ∀ y ∈ Hs.V, Hs.φ y ∈ e.target
```

#### `SingularityLab.Geometry.LorentzSpacetime.hasDerivAt_amplitude_null_along`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {l : ℝ → E} {e J : Fin d → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    Module.finrank ℝ E = d + 1 + 1 →
      d ≠ 0 →
        (∀ (j : Fin d), S.IsJacobiAlong γ (J j) I) →
          ∀ {t₀ : ℝ},
            t₀ ∈ I →
              (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (J j) t₀ = 0) →
                (∀ (j : Fin d), S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ (J j)) t₀ = 0) →
                  (S.jacobiMatA γ e J t₀).det ≠ 0 →
                    SingularityLab.MatrixODE.wronskian (S.jacobiMatA γ e J t₀) (S.jacobiMatA' γ e J t₀) = 0 →
                      ∀ {t : ℝ},
                        t ∈ I →
                          0 < SingularityLab.MatrixODE.detRatio (S.jacobiMatA γ e J) t₀ t →
                            HasDerivAt (SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀)
                                (SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ t *
                                    SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J t) (S.jacobiMatA' γ e J t) /
                                  ↑d)
                                t ∧
                              HasDerivAt
                                (fun s =>
                                  SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ s *
                                      SingularityLab.MatrixODE.theta (S.jacobiMatA γ e J s) (S.jacobiMatA' γ e J s) /
                                    ↑d)
                                (-(S.ricA γ t +
                                        SingularityLab.MatrixODE.frobSq
                                          (SingularityLab.MatrixODE.shear (S.jacobiMatA γ e J t)
                                            (S.jacobiMatA' γ e J t))) *
                                    SingularityLab.MatrixODE.amplitude d (S.jacobiMatA γ e J) t₀ t /
                                  ↑d)
                                t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.casesOn`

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
                {Fs : Type u_3} →
                  [inst_6 : NormedAddCommGroup Fs] →
                    [inst_7 : NormedSpace ℝ Fs] →
                      [inst_8 : T2Space X] →
                        [inst_9 : SecondCountableTopology X] →
                          [inst_10 : Fact (Module.finrank ℝ E = 4)] →
                            {S : SingularityLab.Geometry.LorentzSpacetime E X} →
                              {e : OpenPartialHomeomorph X E} →
                                {he : e ∈ atlas E X} →
                                  {Hs : (S.metric e he).HypersurfacePatch Fs} →
                                    {y₀ : Fs} →
                                      {u : Fin 3 → Fs} →
                                        {f : Fin 3 → ℝ → E} →
                                          {motive : S.HyperData Hs y₀ u f → Sort u} →
                                            (t : S.HyperData Hs y₀ u f) →
                                              ((mem : y₀ ∈ Hs.V) →
                                                  (smooth_φ : ContDiffOn ℝ (↑⊤) Hs.φ Hs.V) →
                                                    (smooth_N : ContDiffOn ℝ (↑⊤) Hs.N Hs.V) →
                                                      (frame :
                                                          S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f
                                                            (S.surfDom e Hs.φ Hs.N y₀)) →
                                                        (init :
                                                            ∀ (j : Fin 3),
                                                              SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀)
                                                                  (f j) 0 =
                                                                (fderiv ℝ Hs.φ y₀) (u j)) →
                                                          (orth :
                                                              ∀ (i j : Fin 3),
                                                                (((S.metric e he).g (Hs.φ y₀))
                                                                      ((fderiv ℝ Hs.φ y₀) (u i)))
                                                                    ((fderiv ℝ Hs.φ y₀) (u j)) =
                                                                  if i = j then 1 else 0) →
                                                            motive ⋯) →
                                                motive t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.gA0`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ (X_1 Y : ℝ → E),
      S.gA (S.surfGeod e Hs.φ Hs.N y₀) X_1 Y 0 =
        (((S.metric e he).g (Hs.φ y₀)) (SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) X_1 0))
          (SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) Y 0)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.focalAlong_of_budget`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ {t₁ κ : ℝ} {a : ℝ → ℝ},
      Set.Icc 0 t₁ ⊆ S.surfDom e Hs.φ Hs.N y₀ →
        ∑ j, Hs.secondFF y₀ (u j) (u j) = 3 * κ →
          ContinuousOn a (Set.Icc 0 t₁) →
            (∀ t ∈ Set.Icc 0 t₁, 0 ≤ a t) →
              (∀ t ∈ Set.Icc 0 t₁, -(3 * a t) ≤ S.ricA (S.surfGeod e Hs.φ Hs.N y₀) t) →
                ∫ (t : ℝ) in 0..t₁, a t < κ →
                  1 ≤ (κ - ∫ (t : ℝ) in 0..t₁, a t) * (t₁ - 0) → ∃ b ∈ Set.Ioc 0 t₁, S.IsFocalAlong he Hs y₀ b
```

#### `SingularityLab.Geometry.LorentzSpacetime.conjugate_of_indexA_neg_null`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {γ : ℝ → X} {l : ℝ → E} {e J : Fin 2 → ℝ → E} {I : Set ℝ},
  S.IsNullFrameAlong γ l e I →
    (∀ (j : Fin 2), S.IsJacobiAlong γ (J j) I) →
      ∀ {a b : ℝ},
        a ≤ b →
          Set.Icc a b ⊆ I →
            (∀ (j : Fin 2), J j a = 0) →
              (∀ (j : Fin 2), S.covDA γ (J j) a = e j a) →
                ∀ {V : ℝ → E},
                  (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) V t = 0) →
                    (∀ t ∈ Set.Icc a b, S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ V) t = 0) →
                      (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t) →
                        (∀ t ∈ Set.Icc a b,
                            ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (S.covDA γ V)) t) →
                          V a = 0 → V b = 0 → S.indexA γ V a b < 0 → ∃ t ∈ Set.Ioc a b, S.IsConjugateAlong γ I a t
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.init`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ (j : Fin 3), SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) (f j) 0 = (fderiv ℝ Hs.φ y₀) (u j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.smooth_N`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E}, S.HyperData Hs y₀ u f → ContDiffOn ℝ (↑⊤) Hs.N Hs.V
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.surface_energy_variation`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ {b : ℝ},
      0 < b →
        Set.Icc 0 b ⊆ S.surfDom e Hs.φ Hs.N y₀ →
          ∀ {V Z : ℝ → E},
            SingularityLab.Geometry.SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) V (S.surfDom e Hs.φ Hs.N y₀) →
              SingularityLab.Geometry.SmoothAlong (S.surfGeod e Hs.φ Hs.N y₀) Z (S.surfDom e Hs.φ Hs.N y₀) →
                ∀ {w : Fs},
                  SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) V 0 = (fderiv ℝ Hs.φ y₀) w →
                    SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) Z 0 =
                        ((fderiv ℝ (fderiv ℝ Hs.φ) y₀) w) w +
                          (((S.metric e he).Γ (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) w)) ((fderiv ℝ Hs.φ y₀) w) →
                      V b = 0 →
                        Z b = 0 →
                          ∃ δ > 0,
                            ∃ E₁,
                              (∀ s ∈ Set.Ioo (-δ) δ,
                                  HasDerivAt
                                    (fun s =>
                                      ∫ (t : ℝ) in 0..b, S.energyV (S.expVar (S.surfGeod e Hs.φ Hs.N y₀) V Z) (s, t))
                                    (E₁ s) s) ∧
                                E₁ 0 = 0 ∧
                                  HasDerivAt E₁ (2 * (S.indexA (S.surfGeod e Hs.φ Hs.N y₀) V 0 b - Hs.secondFF y₀ w w))
                                    0
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.mk`

other；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  y₀ ∈ Hs.V →
    ContDiffOn ℝ (↑⊤) Hs.φ Hs.V →
      ContDiffOn ℝ (↑⊤) Hs.N Hs.V →
        S.IsTimelikeFrameAlong (S.surfGeod e Hs.φ Hs.N y₀) f (S.surfDom e Hs.φ Hs.N y₀) →
          (∀ (j : Fin 3),
              SingularityLab.Geometry.rep e (S.surfGeod e Hs.φ Hs.N y₀) (f j) 0 = (fderiv ℝ Hs.φ y₀) (u j)) →
            (∀ (i j : Fin 3),
                (((S.metric e he).g (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) (u i))) ((fderiv ℝ Hs.φ y₀) (u j)) =
                  if i = j then 1 else 0) →
              S.HyperData Hs y₀ u f
```

#### `SingularityLab.Geometry.LorentzSpacetime.HyperData.orth`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] {S : SingularityLab.Geometry.LorentzSpacetime E X}
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs} {f : Fin 3 → ℝ → E},
  S.HyperData Hs y₀ u f →
    ∀ (i j : Fin 3),
      (((S.metric e he).g (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) (u i))) ((fderiv ℝ Hs.φ y₀) (u j)) = if i = j then 1 else 0
```

#### `SingularityLab.Geometry.LorentzSpacetime.secondFF_sum_hyper`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} (Hs' : (S.metric e he).HypersurfacePatch Fs) (y : Fs)
  (c : Fin 3 → ℝ) (u : Fin 3 → Fs),
  Hs'.secondFF y (∑ j, c j • u j) (∑ j, c j • u j) = ∑ i, ∑ j, c i * c j * Hs'.secondFF y (u i) (u j)
```

#### `SingularityLab.Geometry.LorentzSpacetime.expand_orthonormal_hyper`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] {Fs : Type u_3}
  [inst_6 : NormedAddCommGroup Fs] [inst_7 : NormedSpace ℝ Fs] [inst_8 : T2Space X] [inst_9 : SecondCountableTopology X]
  [inst_10 : Fact (Module.finrank ℝ E = 4)] (S : SingularityLab.Geometry.LorentzSpacetime E X)
  {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {Hs : (S.metric e he).HypersurfacePatch Fs} {y₀ : Fs}
  {u : Fin 3 → Fs},
  (∀ (i j : Fin 3),
      (((S.metric e he).g (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) (u i))) ((fderiv ℝ Hs.φ y₀) (u j)) = if i = j then 1 else 0) →
    ∀ (v : Fs), v = ∑ j, (((S.metric e he).g (Hs.φ y₀)) ((fderiv ℝ Hs.φ y₀) v)) ((fderiv ℝ Hs.φ y₀) (u j)) • u j
```

#### `SingularityLab.Geometry.LorentzSpacetime.index_frame_timelike_local`

theorem；公理 [propext, Classical.choice, Quot.sound]

```lean
  ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E]
  {X : Type u_2} [inst_3 : TopologicalSpace X] [inst_4 : ChartedSpace E X]
  [inst_5 : HasGroupoid X (contDiffGroupoid (↑⊤) (modelWithCornersSelf ℝ E))] [inst_6 : T2Space X]
  [inst_7 : SecondCountableTopology X] [inst_8 : Fact (Module.finrank ℝ E = 4)]
  (S : SingularityLab.Geometry.LorentzSpacetime E X) {d : ℕ} {γ : ℝ → X} {I : Set ℝ} {e : Fin d → ℝ → E},
  S.IsTimelikeFrameAlong γ e I →
    Module.finrank ℝ E = d + 1 →
      ∀ {V : ℝ → E} {t : ℝ},
        t ∈ I →
          S.gA γ (SingularityLab.Geometry.vel γ) V t = 0 →
            S.gA γ (SingularityLab.Geometry.vel γ) (S.covDA γ V) t = 0 →
              DifferentiableAt ℝ (SingularityLab.Geometry.rep (chartAt E (γ t)) γ V) t →
                ContinuousAt (SingularityLab.Geometry.rep (chartAt E (γ t)) γ (S.covDA γ V)) t →
                  ContinuousAt (S.tidalA γ e) t ∧
                    SingularityLab.MatrixODE.HasVDerivAt (S.compsA γ e V) (S.compsA γ e (S.covDA γ V) t) t ∧
                      ContinuousAt (S.compsA γ e (S.covDA γ V)) t ∧
                        S.indexIntegrandA γ V t =
                          SingularityLab.MatrixODE.indexIntegrand (S.tidalA γ e t) (S.compsA γ e V t)
                            (S.compsA γ e (S.covDA γ V) t)
```

审计结论行：`SG-AUDIT PASS: 1582 constants checked (1157 public listed); every axiom closure ⊆ [propext,`
