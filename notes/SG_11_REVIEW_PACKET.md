# SG-11 复核包：真实标量微分、势能应力、协变 Hessian/KG 与原三触发 HP 桥

日期：2026-10-31。基线 D=`dcfef30f6dcd3c97a66546a68311d61192ef40a0`（SG-10 交付，run `sg10_run2` 原样保留）。
本文件随文档冻结点 N 一起冻结；V/D 的实际哈希见外层 receipt 与本包 `review/SG11_IDENTITY_CHECKS.txt`。

## 1. 合同映射

| 合同 | 实现 | 关键验证点 |
|---|---|---|
| §1 真实 φ 与 dφ | `ScalarField`：全域 `X → ℝ`，每个图代表 `F_e = φ ∘ e.symm` 在 `e.target` 上 `C∞`；`dform e = fderiv ℝ F_e` | `dform_compat` 在 `(transition e e').source` 上给出 `ω_e = ω_{e'} ∘ Dτ`，因此 `covector : CovectorField` 的 `compat` 字段由真实导数**导出**，不是输入的自由 ω |
| §1 链式法则 | `ScalarField.deriv_comp`、`LorentzSpacetime.scalarDeriv_geodesic` | 前者用 `eventually_mem_source` + `e.left_inv` 把 `φ∘γ` 局部等同于 `F_e ∘ (e∘γ)`，再用 `HasFDerivAt.comp_hasDerivAt`；后者在 `univ` 上对任意 space-time 测地线给出 `(φ∘G)′ = dφ(vel)` |
| §1 含势应力 | `potentialStressOf G ω u = ω⊗ω − (n_g ω/2 + u)·G`，`n_g ω = formTrace G (rankOne ω) = ω(G⁻¹ω)`（实际 `G.inverse`） | `potentialStressOf_pullForm`：同时拉回 `G` 与 `ω` 时 `n` 不变（`formTrace_pullForm`），应力按 pullback 变换；`traceG_potentialStress = −n − 4u`；`traceReversed_potentialStress = ω⊗ω + u G` |
| §1 图外延拓合法性 | `scalarStressT e he y = if y ∈ U then 物理公式 else 0` | `StressTensorField.symm` 要求全 `E` 对称，而 `LorentzMetric` 只在 `U` 上保证 `g` 对称；故域内用物理公式、域外用 `0`（两侧都平凡对称）。`compat` 只用 `hy.1 : y ∈ (transition e e').source ⊆ U` 与 `map_source`，因此只需域内情形。**所有 EFE 与平均只量化 `y ∈ U`**，旧结构与旧字段未改 |
| §1 trace / trace reversal / EFE | `ScalarEinsteinEquation φ U κ Λ := S.EinsteinEquation (S.scalarStress φ U) κ Λ` | 直接复用 SG-10 的完整 EFE 与 `ricci_eq_traceReversed`，**不另立目标 Ricci 恒等式**；`traceT_scalarStress`、`scalarStress_traceReversed` 是定理而非定义 |
| §2 收缩与 NCC | `ricci_eq_scalar`、`ricci_eq_scalar_null`、`scalar_null_ricci_nonneg`、`scalar_nullRicciConvergence` | 由完整 EFE 取迹反转得 `Ric(v,w)=κ(dφ v)(dφ w)+(κU(φ)+Λ)g(v,w)`；类光 `g(k,k)=0` 消去势与 Λ，`κ≥0` 给出 `Ric(k,k)=κ(dφ k)²≥0` |
| §2 标量类时平均 | `scalarTimelikeIntegrand φ U κ Λ G t = κ((φ∘G)′(t)² − U(φ(G t))) − Λ`；`ScalarTimelikePlateauAverage` | 定义中无 `Ric`、无自由 ω（审计 `SG-DEP` 逐常量检查 `ricciNames` 不出现）；`ricA_eq_scalarTimelikeIntegrand` 与 `scalarTimelike_iff_timelikePlateau` 证其与原 `TimelikePlateauAverage` 等价，**不要求 `U ≤ 0`、不丢 Λ** |
| §2 最小主根 | `hawking_penrose_scalar(_dual)(_witness)` | 前提：`0 ≤ κ`、标量 EFE、chronology、标量类时平均、`CausalGeneric`、原 `HPTrappingCondition(_Dual)`。类光输入是**已证**的 `scalar_nullRicciConvergence`，经既有 `NullRicciConvergence → NullHalfLinePlateauAverage` 桥进 SG-06。**KG 不在前提中**（审计断言最小根不达 `KleinGordon`/`EinsteinKGSystem`/`boxChart`/`hessChart`） |
| §2 第二路线（κ>0） | `hawking_penrose_scalar_matter(_dual)(_witness)` | 实际调用 SG-10 `hawking_penrose_matterBudget`；它需要的两条物质平均由 `nullMatterPlateauAverage_scalarStress`（类光 flux = `(dφ k)²`，方非负）与 `TimelikeMatterPlateauAverage_scalarStress`（`timelikeMatterIntegrand_scalarStress` 把物质积分核化为标量核）**证明**，不是新假设字段；触发是 SG-10 的 `HPMatterBudgetTrappingCondition` |
| §2 点态充分条件 | `scalar_ricci_nonneg_of_potential_bound` | `κ≥0` 且逐点 `κU(φ)+Λ ≤ 0` ⇒ 所有因果向量 `Ric≥0`。明确标注为**更强的点态特例**，不替代平均版本、不称新严格反例 |
| §3 Hessian | `LorentzMetric.hessForm F y = D²F(y) − DF(y)∘Γ(y)`，`D²F = fderiv ℝ (fderiv ℝ F)` | 真实二阶导与真实 `Γ`；`hessForm_symm` 用 `ContDiffAt.isSymmSndFDerivAt` + `Γ_symm`；`fderiv_fderiv_comp` 是真实二阶链式法则（`clm_comp`） |
| §3 图变换律 | `hessChart_transition` | 由 `fderiv_fderiv_comp` 与 `Γ_pullback_apply` 消去 `D²τ` 项，得 `Hess_e(y)(v,w) = Hess_{e'}(τy)(Dτ v, Dτ w)` |
| §3 box / KG | `boxChart = tr_g Hess`，`boxChart_transition`、`box`、`KleinGordon`、`EinsteinKGSystem` | box 的图无关性由 `formTrace_pullForm` 得到；KG 为显式假设；`EinsteinKGSystem.scalarEinstein` 单独给出 EFE 半边，HP 只消费它 |
| §4 控制 1（q=2） | `phiU`（φ=u）、`UZero`、`phiU_scalarStress_chart/eq_qTwoT`、`phiU_scalarEFE`、`phiU_hessChart_zero`、`phiU_KG`、`phiU_EinsteinKG`、`phiU_deriv_gamN`、`phiU_flux_eq_one`、`phiU_ricA_eq_two`、`phiU_control_scope` | `dφ = proj 0` 为真实 `fderiv`；`n = du(g⁻¹du) = 0`（`qTwo_traceG_du`）；`T = du⊗du = qTwoT` 逐图相等；完整 EFE 由 `qTwo_EFE` 转来；`Γᵘ = 0`（`Γ_apply_zero`）使 Hess 与 box 为 0，KG 成立；`(φ∘γN)′=1`、flux 1、`Ric=2`；保持 γN 全 ℝ 最大、`¬CausalGeneric`，不称光锥整体触发或不完备 |
| §4 控制 2（Minkowski） | `phiZero`（φ≡0）、`UMinusOne`、`phiZero_scalarStress_chart/eq_minkowskiT`、`phiZero_scalarEFE`、`phiZero_box_zero`、`phiZero_KG`、`phiZero_EinsteinKG`、`phiZero_timelike_kernel` | `dφ=0`、`n=0`、`T=g`；完整 EFE 由 `minkowski_EFE_gT` 转来；`U′=0` 与 `box 0=0` 使 KG 成立；单位类时核 `1·(0−(−1))−1 = 0`，同时核验势与 Λ 的符号；明确为代数模型，不主张物质能量条件 |
| §4 负控制 | `phiZero_scalarStress_chart_UPlusOne`、`phiZero_UPlusOne_EFE_fails` | `U≡+1` 时 `T=−η`，完整 EFE 在真实向量 `e₀`（`g(e₀,e₀)=−1`）上推出 `−1=+1`。使用真实度规、真实 Ricci、真实 `T` 与真实参数，不是裸数值 `1≠−1` |

## 2. 依赖分层（审计实际输出见 `logs/<tag>/audit.log` 的 `SG-DEP` 行）

- **tier A**（`ScalarDifferential`、`ScalarStress`、`ScalarConvergence`）：不达点态 `RicciConvergence` /
  `TimelikeRicciConvergence` / `ricciConvergence_iff_timelike`，也不达点态⇒平均的捷径；
  它们合法地到达真实 `fderiv`、实际度规逆、完整 EFE 与 Ricci 张量。
- **tier H**（`ScalarHessian`）：同上受限；只加真实 `Γ`、二阶导与度规迹。
- **tier C**（`ScalarHP`、`ScalarControls`）：允许到达点态桥（标量 NCC 是**已证**结论，经既有半线桥入 SG-06）。
- 结构断言：`dform` 必须达 `fderiv`；`scalarStressChart` 必须达实际 `inverse`；
  标量平均、`scalarTimelikeIntegrand`、`dform`、`covector`、`scalarStressT` 不达任何 Ricci 常量；
  最小根不达 `KleinGordon`、`EinsteinKGSystem`、`boxChart`、`hessChart`。
- 正对照（39 条，逐条断言真实依赖）覆盖：dφ→`fderiv`、Hess→`Γ`、box→`traceG`、
  收缩→完整 EFE、标量根→SG-06 半线根、第二路线→SG-10 matter 根、q2→`Γ_apply_zero`/`qTwo_EFE`、
  Minkowski→`minkowski_EFE_gT`、负控制→`phiZero_scalarStress_chart_UPlusOne`。

## 3. 证据边界（如实）

1. **KG 不是最小 HP 桥的必要输入**：`hawking_penrose_scalar` 的类型与证明都不含 `KleinGordon`（审计逐常量断言）。
   `EinsteinKGSystem` 只用于控制例与单列动力学；不声称从 EFE 推出 KG，不在 `dφ=0` 处除梯度。
2. **未解新 PDE**：没有构造任何新的局部/全局解；`q=2` 与 Minkowski 是既有控制的标量化，只新增 KG 与负控制的检验。
3. **完整前提包严格性未闭**：层 2b（一般时空同时满足平均条件与 genericity）与层 3 仍开放；
   标量平均与 SG-09/10 触发之间的强弱不作新断言。
4. **全 ℝ 量词可能空泛**：标量类时平均在所有 `ℝ` 上量化，若时空没有完整类时测地线则自动成立；本轮不据此宣称时空严格性。
5. **`C²`/`C³` 与一般守恒/Bianchi**：未做；`LorentzMetric` 只要求 `C∞` 度规，与 HP(1970) 的 `C²` 前提之间没有形式化桥。
6. **域外延拓**：`scalarStress` 在图表域外取 `0` 是包装所需（旧结构的对称字段不限域），物理内容只在域内使用；这一点在类型层面可见，不与“标量应力处处等于物理公式”混淆。
7. **文献新颖性**：未判断。设计从当前源码与代数推导得出。
