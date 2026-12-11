# SG-03 审阅包（因果曲线、依赖域与视界、强因果、拟极限与极大线、抽象 Hawking–Penrose 主定理）

> 2026-10-29/30 SG-04 期间按 SG-03 静态复核意见更正（不改已证代码）：Minguzzi 2019 文献标签改为公开 v4 编号 2.247/2.257/2.259；
> 1706.08426 作者表去除误列的 Vickers；C² 精度改记为独立未闭项（不是“均属 SG-04”）。

日期：2026-10-29（Asia/Shanghai）。分支 `singularity-lab`（本地 Git，无 remote，未 push）。
任务书与契约（只读）：`/home/disk/lean-work/SingularityLab-SG02C-Review-and-SG03-20261029/`
（`START_CC_PROMPT.txt`、`SG_03_CC.md`、`SG03_MATH_CONTRACT.md`、`REVIEW_AND_NEXT.md`、`SOURCE_MAP_SG03.md`、`CHECKS.json`）。
起点：验证源码 `4b53cbb`、交付 head `0879ba0`，两者保留，未回退、未覆盖。环境沿用：Lean v4.33.1、Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`，未升级、未 `lake update`、未清缓存、未重建 Mathlib。

| checkpoint | commit | 子块 |
|---|---|---|
| 03A | `b880ef3` | 分段 C¹ 曲线类与 `≪`/`≤`；时间反演 `rev`；`≪` 开放与长度下半连续；SG-02 比较曲线的 C¹ 加强版（原陈述不变、改为推论）；IFT 一致正规邻域与 Gauss 引理；局部因果比较；push-up；I/J/E |
| 03B | `a717976` | 测地线因果型恒定；强因果（因果曲线表述）；`CausLen`；局部比较的等号情形与严格转角；HP (2.11) |
| 03C（部分） | `c10c71b` | HP (2.10)：chronology + 类光最大测地线共轭 ⇒ 处处强因果 |
| 03C/03D | `9f09f45` | 过去不可延拓曲线、非禁闭、跟随曲线、拟极限、∂J⁺ 过去生成曲线、D⁺/D̃⁺/H⁺、trapped set ⇒ 因果断连；近极大族、长度上半连续、极限极大测地线、无因果断连；**抽象 HP 主定理** |
| 03C 补 | `fdedf2d` | HP (2.12) 及过去版本（`int D⁺(E⁺(Z))` 内未来不可延拓类时曲线）；`exists_escaping_seq` 抽出 |
| 审阅处置 | 见 `git log` | `GeodesicInext`（最大测地线无端点）、`hawking_penrose_inext`、(2.11) diamond 形式、docstring 更正、lint 清理 |

其后为审计、审阅处置、文档与交付提交（见 `git log` 与 `review/SG03_GIT_LOG.txt`）。本轮不对 Prove2Me 平台 Submit/Confirm，
不建 Proposal，不 push，不上传。

## 0. 结论先行

**已有抽象 HP 实际时空定理。** `SingularityLab.Geometry.LorentzSpacetime.hawking_penrose`
（`SingularityLab/Geometry/HawkingPenrose.lean`）：

```lean
theorem hawking_penrose (hchr : S.IsChronological) (hconj : S.AllCausalGeodesicsConjugate)
    {Z : Set X} (hZ : S.IsFutureTrapped Z ∨ S.IsPastTrapped Z) : False
```

对项目既有的实际时空 `S : LorentzSpacetime E X`（四维、Hausdorff、第二可数、时间定向、光滑度规与实际 Levi-Civita 联络）：
chronology（无闭类时曲线）、每条最大延拓的非平凡因果测地线（`IsMaximalSpacetimeGeodesic`，速度处处为非零未来因果向量）
具有一对 `IsConjugateAlong` 共轭点、存在未来或过去 trapped set（**非空、achronal、闭**、`E^±(Z)` 紧）三者不能同时成立。
HP 原文条件 (2) 的字面形式（“不可延拓” = 作为曲线无端点，p. 533）为 `AllInextCausalGeodesicsConjugate`，对应定理
`hawking_penrose_inext`；二者由新证的桥 `IsMaximalSpacetimeGeodesic.no_future_end`/`no_past_end`（非零速度的最大时空测地线
无端点，`GeodesicInext`）连接（审阅 F1 的处置）。
不假设全局双曲、全局 Cauchy 面、所有 diamond 紧、因果测地完备、Ricci 条件或 genericity。
公理闭包为 `[propext, Classical.choice, Quot.sound]`；无 sorry/admit/axiom/native_decide/unsafe（§8）。

**证明路线（与原文不同之处，诚实说明）。** 原文 545–546 页的后半链“(2.12) 曲线 γ → 过去 trapped 集 `T = E⁺(S) ∩ J̄⁻(γ)`
→ 第二次 (2.12) → (2.7) 紧 diamond → 极大测地段 → 极限”被 Minguzzi（*Causality theory for closed cone structures with
applications*, Rev. Math. Phys. 31 (2019)，arXiv:1709.06494v4，Lemma 2.247、Theorem 2.257、Theorem 2.259）的**因果断连**链替代，
契约 §6 允许“采用已全部证明的等价因果证明”。替代链的每一环都在 Lean 中证明（§2）。此外原文 (2.10)、(2.11)、(2.12)
（含过去版本）也作为独立定理证明；原文 (2.7)、edge、视界生成线的类光测地性与“边界生成线无内共轭”**未陈述**，
因为所选路线不需要（§3 逐项）。

本轮不含：三分支推论、能量/一般性条件推出全线聚焦、trapped surface ⇒ trapped set（属 SG-04）；原文 C² 正则性精度是**独立未闭项**，不并入 SG-04、也不作为 SG-04 启动前提（2026-10-29 SG-03 复核后更正）。

## 1. 主定理的证明链（Lean 名）

0. （字面版）`hawking_penrose_inext` 经 `AllInextCausalGeodesicsConjugate.allCausal`（最大测地线无端点）化为下列链。
1. `stronglyCausal_of_HP`：chronology + 条件 (2)（限于类光）⇒ 处处强因果（即 `stronglyCausal_of_null_conj`，HP (2.10)）。
2. `causallyDisconnected_of_trapped`（`CauchyHorizon`）：强因果 + 未来 trapped `Z` ⇒ 存在离开每个紧集的序列 `p n ≪ q n`，
   使每条从 `p n` 到 `q n` 的因果曲线都经过紧集 `E⁺(Z)`。构成：
   - `HPlus_eq_empty_of_isCompact`：紧的 `H⁺(E⁺(Z))` 必空（强因果邻域的有限覆盖 + 有限次重入链 + 鸽笼，Minguzzi Lemma 2.247
     的有限版；用到 `exists_good_ray`、`not_mem_closure_DPlusT`、`mem_DPlusT_of_chron`）；
   - `not_isCompact_closure_DPlusT`：`closure D̃⁺(E⁺(Z))` 非紧（否则 `H⁺` 紧非空，或 `H⁺ = ∅` 时有限覆盖给出闭类时链）；
   - `mem_DPlus_of_chron`（两种依赖域的**对应**）：`y ∈ I⁺(Z)`、`y ≪ d ∈ D̃⁺(E⁺(Z))` ⇒ 每条以 `y` 为终点的过去不可延拓
     **因果**曲线都遇到 `E⁺(Z)`（用 ∂J⁺ 的过去生成曲线 `exists_generator` 与跟随曲线 `exists_following`）；
   - `exists_escaping_seq`：上述两条给出 `I⁺(Z) ∩ I⁻(D̃⁺)` 中离开紧集的点列；`E⁺(Z)` 的有限覆盖与有限条过去不可延拓类时
     曲线给出 `p n`；achronality 给出“必经 `E⁺(Z)`”。
3. `no_causal_disconnection`（`CausalLine`）：强因果 + 条件 (2) ⇒ 不存在这样的断连。构成：
   - 近极大族：紧穷竭 `C n` 内连接 `p n, q n` 的因果曲线长度有界（`exists_bound_CLIn`，用 (2.11) 的 `CausalCover` 链）；
     取长度 `> sup − 1/(n+1)` 的曲线 `c n`，各经过 `K`；
   - 拟极限（`quasiLimit`，超滤子 `hyperfilter ℕ`）在两个时间方向给出无极限的顶点链 `Chain`，链段为真实测地线段 `GSeg`；
   - **长度上半连续**（拟极限形式）：`Chain.len`/`Chain.bound` 即 `limsup L(c n|[t_k,t_j]) ≤ Σ ℓ`（局部比较 + `radRho` 连续）；
   - `not_TL_of_nearMax`：近极大性 + 带像控制的长度下半连续（`chron_open_len_in`）⇒ 顶点之间无更长类时曲线；
   - `corner_TL` + 上条 ⇒ 顶点处速度正比；`Chain.toGeodesic`：链段全部是同一条**最大**时空测地线 `G`（`geodAt`，
     类时时单位速度）的仿射重参数，且顶点参数在 `G` 的最大定义域两端共尾（无极限 ⇒ 覆盖全域）；
   - 条件 (2) 给出 `G` 上的共轭对；`exists_longer_curve_of_conjugate`（类时）或 `chron_of_conjugate_null`（类光，长度 0）
     给出两顶点间的更长类时曲线，与上一条矛盾。**没有使用“共轭点连续变化”**，稳定性由长度下半连续 + 近极大性承担。
4. 过去 trapped：对时间反演时空 `S.rev` 取断连，再反转曲线方向，同样由第 3 步排除。

## 2. 契约逐项对照（SG03_MATH_CONTRACT.md）

| 条目 | 状态 | 证据 |
|---|---|---|
| §1 曲线类：有限分段 C¹ | 已证 | `CausalCurve`（`PW`、`IsPiece`、`IsTimelikeCurve`、`IsCausalCurve`、`Chron`、`Caus`、`properTime`） |
| §1 极限过程的曲线类 | 等效紧性路线 | 不建 Lipschitz/AC 类；用拟极限（顶点在紧图球面上取超滤子极限、段为局部径向测地线，`QuasiLimit`），不对光滑曲线极限作正则性假设，也不用 `deriv` 默认值 |
| §1 C¹ 加强版 `exists_longer_pw`/`not_maximal_of_conjugate`/`exists_timelike_pw_null`/`timelike_of_conjugate_null` | 已证 | `*_c1`（`NonMaximal`、`ConjugateNonMax`、`NullNonMax`），原定理陈述不变、改为推论 |
| §1 类光内共轭 ⇒ 端点类时相关；类时内共轭破坏极大性；端点缓冲保留 | 已证 | `chron_of_conjugate_null`、`exists_longer_curve_of_conjugate`（`CausalBridge`） |
| §2 正常邻域、局部极大性（实际时空实例化，非结构字段） | 已证 | `exists_UNData`、`gauss`、`local_causal_piece`、`local_corner(_strict)`、`exists_lcChart` |
| §3.1 曲线拓扑/辅助度量 | 已证（工具） | 辅助度量取自 Mathlib 度量化定理（`metrizableSpaceMetric`，只在证明内部；陈述无度量）；`exists_uniform_charts` |
| §3.1 三种概念区分与所需桥 | 已证 | 曲线无端点：`NoPastEnd`/`IsPastInextCausal`/`IsFutureInextTimelike`/`NoFutureEndIn`/`NoPastEndIn`；最大仿射延拓：`IsMaximalSpacetimeGeodesic`；完整性未用。桥：**最大测地线（非零速度）⇒ 无未来/过去端点**（`no_future_end`、`no_past_end`）；拟极限链无极限 ⇒ 覆盖最大测地线全域（`Chain.toGeodesic` 共尾性）；时间反演对应（`isFutureInextTimelike_of_rev` 等）。反向（无端点的测地线必为最大）未证也未用 |
| §3.1 极限生成线非平凡、方向正确、不可延拓（不由全实轴定义获得） | 已证 | 拟极限顶点相异、在 `Rel` 中、无极限（`quasiLimit`）；`exists_generator` 的过去生成曲线由此不可延拓 |
| §3.2 固有时与 SG-02 `properTime` 一致 | 已证 | 同一 `properTime` |
| §3.2 长度上半连续 | 等价形式已证 | `Chain.len`、`Chain.bound`（`limsup L(c n) ≤ L(极限折测地线)`），`not_TL_of_nearMax` |
| §3.2 (2.11) | 已证 | `exists_maximal_geodesic`（紧 `K` 含所有 `p→q` 因果曲线、`K` 上强因果；对所有因果曲线极大）与 diamond 形式 `exists_maximal_geodesic_diamond`（`J⁺(p) ∩ J⁻(q)` 紧、其上强因果）；上确界有界性已证 |
| §4 D±、H± | 已证（定义+所需性质） | HP 的类时版 `DPlusT`、因果版 `DPlus`、`HPlus`、`DMinusT`；对应 `DPlus_subset_DPlusT`、`mem_DPlus_of_chron`、`subset_interior_DPlus`。`DPlusT` 只检验分段 C¹ 类时曲线（HP 允许 C⁰，等价未形式化；`DPlusT` 不出现在主定理中） |
| §4 edge | 未定义 | 所选路线不需要 |
| §4 视界/边界生成线 | 部分 | `exists_generator`：`z ∈ closure J⁺(A) \ J⁺(A)`（`A` 闭）⇒ 以 `z` 为终点、含于 `closure J⁺(A)` 的过去不可延拓因果曲线（仅弱意义的“生成曲线”）。**未证明其为类光测地线**；HP (2.5)/(2.6) 的类光生成线与 `H⁺` 的生成线未构造 |
| §4 (2.7) | 未陈述 | 所选路线不需要紧 diamond |
| §4 (2.9) 边界生成线无内共轭 | 未陈述 | 所选路线不需要 |
| §4 FutureTrapped 含非空、achronal、闭、`IsCompact (E⁺)` | 已证（定义） | `IsFutureTrapped`、`IsPastTrapped` |
| §4 (2.12) 及过去版 | 已证（强因果假设在全时空，强于原文“在 `closure J⁺[S]` 上”） | `exists_futureInext_interior_DPlus`、`hp_2_12`（HP 类时 D⁺）、`hp_2_12_past`（`FutureTrappedCurve`） |
| §5 (2.10) | 已证 | `stronglyCausal_of_null_conj`（J̄ 沿类光最大测地线传播 + 共轭 ⇒ 类时相关，`ChronStrong`）；强因果不是外部输入。`StronglyCausalAt` 是因果曲线表述（GGKSV 附录），与 HE/HP 的因果凸邻域表述的等价标准但未形式化 |
| §6 主定理组装 | 已证 | `hawking_penrose`、`hawking_penrose_inext`（HP 字面条件 (2)）；等价因果路线见 §1 |
| §6 稳定性不偷渡 | 满足 | 无“共轭点连续变化”；用长度下半连续（像控制）+ 近极大族；未断言非零因果向量集紧 |
| §6 不停在“存在极大线”的未实现假设 | 满足 | 极限线由拟极限构造并证明为最大测地线 |

## 3. 定义字典

| Lean | 数学含义 |
|---|---|
| `TCone x v` / `CCone x v` | `g(v,v) < 0` 且未来 / `v ≠ 0`、`g(v,v) ≤ 0` 且未来（首选图） |
| `IsTimelikeCurve c a b` / `IsCausalCurve c a b` | `[a,b]` 上有限段 C¹ 未来类时/因果曲线（`a < b`） |
| `Chron x y` / `Caus x y` | `x ≪ y` / `x = y` 或存在因果曲线 |
| `IFut`/`IPast`/`JFut`/`JPast`/`EFut`/`EPast` | `I^±[A]`、`J^±[A]`、`E^± = J^± \ I^±` |
| `StronglyCausalAt p` | 每个邻域 `U ∋ p` 含邻域 `V`，端点在 `V` 的因果曲线整条在 `U` 内 |
| `PastRay K c`、`NoPastEnd c` | 每个 `[a,0]` 上分段 `K`；`¬ ∃ p, c t → p (t → −∞)` |
| `IsPastInextCausal`/`IsPastInextTimelike` | 以 `c 0` 为终点的过去不可延拓因果/类时曲线 |
| `IsFutureInextTimelike γ` | 每个 `[0,b]` 上类时且 `t → +∞` 无端点 |
| `DPlusT B`（HP (2.2)） | 每条以 `x` 为终点的过去不可延拓**类时**曲线遇到 `B` |
| `DPlus B` | 同上，因果曲线 |
| `HPlus B` | `closure D̃⁺(B) \ I⁻(D̃⁺(B))` |
| `DMinusT B` | `S.rev.DPlusT B`（每条以 `x` 为起点的未来不可延拓类时曲线遇到 `B`） |
| `IsFutureTrapped Z` | `Z` 非空、achronal、闭，`E⁺(Z)` 紧 |
| `AllCausalGeodesicsConjugate` | 每条最大时空测地线、速度处处为非零未来因果向量者，有 `t₀ < t₁` 使 `IsConjugateAlong` |
| `NoFutureEndIn G D` / `NoPastEndIn G D` | `G t` 在 `t → sup D`（`inf D`，在 `D` 内）时无极限 |
| `AllInextCausalGeodesicsConjugate` | HP 字面条件 (2)：每条无未来、无过去端点的非平凡因果测地线有共轭对 |
| `TL x y ℓ` | 存在 `x → y` 类时曲线，固有时 `> ℓ` |
| `CLIn C x y ℓ` | `C` 内 `x → y` 因果曲线固有时 `ℓ`（或 `x = y`、`ℓ = 0`） |
| `GSeg u v ℓ` / `Chain` | `[0,1]` 上未来因果测地线段 / 拟极限顶点链及其逼近数据 |

`AllCausalGeodesicsConjugate` 只对未来定向的最大测地线要求共轭对；过去定向者由参数反向得到，假设因而不强于原文。

## 4. 来源与读回

- HP 1970：项目内 `sources/HawkingPenrose1970.pdf`（SHA-256 `7ffe5e57…b02f`），印刷页 533–538、545–546（定义、(2.1)–(2.12)、主定理证明）。
- Graf–Grant–Kunzinger–Steinbauer（作者不含 Vickers；此前简称误列，2026-10-29 更正）, *The Hawking–Penrose singularity theorem for C^{1,1}-Lorentzian metrics*, CMP 360 (2018) 1009–1042,
  arXiv:1706.08426（公开 LaTeX 源，只读于 `/tmp/sg03src/`；`main.tex` SHA-256 `cd9c7cea…5f77`）：第 7 节与附录
  （prop:4、prop:10、lem:12、lem:15、helem、cor:22、lem:19、lem:28）。用于核对 HP 链与 trapped set 约定。
- Minguzzi, *Causality theory for closed cone structures with applications*, arXiv:1709.06494（公开源，只读于 `/tmp/sg03src3/`；
  `procaurmp.tex` SHA-256 `ec7a6b7b…e3d6`）：公开 v4 编号 Lemma 2.247（TeX 标签 bqx；紧 `H⁺(Ē⁺)` 与强因果矛盾）、Theorem 2.257（标签 hws；因果断连 ⇒ 极大线）、
  Theorem 2.259（标签 bae；trapped set ⇒ 因果断连）；不要与该文 Theorem 2.255 的不同假设混淆。本项目采用其结构；Theorem 2.257 中的极限曲线定理由拟极限替代，紧随 Lemma 2.247 的推论（TeX 标签 vkj，公开编号未核对）的流映射论证由
  `not_isCompact_closure_DPlusT` + 对应引理替代。
- Senovilla, *Singularity theorems and their consequences*（arXiv:1801.04912，PDF 只读于 `/tmp/sg03src2/`）Lemma 2.7(iv)：仅参考。
只读取公开 arXiv 资料；未读账户凭据、未调用账户 API。书本（HE、O'Neill、Kriele）原页未取得，不宣称逐字校勘。

## 5. 审阅

一次集中只读审阅：本地只读子代理（Codex 外传 exec 按指令不重试）。简报 `review/sg03/BRIEF.md`，记录与处置
`review/sg03/LOCAL_REVIEW_RECORD.md`。结论：无阻断项；F1（important，最大测地线与“无端点”的桥）以 Lean 证明处置
（`GeodesicInext`、`hawking_penrose_inext`）；F2–F10（minor）按记录处置。

## 6. 验证运行

`logs/sg03_run1/`（`scripts/sg03_verify.sh sg03_run1`，HEAD `e0c1cc0`，`RUN VERDICT: PASS`）：增量构建 exit 0；闭包 70 个模块
逐文件 elaboration 全部 exit 0 且无 error/warning；全库审计 `SG-AUDIT PASS: 2366 constants checked (1780 public listed)`，
60 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`；autoImplicit 负对照 exit 1（期望 1）；
注释感知禁项扫描 73 个文件 0 发现；运行前后 79 项源码哈希一致。详见 `DELIVERY_README_SG03.md`。
`review/SG03_IDENTITY_CHECKS.txt`：配置与 SG-01/SG-02 审计文件未变；两次审计共有的 1154 个公开常量打印类型全部相同
（含 SG-02 的 `exists_longer_pw`、`not_maximal_of_conjugate`、`exists_timelike_pw_null`、`timelike_of_conjugate_null`）。

## 7. 不宣称

- HP (2.7)、(2.9)、edge、视界生成线为类光测地线、边界生成线无内共轭（未陈述，非本路线所需）；
- Lipschitz/AC 曲线类与一般极限曲线定理（用拟极限替代）；一般 C¹ 重参数（只证仿射）；C⁰ 曲线版 `D⁺` 的等价；
  强因果两种表述的等价；`(2.12)` 在原文较弱强因果假设下的版本；
- 三分支、能量/一般性聚焦、trapped surface ⇒ trapped set（SG-04）；C² 精度（独立未闭项，不属 SG-04 前提）。
