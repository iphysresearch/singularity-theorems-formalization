# SG40 P-07+ 独立轨记录（2026-11-14；与 P-03 分离；本轮无 Lean 目标）

依据：本轮任务书“P-07+ 独立寻找同一时空 H∧New∧¬Old、测试族非空且负 Ricci 平均补偿 witness，没找到不称弱化/创新”。冻结定义与先前筛选见 `notes/P07PLUS_CONTRACT.md`、`notes/SG39_P07PLUS_SEARCH.md`（本轮只引用其结论行，不复算）。

## 1. 结论

**未找到见证。P-07+ = `OPEN_WITH_CONTROLS`（不变）。** 本轮算力与上下文全部投入 P-03 Q2（G36a–G38），P-07+ 只做下述轻量筛选，**不作结论依据**，不声称弱化、创新或新物理。

2026-11-15 的第二轮定向文献/候选筛查见 [`SG40_P07PLUS_LITERATURE_ROUND2.md`](SG40_P07PLUS_LITERATURE_ROUND2.md)。该轮仍未找到冻结 `H ∧ New ∧ ¬Old` witness；所有候选均保留逐项失败条件，状态继续为 `OPEN_WITH_CONTROLS`。

同日的第三轮解析候选排除见 [`SG40_P07PLUS_ANALYTIC_ROUND3.md`](SG40_P07PLUS_ANALYTIC_ROUND3.md)；其中 Bianchi I、pp-wave、FLRW/常曲率乘积和标准 regular-black-hole 子类均至少缺失一个冻结条件，未登记为 witness。

## 2. 本轮轻量筛选（手算；未形式化）

| 候选 | 结果 | 理由 |
|---|---|---|
| SG40 P-03 控制对象 `TwoChart.S`（`a = 1+|t|³`） | 不在候选域 | 同 SG39：非光滑（冻结 P-07+ 在光滑层 `LorentzSpacetime`）；沿基线 `Ric(γ′,γ′) = −a″/a ≤ 0` 处处，无平均补偿 |
| pp 波型 `ds² = −du dv + H(u,x,y) du² + dx² + dy²`，`ΔH` 沿 `u` 变号且平均非负 | OPEN（未构造） | `Ric = −½(ΔH) du⊗du`，局部负 Ricci 可被平均补偿；但光滑 `H` 的 pp 波通常测地完备，与冻结 HP 型结论方向相反——须先核冻结 `H` 前提（陷俘面/因果一般性）能否同时成立；本轮不作候选声称 |

## 3. 下一步（若授权）

沿 SG39 §5：在光滑层构造具体候选，先解析筛选再登记 C1；或推进不可能性方向。本轮不开新轮次、不登记 P-07+ Lean 目标。

## 4. 文献逐项比较（本轮补充）

- Fewster–Galloway, *Singularity theorems from weakened energy conditions*, arXiv:1012.6038：摘要明确研究 Hawking/Penrose 类定理的指数阻尼平均能量条件和量子能量不等式启发的局部平均条件。其平均量、阻尼权和所需的因果/初始条件没有给出本项目 `New` 的 plateau 与 null 两侧半线定义，也没有同一实际时空的非空 timelike/null 测试族证书。[arXiv 摘要](https://arxiv.org/abs/1012.6038)
- Brown–Fewster–Kontou, *A singularity theorem for Einstein–Klein–Gordon theory*, arXiv:1803.11094：摘要给出紧 Cauchy 面上足够初始收缩与平均下界推出未来类时测地不完备；它是平均能量奇异性定理的相近结果，但没有本项目要求的同线局部负 Ricci、两类完整测试线和 plateau/半线补偿 package。[arXiv 摘要](https://arxiv.org/abs/1803.11094)
- Braun–McCann, *Causal convergence conditions through variable timelike Ricci curvature bounds*, arXiv:2312.17158：给出允许负 Ricci 但要求其积分相对初始收缩足够小的 Hawking 型奇异性定理；这与本项目平均补偿方向相近，但其综合曲率/长度度量框架、积分界和 trapping 前提未逐式等同于冻结 `New`，也没有 P-07+ 同一时空证书。[arXiv 摘要](https://arxiv.org/abs/2312.17158)
- Tipler, *Energy conditions and spacetime singularities*, Phys. Rev. D 17 (1978), DOI 10.1103/PhysRevD.17.2521：摘要明确说 HP 中的强能量条件可由弱能量条件加“平均成立的强能量条件”替代。这证明平均型 HP 方向已有先例，但其条件与本项目 `New` 的精确语义尚未逐式等同，不能据此宣称本项目条件弱化或创新。[APS 摘要](https://doi.org/10.1103/PhysRevD.17.2521)
- Yu, *A Construction of Cauchy Data for Trapped Surface Formation in the Massive Einstein–Klein–Gordon System*, arXiv:2611.14315：论文构造光滑、完备、渐近平坦初始数据并证明未来发展含 trapped surface；但其最小耦合 Einstein 方程对任意 null 向量给出非负 null Ricci（文中相应方程），因此不能直接提供 P-07+ 所需的负 null Ricci 线；论文也没有本项目的同一时空 TL/NL 完整族与 plateau/半线补偿证书。[arXiv 全文](https://arxiv.org/abs/2611.14315)

因此，文献比较现在支持“已有相近平均型奇异性定理”，不支持“本项目条件已弱化”或“已有创新”。P-07+ 继续保持 `OPEN_WITH_CONTROLS`。

- Zhou–Zhang, *Cutoff-Stable Null Convergence and Directional Rigidity in Bianchi I Spacetimes*,
  arXiv:2608.29556：摘要与定理梗概表明，两端完整 Bianchi-I null generator 加 cutoff-stable
  averaged null curvature 非负可迫使光学张量和 null Ricci contraction 点态消失；这只约束一个
  候选类，未证明它等价于本项目 `New` 的 plateau/两侧半线条件，也未提供 HP trapping、genericity
  或同一时空 TL/NL witness。因此只作候选类文献约束，不作不可能性或创新结论。[arXiv 摘要](https://arxiv.org/abs/2608.29556)

进一步核对其第 6 节摘要：周期 Bianchi-I 模型在较弱 cutoff-stable regime 可有两端完整的
饱和 null rays，同时点态 null convergence 在开放时间区间失败。这使它成为 P-07+ 的具体候选
类，但当前仍缺本项目冻结的逐线 `TwoSidedHalfPlateauAverage` 等价证明、完整 timelike 线的
plateau 补偿、`CausalGeneric`、HP trapping 以及同一时空的全部组合证书，故不登记为 witness。

进一步按正文的刚性结论审计该候选：周期模型的饱和方向满足点态 null Ricci 为零，而非饱和
方向的完整 null 线在其 cutoff-stable 平均量下严格为负；因此论文自身的平均条件没有给出
“同一条完整 null 线局部负且平均非负”的直接证书。由于论文平均量尚未形式化等同于冻结
`TwoSidedHalfPlateauAverage`，这里只登记为候选类的排查结果，不把它升级为不可能性证明。

另一个候选类是 Burwig–Easson 的完整闭 FRW bounce（arXiv:2605.18965）。其全局 de Sitter
特例满足 `Ric(k,k)=0`，不满足 `¬Old`；论文的闭 FRW 二次 bounce 虽可有局部 NEC/SEC
差异，但要成为本项目 witness 仍需逐线计算实际 `ricA`、timelike `PlateauAverageNonneg`、
null 两侧平均、`CausalGeneric` 和 HP trapping。论文只给出 FRW affine ANEC/能量条件，未给
这些冻结谓词的同一时空证书，因此目前登记为未闭候选，不宣称 witness。[论文摘要与正文](https://arxiv.org/abs/2605.18965)

其中闭 FRW 的 cubic-root 例子 `a(t)=a₀(bt²+c)^(1/3)` 是更具体的筛选对象：论文给出全测地
完备、点态 `rho+p ≥ 0` 和 ANEC 非负，同时 bounce 邻域 SEC 违反。对 comoving 线，FRW 公式给出
`Ric(∂t,∂t) = -(2b/3)(bt²+c)^(-2)(3c-bt²)`，所以局部 timelike Ricci 为负而远端变正；
这只说明它有 `¬Old` 的局部候选结构，尚未证明冻结 timelike plateau 对所有完整 timelike 线、
冻结 null 两侧平均、`CausalGeneric` 或 HP trapping。由于标准 FRW 共形平坦，genericity 尤其
需要独立核验，当前不登记为 witness。

对该 cubic-root 候选还可作一个解析 timelike 反控：comoving 线的 Ricci 收缩为
`r(t)=-(2b/3)(3c-bt²)/(bt²+c)²`，且 `r∈L¹(ℝ)`；令 `x=√(b/c)t` 得
`∫_ℝ r(t)dt = -(2π/3)√(b/c)<0`。因此对中心为 0 的冻结 plateau 权，支配收敛给出
`plateauQ(r,0,R) → ∫r<0`，所以该候选的 timelike `PlateauAverageNonneg` 已被这条
comoving 完整线排除（这是解析计算，尚未写成 Lean 定理）。

作为反控背景，Ellis 的 *Closed Trapped Surfaces in Cosmology*（arXiv:gr-qc/0304039）明确指出
闭 de Sitter 可有 closed trapped surfaces 但仍是非奇异且满足 null convergence；这类例子满足
`H` 的部分几何直觉却有 `Old`，不能提供 `H ∧ New ∧ ¬Old`，也说明 trapped surface 本身
不能替代逐点/平均 Ricci 和 genericity 的逐项核验。[论文摘要](https://arxiv.org/abs/gr-qc/0304039)

Fewster–Kontou 的 index-form 奇异性定理（arXiv:1907.13604）明确研究弱于点态 NEC/SEC 的
平均假设，并给出量化初始条件；它支持“平均型奇异性定理已有文献先例”的比较结论，但没有
提供本项目所需的同一时空、非空完整 TL/NL 测试族和同线局部负 Ricci 补偿证书。[论文摘要](https://arxiv.org/abs/1907.13604)

本轮检索还发现 Ellis 的 closed-trapped-surface 反例背景与完整闭 FRW/ANEC 文献，但没有出现
同时满足冻结 `H ∧ New ∧ ¬Old` 的具体时空；这些结果继续作为候选筛选和反控文献，而不是
witness 或不可能性证明。

## 5. 新一轮定向筛选（2026-11-15）

- Easson, *Geodesically Complete Curvature-Bounce Inflation*, arXiv:2604.27103：作者构造了
  完整的闭 `k=+1` FRW bounce，并明确说物质满足 NEC/ANEC、只违反 SEC。这使它成为完整性与
  能量平均的相关候选，但没有给出本项目冻结的 `CausalGeneric`、HP trapped surface、非空
  完整 timelike/null 测试族以及同线 plateau/半线补偿证书；因此不能登记为 P-07+ witness。
  [原始论文](https://arxiv.org/abs/2604.27103)
- Graf–Kontou–Ohanyan–Schinnerl, *Hawking-type singularity theorems for worldvolume energy
  inequalities*, arXiv:2209.04347：定理研究 worldvolume 的积分 Ricci 界，并在附加全局负
  timelike Ricci 下推出 Hawking 型不完备；这确认平均型定理已有先例，但它不是同一时空的
  `H ∧ New ∧ ¬Old` witness，也没有冻结的双测试族与同线补偿 package。
  [原始论文](https://arxiv.org/abs/2209.04347)
- 动态 regular-black-hole 文献讨论 trapped region 与局部 NEC 违反，但没有给出本项目所需的
  完整 LorentzSpacetime 证书、两侧完整测地线族和冻结平均谓词的逐线证明；继续作为候选
  反控，不升级为 witness。[Murk–Soranidis, arXiv:2309.06002](https://arxiv.org/abs/2309.06002)

本轮仍未找到同一实际时空的 `H ∧ New ∧ ¬Old` witness；P-07+ 继续为 `OPEN_WITH_CONTROLS`，
没有据此宣称条件弱化、不可行性或创新。

## SG40-Q2 supplemental screening: 2026 closed-FRW and regular-black-hole papers

This subsection records an independent literature pass; it does not alter frozen definitions or the `OPEN_WITH_CONTROLS` status.

- Burwig--Easson, *Affine ANEC selects the closed FRW branch for geodesically complete cosmology*, arXiv:2605.18965, gives complete closed-FRW examples but uses affine null ANEC, not the repository's timelike plateau condition.  The global de Sitter case has `rho+p=0` and affine ANEC zero while SEC is violated; it therefore has no strict `¬Old` control.  The quadratic bounce has `rho+3p<0` for all cosmic times.  Along its complete comoving timelike line, `Ric(u,u)=-3 a''/a` and, with `H=a'/a -> 0` at both ends, `∫ Ric(u,u) dt = -3∫ H^2 dt < 0`; the repository's `PlateauAverageNonneg` therefore fails on that line.  The cubic-root model is already recorded above with the same explicit negative plateau integral.  The paper does not provide frozen `CausalGeneric`, HP trapping, or universal timelike/null plateau certificates.
- Easson, *Geodesically Complete Curvature-Bounce Inflation*, arXiv:2604.27103, explicitly constructs a smooth geodesically complete closed `k=+1` bounce-plus-inflation model with canonical scalar matter satisfying NEC/ANEC and violating only SEC.  This establishes a complete cosmology control, not a P-07+ witness: no frozen `CausalGeneric`, HP-trapping, or same-line negative-Ricci compensation certificate is supplied; the comoving timelike plateau obstruction above applies to the quadratic-bounce seed.
- Junior et al., *Black bounce sourced by non-minimally coupled linear electrodynamics and a canonical scalar field through a thin shell at the throat*, arXiv:2608.08208, constructs regular black-hole/wormhole branches but places the required exoticity in a distributional thin throat.  The paper gives an event-horizon regular-black-hole parameter set, yet no smooth `LorentzSpacetime` proof of complete timelike/null test families, universal plateau averages, causal genericity, or HP trapping.  The thin shell is outside the repository's smooth layer.
- Estrada, *Black Bounce via Gravitational Tension Screening Acting as an Analogue of Schwinger Corrections*, arXiv:2606.02393, and the phenomenological Simpson--Visser analysis arXiv:2607.09840 describe regular black-hole/wormhole branches and energy-condition behavior but do not provide the frozen HP package or the required complete-line average certificates.  If a branch is globally causally complete, `p07Plus_causallyComplete_elimination` excludes `H∧New`; if only an exterior chart is used, completeness and averages remain unproved.

These papers add controls and candidate-class exclusions only.  No source supplies one smooth spacetime satisfying frozen `H ∧ New ∧ ¬Old`, non-empty complete timelike and null test families, and same-line Ricci compensation.


B1 语义审计见 [`SG40_P07PLUS_B1_AUDIT.md`](SG40_P07PLUS_B1_AUDIT.md)：冻结 `Old → New` 已机器证明，
但没有 `H ∧ New ∧ ¬Old` witness，状态仍为 `OPEN_WITH_CONTROLS`。

Round 4 的“整体不完备但测试族完整”搜索见 [`SG40_P07PLUS_INCOMPLETE_SEARCH_ROUND4.md`](SG40_P07PLUS_INCOMPLETE_SEARCH_ROUND4.md)。最有希望的标量正势脉冲方向仍无显式全局证书，不能登记 witness。

2026-11-15 验收范围补正：canonical scalar 的 NCC 已机器排除原强包所需的 null 负值补偿；
这不排除用户一般 B，因为一般 B 只需两类测试族非空、其中一类有负值与同线补偿。
保留 timelike scalar 方向为未闭候选，停止把它当作原双负值强包候选。详见 Round 4 新增纠正节
及 `P07PLUS_NCC_ELIMINATION_ROUND1.md`；H/Old/New 和旧强包定义均不改。


Round 5 明确固定了同一 Vaidya-like scalar-pulse 候选，见 [`SG40_P07PLUS_SCALAR_PULSE_CANDIDATE.md`](SG40_P07PLUS_SCALAR_PULSE_CANDIDATE.md)。它仍缺 Einstein-scalar 全局解、H、完整测试族和同线冻结平均补偿，故不是 witness。


Round 6 场方程审计见 [`SG40_P07PLUS_SCALAR_PULSE_FIELD_EQ_ROUND1.md`](SG40_P07PLUS_SCALAR_PULSE_FIELD_EQ_ROUND1.md)：当前 Vaidya-like 度规加径向 canonical-scalar bump 被 `R_rr=8π(∂rφ)²` 的 Einstein 方程阻塞，尚不是实际 Einstein-scalar 解。


Round 7 将候选改写为允许 `g_rr≠0` 的二维基底 warped-product Einstein-scalar 系统，场方程和 Ricci 读数见 [`SG40_P07PLUS_SCALAR_PULSE_GENERAL_SPHERICAL_ROUND2.md`](SG40_P07PLUS_SCALAR_PULSE_GENERAL_SPHERICAL_ROUND2.md)。全局解、H、完整测试族和同线补偿仍未闭合。
