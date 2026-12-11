# SG19 验收条目索引（→ 文件:行号；此后只用 grep -n / sed -n 取片段）

包根 `P=/home/disk/lean-work/SingularityLab-SG18-Review-and-SG19-20261103`（`sha256sum -c SHA256SUMS` rc=0，2026-11-03 16:2x +08 启动时核）。
已全文读一次（2026-11-03）：START_CC_PROMPT、SG18_REVIEW_FOLLOWUP、REVIEW、RESEARCH_STATUS、SG19_CONTRACT、SG19_PREP_REVIEW、LITERATURE_AND_CROSS、AUTO_HANDOFF（WORKFLOW 只读前 40 行）。
SG19_CONTRACT.md SHA256 `093c18d4c6ad17eef8d208753d10a90948e748a285deeae9a630d7211feb9c63`（211 行）；FOLLOWUP `0cecf589…`；START `803c4cb0…`。

## 唯一科学目标（语义核对锚点）
一般实际 C² Lorentz 时空（光滑图册 + 每图 `LorentzMetricC2`，overlap 真实 transition 导数 pullback 相容，chartwise 时间定向）上的
**跨图测地线局部存在、整个共同参数区间唯一、同一仿射参数最大延拓**（最大域 = 同初值实际解区间之并，且所有同初值解为其限制）。
必要输入/输出：metric germ（Γ/R/Ric/测地线）、overlap 变换（SG18 `ChartMapC3`）、chart 独立的局部测地线谓词、preferred-chart 速度与任意 chart 读数、
度量速度范数 chart 独立且沿测地线恒定、旧 smooth 单向桥（同 γ/I 的测地线/最大谓词 iff，速度范数相同）。
控制：fresh `Carrier`(coord:E4)，显式两图 atlas {eMinus(t<1), ePlus=P∘H(t>−1)}，P=(t,x+t²,y,z) 多项式 shear；StrictC2 实际 metric 的真实拉回与兼容；
物理 e0 运输的时间定向（eMinus 读 e0，ePlus 读 e0+2t e1）；γ=H⁻¹(s e0) 全 ℝ 跨图仿射单位类时测地线、两图都不含全像、一般最大域识别为 univ；
负控制：eMinus 坐标最大域 Iio 1 而时空 γ 全 ℝ。
前置两条 SG18 补证（新文件，不改冻结源）：ShearStrict 同 c 的 g(c′,c′)=−1；ShearFlat Γ(e0)(e0,e0)≠0。
非目标：flow 参数依赖、exp、Jacobi/指标、因果、三触发、HP 根、完备性；P-03 OPEN、P-07=CLOSED/VACUOUS_STRICTNESS、P-07+=OPEN；H/Old/New 不改；不称新颖/经典漏洞。

## SG19_CONTRACT.md（211 行）
- §1 唯一目标/非目标：5-11
- §2 前置两条补证（精确式）、保留 SG18 C1 事后/run1 中断/SG17 违例、参考表、冻结 164/163/4008：13-49
- §3 输入：任意有限维 E、X Hausdorff/第二可数/smooth atlas、每图 C² metric 域=target、overlap 相容、时间定向；禁止字段：51-63
- §4.1 germ 与 chart 独立、IsSpacetimeGeodesic 定义要求：67-75
- §4.2 vel、任意 chart 读数、范数恒定、不要求 vel 全局 C¹：77-89
- §4.3 局部存在（含零速度，映回 X）：91-100
- §4.4 共同区间唯一（允许离开初始 chart）：102-106
- §4.5 最大延拓（union 构造、所有同初值解为限制、相对整个 X、不重参数化）：108-120
- §4.6 旧 smooth 桥（单向）：122-126
- §5.1 carrier/atlas 方案（ChartedSpace 4 字段、chartAt 按 t<0 选、HasGroupoid、两图都不含 γ 全像、不声称 maximalAtlas 无 global 图）：130-147
- §5.2 同一 StrictC2 metric 两图读数、时间定向运输、eMinus 非 C³：149-161
- §5.3 γ 全 ℝ 跨图、坐标读数、参数见证、调用一般最大域与唯一：163-170
- §5.4 负控制 Iio 1 vs 全 ℝ：172-178
- §6 C1 流程（透明具名 Prop、typecheck+commit 后再证、修订须证明前记录）：180-189
- §7 验收与开发边界、交付顺序：191-203
- §8 允许/不允许表述：205-211

## 锁定 API 实测（2026-11-03，locked Mathlib 0df444a）
- `ChartedSpace.mk` 恰 4 字段 atlas/chartAt/mem_chart_source/chart_mem_atlas；`hasGroupoid_of_pregroupoid`；`Homeomorph.toOpenPartialHomeomorph`；
  `OpenPartialHomeomorph.restrOpen`；`Topology.IsEmbedding.t2Space`；`Homeomorph.secondCountableTopology`（`logs/sg19_dev/probe1.log`）。
- 旧 `LorentzSpacetime.exists_Ioo_chart` 带 `[Fact (finrank ℝ E = 4)]` 等时空实例参数 → 新核心另证，不复用。
