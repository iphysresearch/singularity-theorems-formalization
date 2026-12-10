# Stage 47 — 真变化 G2 单参数族：生产数学与根消费者通过

2026-11-26 +08。**D3 数学链/生产根/真实类型/消费者通过；独立复核及新最终 V 待收口。D2 其余比较仍 OPEN。** 本文绑定实际源码字节，尚未冒称新最终隔离验证。基线 HEAD 为 `24674a2d8f2c3db298f2a36943311c8e216ef5ef`；原 source V `2bc142b…` 及旧 ABV/G1G2G3保持。

## 固定模型与实际变化

全部曲线量词之前固定 J=(-1,1)、p₀=0、scale(p)=exp(p)。在原 G2Strict 的同一实际 Gate 连通载体 X、同一 atlas 和同一完整嵌入 S³ 初始载体 I 上，令 gₚ=exp(2p)g₀、Tₚ=exp(−p)T₀。`parameterDomain_nontrivial` 给0与1/2两个实际不同成员，`spacetime_base` 精确恢复原 metric/time-oriented spacetime；`same_initial_carrier` 与 `initialCarrier_base` 保留同 I。

实际法向 nₚ=exp(−p)x 与原真实图切映射正交、未来、unit，并由三维切像=nₚ正交核证明其唯一性。实际 Ricci(nₚ,nₚ)=−12exp(−2p) 在整个 I 上恒定且随p严格递增。`parameter_eq_of_actual_initial_isometry_data` 从实际切映射、metric/Ricci保持和future保持推出p=q；没有把normal或normalRicci保持作为输入。它排除保持规定I的数据对的纯换坐标。没有额外声称忘掉I后任意ambient同胚/等距分类均已完成；实际Ricci的坐标协变属于既有 `ChartMap.ricci_pullback` 字典。

## 新公共接口与全部假设

10个新生产模块，共1406行、143个显式公开声明，全部由生产根直接或传递导入。完整实际类型、所有类型类/几何假设、源码行号、源哈希、公理见 `logs/tidal_homothety_stage47_actual_inventory_20261126.json`，SHA-256 `29749784a4d54aa71eaabad133d8ca30acd381f9b6dd87545df651f2d117af89`。

| 模块/公共结果组 | 内容及假设 |
|---|---|
| MetricHomothety / SpacetimeHomothety | 任意实际smooth Lorentz metric/spacetime，固定c>0、q>0；由compatibility/uniqueness证明Γ不变，真实open-domain Γ germ先微分，实际Riemann(1,3)/Ricci(0,2)不变。实际generic张量乘c³，时锥和同一最大G/D双向对应；不令D=R。 |
| SpacetimeHomothetyGlobal | 同一实际timelike曲线集合→chronology；same maxD与generic张量→ALL最大因果线generic；同一图和切映射上的正定性缩放→同compact hypersurface和原H。未声称未经检查的其它initial branches已迁移。 |
| Observable / Normal / Base | J/p₀、实际缩放场、同I、normal norm/Ricci、strictMono、actual图切法向唯一性、上述必要isometry数据排除、精确base recovery。 |
| SpacetimeHomothetyAlong / WholeLineMix | actual covDA/parallel/Riem/Ricci和标架缩放。ALL新unit-TL先拉回γ₀(t)=γₚ(scale*t)为旧unit线；旧full3的两场回送后，在新原unit曲线上调用已证 `original_unit_timelike_NegSix_of_normalized_two` 重建真实full3。ALL nonzero-NL使用同参数旧线与l/scale²、e/scale。各曲线的标量OR矩阵分支均保留，没有偷换为更强all-matrix条件。 |
| PositiveScaleDensity | 任意非零仿射速度的L1变换，正速度c时ρc(s)=c²ρ(cs)、总积分=c·原总量；plateau和all-start/both-direction half-average精确对应；同χ/ω的six矩阵在[a/c,b/c]恰乘c。 |
| RadialWarpHomothetyFamily | 无外部witness参数的 `original_H`、`curvature_N`、`family_strict_instance`；每p∈J覆盖全部规定complete测试线。`actual_complete_unit_timelike_family`另证unit族真非空，不能仅以P07的非unit TL定义代替；实际完整非零NL族亦非空。 |
| 同成员完整负NL | γₚ(s)=γ₀(exp(−p)s)，屏幕同步exp(−p)缩放；实际Ricci、L1、负全线积分、负矩阵均精确缩放。`negativeNullLine_actual_conjugate_pair`在新成员调用一般six-matrix/Jacobi定理重建actual共轭点；同线负总量反证原NewFixed。 |
| finite_actual_affine_endpoint | 对任意p∈J直接调用一般 `c2_tidalHP_finiteAffineEndpoint`，给另一个真实最大G/D、所有合法参数的非零future-causal速度、有限未取到upper OR lower endpoint。完整负NL和不完备G/D绑定不同变量；未预设D=R、GH、非紧Cauchy、focal或global-core输入。 |

全称迁移使用精确代数和实际重参数化，不用参数有限采样、对任意线取积分极限或未证uniform tail。J的固定不依赖任何随后曲线；原gate radius来自既有已证存在一次固定，本族不另选半径或逐p外供控制。无新增未闭control字段。每成员的smooth/time-oriented/4D来自实际factory的类型，connected/nonempty来自同一carrier。所有新声明公理为标准三者的子集。

## 真实验证

所有运行由 `bash scripts/sg_scoped_verify.sh TAG ...` 串行互斥、源pre/post绑定、8field真实rc和external integrity记录。

- `tidal_homothety_root_r1`：`lake build SingularityLab`，真实rc0；10模块全部进入根，包括完整unit-TL非空证明。
- `tidal_homothety_consumer_r1`：`lake env lean -DautoImplicit=false audit/HomothetyFamilyCheck.lean`，真实rc0；仅import生产根，143 actual types/axioms、7 actual term consumers，包括任意p的H/N、一般actualendpoint、独立complete负NL、unit-TL非空、base recovery、实际conjugacy、normalRicci分离。
- `tidal_homothety_dependencies_r1`：`lake env lean -DautoImplicit=false audit/HomothetyDependencies.lean`，真实rc0；6实际目标的项目TYPE+VALUE闭包（含private/off-prefix）和10直接VALUE边。确认new endpoint实际调用一般定理，未转运旧G2 endpoint；旧false/provider/Cauchy核心不入依赖；actualGate必须可达，wave spacetime不得替代。`tidal_homothety_dependencies_r2`仅准确修正audit说明文字后重新绑定，亦真实rc0/external PASS。

- `tidal_homothety_scan_r1`：`python3 -I scripts/sg_abv_source_scan.py audit/Borde1987Check.lean audit/HomothetyFamilyCheck.lean audit/HomothetyDependencies.lean`，真实rc0/external PASS；785个生产/audit文件，0 findings。

各模块开发成功tag包括 root_metric_r1、spacetime_r2、observable_r3、global_r1、normal_r3、along_r4、whole_r3、family_r3；失败run均保存。Along最初触及默认200000 elaboration预算，拆分实际配对引理并修正明确S参数后通过，没有提高生产heartbeats/recDepth。所有验证使用锁定Lean4.33.1/Mathlib0df444；没有Mathlib重建/升级。

## 未闭项

D3当前数学、根消费者、真实依赖及当前词法扫描已通过；等待独立有界审阅封存/收口清单。各scoped运行的全清单因audit逐步加入而不同，只分别pre=post；不称统一最终V。新增最终隔离cold build、全根全依赖fresh与统一公理/import/依赖审计必须等D2余项也闭合后，在同一最终源码提交执行；旧31步V不替代本族新验证。

D2仍需KR原finite-segment任意parallel E的piecewise帽/选端桥、same-I实际future-complete normal与II=0/ambient S-ray、GS/FG/FK原条件精确判定、标准Cauchy到实际紧投影链。D1已在其绑定文档字节上独立关闭，Stage46 Borde核心保持。总goal ACTIVE，未complete。

## 独立有界验收封条

独立项目代理已完成22项合同/数学接口核对、10源全文审读、143实际类型与标准公理子集逐字比对、7消费者及4个真实最终scoped回执；无未闭实质意见。review `logs/tidal_homothety_stage47_independent_review_20261126.md` SHA `c18d71ce1eb550dc9cc0c8e8aee11ebae6df834bf1b0e2725ed436a43117aa82`，snapshot `d4b5c059dd1c3243d55e96a607e3c64dfeee850c410b7ed13b86553620092720`，readback `f2e74123a2521c9b9665a585c846059e49574e8746676952b637dc69f735aeb0`。审阅绑定本报告此前正文SHA `e065919ddaddece268d0e22d9f092c7399984275ccc0d3852aedc3b5479174aa`，本段仅追加封条。D3数学及其有界验收完成；新最终V仍须与D2完成后的同提交源码统一验证。不是外部人类同行评审。
