# G1 第八阶段：通用物理 gauge 不变性与真实六维空间

2026-11-25（本地11月24日开始，跨午夜验收）。**新goal ACTIVE；G1 PARTIAL_PROVED；G2/G3/最终V OPEN。** 验证基线singularity-lab@07a95cd582a269e342a62aad1df2ebd6f028d788。本阶段四模块349行25新公共声明，累计28模块3273行320声明全入生产根。全部真实类型/假设/公理见 `logs/tidal_stage8_public_declarations_r2_20261125.json`。

## 新定理与完整假设

`Geometry/C2TidalScreenGauge` 在同一实际C² S、同一actual affine null γ、同一实际域I和actual parallel null frame hF上工作。一般点定理只要求t∈I、实际 `HasVDerivAt w (w′t) t` 及真实 `HasDerivAt ρ r t`，没有假设I=ℝ、焦点、曲率界或端点。`c2ScreenLift_alongDiffAt` 给真实lift正则性，`c2ScreenLift_perp` 给其k正交性。`c2ScreenLift_gauge_covDA` 从实际covDA和geodesic parallel velocity证明

`D(N+ρk)=c2ScreenLift(e,w′)+r k, N=c2ScreenLift(e,w), r=ρ′`。

没有把时变lift错误当parallel。`c2ScreenLift_indexDensity_gauge` 用实际g(k,k)=0、g(k,N)=g(k,DN)=0、R(k,k)k=0及g(k,R(N,k)k)=0，将全部ρ与ρ′项消去，得到**物理**indexDensity完全相同。`c2ScreenLift_indexForm_gauge` 对a≤b、Icc(a,b)⊆I、该段各点实际w导数及ρ可微，证明同段实际indexForm相同。不要求ρ在端点0来获得这个恒等式；`c2ScreenLift_gauge_zero` 单独要求w(t)=0且ρ(t)=0，才得该lift端点0。

上述Diff-only恒等式没有额外声称所有ρ/w的density自动可积或所有lift为C∞；真实可积性/变分正则性按消费者的实际w/η检查。等式本身不是用非可积Bochner默认0证明符号。

`Geometry/C2ScreenRepresentative` 对 `ê_i=e_i+η_i k` 逐项证明：点上k-perp和正交归一（不要求η可微）；η真实可微时 `Dê_i=η′_i k`。未声称ê_i与旧l正交，也未将它打包为full-parallel null frame。`c2ScreenLift_representative_eq` 给物理lift的真实切向差 `ρ_w=w₀η₀+w₁η₁`；`c2ScreenLift_representative_indexForm` 要求同一Icc⊆I上的实际w导数和η各分量可微，证明物理index相同。

公共 `c2_tidalSixMatrix_physical_representative_index` 在同一真实S/γ/hF上，要求a<b、Icc⊆I、χ为C∞、η各分量在该段可微，明确使用χ的**真实deriv**以及六测试真实导数，证明原同一cMc等于新代表的actual physical indexForm。没有外供Jacobi解、焦点或index-positive字段。`c2ScreenLift_representative_zero` 只要w(t)=0即可证明新lift端点0，η(t)无须0，因为其切向系数ρ_w也随w消失。旧pointwise tidal/M gauge不变与本次physical-index不变由此接上。

`Geometry/C2ScreenLiftLinear` 是纯通用层，不import具体平面波。`c2ScreenLiftMap` 构造真实线性映射 `(ℝ→Fin2→ℝ)→ₗ[ℝ](ℝ→E)`；`c2ScreenLift_component` 从实际orthonormality逐分量恢复w；`c2ScreenLift_injective` 和 `c2ScreenLift_linearIndependent` 证明单射与LI传递。这里全局函数空间单射的精确假设为**∀t**实际screen orthonormality，不擅自从一个有限I推广。具体complete pulse的hF在univ上，确实满足它。

`Geometry/BrinkmannWavePhysicalTests` 才import实际pulse控制例：`rotatingPulse_physicalSixTests` 是同一γ/actual screen上的先定六函数物理提升；公开LI与 `finrank=6`。`rotatingPulse_representativeSixTests η` 对任意原始η函数仍LI/finrank6，这是raw function-space的代数结论，不暗示η光滑。η每分量实际可微时，`rotatingPulse_representative_negative_index` 从已验同一actual负矩阵和新generic physical gauge恒等式得真实负index；`rotatingPulse_representative_trial_endpoints` 对任意η证明真实两端为0。该试探族/c/χ/ω没有依赖已求出的Jacobi解或焦点。

## 实际入口、消费者、命令与退出码

四模块全部import SingularityLab。最终r2三个run全部FINISHED、真实rc0、完整性PASS；pre/post逐字同一860项SHA256 `b9b35355c7dd36544dbfd7a799b8e37547f8b0e16788ce488d5a0e93a9a4767e`：

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage8_root_r2 | lake build SingularityLab | 9323jobs，rc0 |
| tidal_stage8_consumer_r2 | lake env lean -DautoImplicit=false audit/C2ScreenGaugeCheck.lean | 320实际类型/公理、6消费者，rc0 |
| tidal_stage8_scan_r2 | python3 -I scripts/sg_abv_source_scan.py audit/C2ScreenGaugeCheck.lean | 618文件、0finding，rc0 |

最终320类型/公理清单SHA `d34a1e833a5f0457e5d82e6d4ef8841fd1dce930ee1493eea12a26011ef3cf8d`。公理均为 `{propext,Classical.choice,Quot.sound}` 的子集。根消费者只import SingularityLab，实际消费canonical/任意代表六维finrank、任意可微η的负index、真实零端点、η=t的真实切向导数、η=sin(t)的实际负index。不是仅列名称。

增量gauge_r3、linear_r1、representative_r1、rep_linear_build_r1、physical_six_gauge_r1已通过；所有早期失败保留。首gauge有AlongDiffAt.add与裸vel的类型推断问题，显式方法/E参数修复。consumer_r1在η=t的id函数化简例真实rc1，已convert修复并整组三run用r2重验。`logs/tidal_stage8_public_declarations_20261125.json` 是r1失败consumer已真实打印的320类型dump，原样保留，**不是最终验收**；最终清单独占r2文件名。未覆盖历史日志；style/unused-section warnings如实保留。

阶段receipt及独立范围见 `logs/tidal_stage8_checkpoint/receipt.json`。没有本阶段fresh或isolated clean最终验收声明；原ABV回执也不替新V。

## 控制条件与剩余义务

本次通用物理gauge/代表/线性单射全由实际定义证明，没有把control对象当真实全局H∧N。具体LI/负index消费者仍用同一实际pulse S；其已证¬CausalGeneric保留，因此不能作G2。

G1仍需实际 `k⊥/span(k)` 的完整quotient/连接接口、任意parallel frame的常值O(2)与代表关系、actual domain D的affine平移正负缩放/时间反射、固定三谐波/χ的congruence及其消费者。这些已有书面证明图，尚未全部Lean闭合。当前physical gauge、可变代表和canonical物理六维性已不再是缺口。

G2基础实际radial warp草稿 `notes/SG_TIDAL_RADIAL_WARP_20261124.lean.txt`（244行）与配套报告/readback已交付，**尚未编译/未import生产**。它用现有E4 Pi范数的实际coordinate continuous bilinear forms、R=ΣXi²、t=logR/2、T=X，避免假设不存在的global R×S³图。下一步将其分离为production模块，root运行真实Lean并修最小失败；不能借本阶段回执给它补PASS。其后的actual Q/L/Good/同component/compact carrier/双门/all maximal generic/全部complete族N及两nonempty/负L¹-null+M/¬NewFixed均OPEN。

G3 N未冻结为生产定义；旧NewFixed⇒N、真实三维TL normal matrix接口、shape/Robin、原全部cone generators、三支/对偶及实际最大G/D有限未取到端点仍OPEN。最终V须等全部数学闭合后同提交isolated clean build/full fresh/依赖/placeholder/axiom audit；文献Borde/KR等原OPEN边界保留。

当前本阶段无liveLean或未修编译失败。固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474，单一root validator，只本项目。自动交接/提交后HEAD/dirty回读另存，未知未跟踪文件保留。
