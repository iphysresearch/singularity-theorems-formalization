# A：实际头部与径向修正段构造（2026-11-24）

数学源码 `d7e536590fa7484781c324e84d2c9dc1f7141c76`，基 `3bb0ac06`；新增5生产模块与1消费者审计，共629行，均进入 `SingularityLab.lean`。此前14模块仍由 `7aa692cc`/21检查验收，本块再完成12检查。总 goal保留 A∧B∧V ACTIVE：A OPEN；B一般实际正向witness已证明；V FINAL_OPEN，未执行最终隔离/fresh。

## 新定义、定理与完整前提

几何共用实际 `LorentzSpacetimeC2 E X`、有限维实赋范E、Hausdorff/第二可数的实际光滑atlas X；纯列表/网格引理只用其Lean类型中较少的拓扑/赋范结构。所有source、域、导数、metric、timeField与carrier均为同一真实对象，不用affine transition或旧无条件future。

| 模块/公共入口 | 已证明结果 | 明确依赖 |
|---|---|---|
| `C2ThreeBlockGrid`：`c2ThreeBlockTime_endpoints`、`c2ThreeBlockTime_strict_cells`、`c2ThreeBlockChart_actual_sources` | 透明Nat列表连接head与两严格Fin细分；精确0/τ/t₁/b节点；每有效段严格正长；每段实际atlas source覆盖。clamping仅把函数延为Nat全域，有效索引精确恢复原Fin数据 | 两个严格单调grid，首末值匹配τ/t₁/b，τ>0、段数各>0；两grid的每段实际atlas/source及实际小head source。以上由前块实际细分/小head定理构造，不是新全局一/二图假设 |
| `C2ThreeBlockRaw`：`c2ThreeBlockRaw_junctions`、`c2_actual_head_radial_junction_data` | 透明raw列表head/rad₁/rad₂全部移动接点相等；原head起点精确σ(u₀+s*w)、τ接径向V₁（小s）；t₁接点逐点相等；最后逐s精确normalGeo(b)；真实中心切片 | 原实际IsNullNormalSurfaceAt、V₁ C1Along、V₁0=surfTan、τ>0且在normalDom、实际小head source、V₁t₁=V₂t₁、V₂b=0。调用actual head_aux/maxGeo/radialVar_of_zero，没有假定TLPiece/Chron或改换端点 |
| `C2CellBaseGeometry`：`c2_chartCorr_central_future_pair` | 修正族s=0实际点=γt、实际速度=deriv(eγ)t、实际g(timeField,velocity)<0 | raw F0与γ在t的实际germ相等，γ CurveDiffAt，实际chart source，γ速度非零、causal与future。这是ONE当前实际射线向量的future，非±法向同时future；不需要对global scale求导 |
| 同模块 `c2_surface_head_first_zero` | 真实head famFirst=0 | actual SG39曲面族的两个C1Along V₁/V₂、0<τ<t₁<b∈normalDom、V₁0=surfTan/V₁t₁=V₂t₁/V₂b=0、实际head source、V₁沿整域与γ′屏正交。surfaceDensityIndex给实际一阶系数，screen_cov使其为0。此处SI<0不需要 |
| `C2RadialCellConstruction`：`c2_radial_cell_construction` | 构造全局C¹ Le/νe、ρ>0，Le等于同一物理null partner图代表且实际归一化，νe值等于同一ν；实际chartCorr source/C⁰/ContAt/C¹/HasDeriv/真实速度与共同κ=−avg/4负图密度 | ONE actual IsNullFrameAlong F、实际C1Along屏V、a<b且cell⊂F域、cell实际chart source；avg<0；Q在OPEN cell等于实际径向famSecond，ν在CLOSED cell满足实际积分差。Le/νe/ρ、相位正则性和负余量均为定理构造的结论，非外给control/provider |
| `C2HeadCellConstruction`：`c2_head_cell_construction` | 构造实际首段Le/νe/ρ、相同κ、实际C⁰/C¹/速度/负密度，closed head每点的raw中心γ germ，且修正后首点仍精确σ(u₀+s*w) | 同一actual normal ray上的nullFrame F；实际SG39 V₁/V₂/边界/0<τ<t₁<b∈域与小head source；V₁屏正交；avg<0、actual head Q等式、ν积分差、ν0=0。头部first=0调用上行实际定理，不新增假设；ρ取实际phase/margin/head_aux三半径的min |

全部前提的完整Lean类型由 `audit/C2ActualCellConstructionCheck.lean` 实际读取。没有把全局Chron/不完备结论藏进结构；没有把待证类时族当作输入。两个cell构造不预设future/TLPiece，中心future由实际射线及本块字典供后续修复。

## 尚未闭合的实际总装

仍需在ONE完整扁平列表上同时调用两个cell构造，选择全部ν_i/Le_i/ρ_i；每个ν_i在节点处等于同一global ν，每个Le_i在节点处等于同一物理parallel n的图代表，推导实际trD及o(s²)接点兼容。原始接点等式已证，实际raw端点连续性可直接复用 `SG40Spec.rad_cont`/`head_cont`，不需新provider。

然后缩小每段闭σ盒使实际Δ连续，使用 `c2LinearRepair_tlPiece_eventually` 和有限共同半径；以canonical前一RAW右端为anchor，完整列表首段Δ0=0，不能给每个分块首段都任意置0。证明全部修复段精确首末和接点后，才能调用finite Chron；再由actual embedded parameterOpen/image_eq得到同carrier IFut，证明指定γ(b)退出EFut。**这些还未在一个intrinsic focal证书消费者中同时完成，故本块不宣称焦后Chron/horismos。**

下一步日志草稿 `C2ThreeBlockProfileRestrictionDraft.lean` 将ONE actual SG39 Q/avg/ν限制到所有grid cell；保存时未编译、不计入本块五模块。另一个有限partner草稿未用、未计为已证定理。已有单点cell构造的∃可以在有限列表上选择，邻接compatibility还须实际推导。

从实际postfocal桥到紧horismos/原闭陷俘面生成线覆盖/真实流联合连续/achronal trapped-set，以及HP p.538 ChronStrong、双侧长度受控最大causal线、CauchyHorizon与三支/时间对偶的精确余链，保留在 `SG_ABV_FINITE_REPAIR_20261124.md`；不加GH或非紧Cauchy面到HP原假设。

## B、控制与验证

B源 `94884642` 的同一实际连通四维smooth Window：全部原H/New/¬Old、两类完整测试各非空、同一TL16真实负Ricci与平均补偿、原一般 `BounceWindow.actual_goalWitness : P07PlusGoalWitness` 与实际最大有限仿射端点保持PROVED，并在本源回归检查中实际消费。冻结H/Old/New/witness定义未改；P07PlusSpec SHA `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e`。旧更强双类负补偿证书未宣称。不是EFE/曲率爆破/最大物理发展结果。Minkowski controls和旧future/Cauchy反证保留；无其他工程写入。

本源12项独占scoped检查全部rc0/完整性PASS：root `lake build SingularityLab` 9197 jobs；496 production/audit文件扫描0 findings；新消费者/旧反证回归/冻结witness/实际B回归/全库audit；五新模块各自non-fresh `lake env leanchecker SingularityLab.Geometry.<Module>`。全714项清单一致，SHA `2cbfccc3637c9e961e64da4996609f8a1e9b8f5b7f5595cb388d234e0a658124`；全库11784 constants / 9025 public，仅 `{propext, Classical.choice, Quot.sound}`。全部实际命令、rc、源点、清单SHA见 `logs/actual_cell_construction_checkpoint/receipt.json`；所有Lean源检查显式 `-DautoImplicit=false`，逐模块构建使用锁定lake配置。新audit为 `audit/C2ActualCellConstructionCheck.lean`。逐源/开发失败日志原样保留（grid/raw仅if简化和dsimp修正），未修改旧run。

本源未做最终隔离/fresh，V仍FINAL_OPEN；完整A完成后才能执行用户要求的最终验证。自动交接实际回读见本检查点readback.json。
