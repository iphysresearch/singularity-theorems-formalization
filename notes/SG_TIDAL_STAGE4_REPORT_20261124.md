# G1 第四阶段：先定六维试探空间的显式负矩阵

2026-11-24。**新 goal ACTIVE；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。** 基线 `singularity-lab@fdea47ec39e858eb1d931f7953b4d2867490185f`。本阶段五个新增生产模块610行；累计十三模块1623行、148条源码公共声明（新增58，属性前缀包含在内），全部进入 `SingularityLab` 生产根。完整实际类型/假设/公理为 `logs/tidal_stage4_public_declarations_20261124.json`。本阶段没有完整时空实例或最终fresh核验的声明。

## 定义、定理及全部假设

1. `MatrixODE/TidalBoundedCutoff`：选定 `ρ=tidalEndpointCutoff(1/4)`，真实有限积分 `J=∫₀¹ρ≥1/2>0`。由 `F(t)=J⁻¹∫₀ᵗρ` 的实际导数证明 F 为 C∞、0≤F≤1、外部为0/1、0≤F′≤2。定义 `χ_L(t)=F(t+1)F(L+1−t)`；对每个实L证明 C∞、紧支撑、0≤χ≤1、左右端外为0；plateau及导数0要求 `t∈[0,L]`，全局 `|χ′|≤2` 要求 `L≥0`。其无量纲版本 `tidalUnitRampCutoff L` 在0/1端为0，且对L≥0实际仿射换元等于χ_L。没有未定义的正则性或紧性字段。
2. `MatrixODE/RotatingCutoffIndex`：真实 `W=χ_L V` 和 `W′=χ′V+χV′`。对任意实t,x,p逐式算出密度 `x²(−3/80−77 cos(2t)/80)+p²(17/16+cos(2t)/2)−xp sin(2t)`。在 `0≤x≤1, |p|≤2` 得≤87/8；L≥0时两条单位长transition积分共≤87/4，core正好是原指标。取**先定** `L=200π`，原周期平均−3/80给 `Q_K(W)<−3/4<0`；左右端真实为0。每个用于积分加法/比较的密度由真实连续性证明可积。
3. `MatrixODE/RotatingSixCertificate`：明确常数系数矩阵 `[[1,0],[cos2/4,−sin2/4],[sin2/4,cos2/4]]` 给非零c。区间固定 `[-1,L+1]`、无量纲频率 `2(L+2)`；实际相位为 `2t+2`，常数系数吸收相位2，故六测试之和正好为χ_LV。真实导数唯一性给相同prime。`rotatingSixMatrix_negative` 以实际积分恒等式调用上项负指标，得同一明确c的 `cᵀMc<0`。参数均不从Jacobi解或共轭点选取。
4. `MatrixODE/TidalSixIndependence`：定义冻结L=200π的 `rotatingSixTests`。若其线性组合恒0，先定三个plateau点 `π/2−1,π−1,5π/4−1` 分别给相位π、2π、5π/2，逐分量证明三个系数全0；因此 `rotatingSixTests_linearIndependent`，并以 `rotatingSixTests_finrank` 得真实span维数6。这不是仅以Fin索引基数6代替函数独立性。任意ω的旧通用矩阵判据仍可用，但ω=0不声称六函数独立。
5. `Geometry/C2RotatingTidalConjugate`：公共消费者 `LorentzSpacetimeC2.c2_null_pair_of_rotatingTidal_segment` 的**全部几何输入**为旧标准拓扑/流形实例、实际C² Lorentz时空S、`finrank E=4`、实际 `IsNullFrameAlong γ l e I`、指定闭段包含于同一I，及每个段点真实Riemann收缩 `S.tidalA γ e t=rotatingK t`。它逐矩阵元素用真实积分一致性，将上项明确c负证书送入已验 `c2_null_pair_of_tidalSixMatrix_neg`，输出同一γ/I上 `∃t∈(-1,200π+1], S.IsConjugateAlong γ I (-1) t`。IsNullFrameAlong含实际仿射null曲线/平行屏幕条件（展开见累计实际类型和原定义），不是抽象Jacobi/provider字段。**hK是显式曲率识别前提，当前尚无实际度规证明它；此条件定理不冒充已构造的平面波。**

此前已验：实际C² Riemann→对称K、trK=Ric、正确Jacobi负号、cMc=真实物理indexForm、换代表e+ργ′的tidal/M不变；所有实unit e与所有C∞紧支撑f对未脉冲旋转K有可积 `Q_K(fe)≥(2/161)∫f²`，f≠0时严格正。这些与本阶段负六维证书使用同一K。

## 运行与生产消费者

最终三个run的pre/post均逐字同一841项清单，SHA见阶段receipt；真实命令、开始/结束时间、PID、退出码及run外结构检查保存在原目录：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage4_root_r1 | lake build SingularityLab | 9308 jobs、rc0、完整性PASS |
| tidal_stage4_consumer_r1 | lake env lean -DautoImplicit=false audit/C2TidalSixCertificateCheck.lean | 全148实际类型/公理、两个闭证明和几何条件定理值、rc0、完整性PASS |
| tidal_stage4_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/C2TidalSixCertificateCheck.lean | 603文件、0 finding、rc0、完整性PASS |

根消费者只 `import SingularityLab`，对新negative matrix及真实finrank6给闭证明，并读取实际C²条件定理的typed value。几何生产定理本身确实调用新negative M，但该typed value不是构造实际时空的证明。148条公理闭包均只含 `{propext,Classical.choice,Quot.sound}` 的子集。尚未执行新goal最终隔离干净build或全依赖fresh。

本阶段类型清单最初选名与早期 `tidal_six_public_declarations_20261124.json` 重名；发现后已将新字节移到独占 `tidal_stage4_public_declarations_20261124.json`，并从HEAD逐字恢复历史清单。未用新清单覆盖旧封存证据。

增量成功回执包括 cutoff_r4/build_r1、rotating_cutoff_r2/build_r1、six_certificate_r2/build_r1、six_independence_r3、rotating_geometric_r2，均有真实日志。旧失败r1/r2不改：LI首轮有相位重写/Fin化简、函数零值化简失败；几何首轮需先beta约简积分lambda；已修后新tag通过。两个尝试命名 `tidal_six_root_r1/r2` 因目录已存在被脚本拒绝rc4，未覆写旧run；本阶段只使用明确新 `tidal_stage4_*`。所有命令串行独占flock，未改锁定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474。

## 控制边界与剩余链

本阶段无外部control witness条件需要伪装已证；几何hK明确仍为输入。尚未构造有限脉冲a,b、证明其真实IMS分解、trace L¹/负总积分、全部固定测试非负/同一负矩阵；未构造实际各向异性Brinkmann度规、完整中心null、实际平行-v nongeneric线。周期 `trK=−2/5` 本身不L¹。完整quotient connection、任意平行标架、仿射平移/缩放、时间反射相容仍需证明。

G2新的确定解析模型在 `notes/SG_TIDAL_G2_MODEL_20261124.md`：穿孔R⁴的radial S³背景、真实仿射clock、safe D₀修正、同一Good分量/compact载体/双门/全部双端complete线筛选有书面推导，但**没有新增G2 Lean声明**。负L tail允许邻近类时线采用新有限矩阵判据；报告保留未来法向半线量词、compact-hypersurface专属入口及N未冻结，不能由本例代闭G3其它分支。旧BounceWindow已完成原B，但NCC不能给新G2负完整null总Ricci；平面波也不能代G2。

G3共同H/初始数据上的N及NewFixed⇒N、严格逆反例、三支和对偶、无外部core的端点消费者全OPEN。未来复用原已验 `c2_hp1970_causalCore_primaryCurves`，仍须真实shape边界及全部光锥生成线输入，不把点共轭点自动作曲面焦点。文献比较保留Borde原文访问、KR piecewise-C¹/H¹桥、CE通维像素等OPEN；∞单线固定方向分离不自动是全局文献适用性反例。

阶段独立语义复核与统一源/回执汇总另见 `logs/tidal_stage4_checkpoint/receipt.json`。原ABV最终验收不替代本新goal的V。只本项目；未知未跟踪文件保留。下一步是先定finite pulse和真实IMS，再实现anisotropic plane wave。
