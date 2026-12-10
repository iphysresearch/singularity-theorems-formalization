# G1 第二阶段：物理指标、代表相容与旋转密度

2026-11-24。新 G1/G2/G3/V goal 保持 **ACTIVE**；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。基线 `singularity-lab@2947415f4076c599b2aa6bd361e6e5a041953f18`（首块数学2947415f）。本阶段新增两生产模块310行，新增35条公共声明；累计六模块741行、71条公共声明均入生产根。没有借旧ABV回执验新goal。

## 新定理和全部假设

`SingularityLab.Geometry.c2ScreenLift e w` 是两个实际平行屏幕向量以真实系数 w 相加的物理向量场。以下新几何定理位于 `SingularityLab.Geometry.LorentzSpacetimeC2`：

- `c2ScreenLift_covDA`：在同一实际C²仿射γ/I、真实null平行frame e/l和合法参数t上，真实 entrywise derivative w′ 给 D(c2ScreenLift e w)=c2ScreenLift e w′。它从实际chart representative和连接的乘积法则证明，不假定结论。
- `c2ScreenLift_pairing`：从真实frame正交归一性得到 g(lift w,lift z)=w·z；`c2ScreenLift_tidal` 从同一真实Riemann线性和度规对称性得到实际潮汐二次型等式。
- `c2ScreenLift_indexDensity`、`c2ScreenLift_indexForm`：实际几何指标密度/积分等于屏幕坐标指标；积分仅要求a≤b、Icc a b⊆I和逐点真实系数导数。
- `c2_tidalSixMatrix_physical_index`：六阶矩阵 c·Mc **等于实际 S.indexForm γ(lift of six tests) a b**。假设为相同实际frame、a<b/闭段包含、明确C∞ cutoff、ω和c。K连续性从实际C² Riemann推导，χ′是实际deriv，没有额外连续K/provider假设。
- `c2_tidalA_add_tangent`、`c2_tidalSixMatrix_add_tangent`：任意屏幕代表 eᵢ→eᵢ+ρᵢγ′ 后，实际潮汐矩阵及六阶矩阵逐字不变。ρ无需正则性，这是逐点曲率下降；并未声称随意变动的lift在整个切丛中仍parallel。完整商空间连接、任意parallel frame/O(2)、仿射和反射相容仍未闭合。

共有几何环境为有限维实赋范E及Hausdorff、第二可数、具有相容光滑图册的X和实际 `LorentzSpacetimeC2 E X`。上述提升等式只消费明确的nullframe/正交性/真实导数；四维是第一阶段实际共轭点消费者的明确假设。没有D=ℝ、complete、Ricci符号、generic、全局core/边界退出或Cauchy/GH前提。

`SingularityLab.MatrixODE.RotatingTidalProfile` 为独立矩阵解析，**尚不是实际平面波**：

- 显式 D(s)=[[cos2s,sin2s],[sin2s,−cos2s]]、K=D−Id/5、V=(1+cos2s/4,sin2s/4)。已证D对称/D²=Id、K对称、trK=−2/5，V′为真实导数。
- `rotatingTrial_density`：实际指标密度严格等于 `−3/80−(77/80)cos(2s)`；真实primitive与积分定理给任意端点积分。`rotatingTrial_whole_periods` 与 `rotatingTrial_period_average` 给每个自然周期数n>0的平均 **−3/80**。原始V并不在周期端点为0，故此结果本身还不能调用第一阶段的共轭点判据。
- 显式 u=1+cos2s/4+cos4s/128、真实u′/u″已证。`rotatingSupersolution_bounds/pos` 给95/128≤u≤161/128、u>0。
- `rotatingResidual_formula/lower/ratio_lower` 从真实u″和K标量表达证明 Hu的研究公式、Hu≥1/64、Hu/u≥2/161。这里是逐点恒等式和下界；**尚未证明全部固定方向/全部紧支撑f的积分非负或强制下界**。

完整71条实际Lean类型和每条全部公理在 `logs/tidal_geometry_public_declarations_20261124.json`，逐项绑定源码SHA及只import根消费者的真实输出。

## 验证回执

统一832项源码清单 SHA256 `50840de69dbc120ca8d1dc4cce46d7d9b9b2ec212b976e53de5ac5cbca225534`。以下三run均真实rc0、pre/post清单逐字一致、结构完整性PASS：

| run | 命令 | 结果 |
|---|---|---|
| tidal_geometry_root_r1 | lake build SingularityLab | 9301 jobs、rc0 |
| tidal_geometry_consumer_r1 | lake env lean -DautoImplicit=false audit/C2TidalGeometryCheck.lean | 71条实际声明、公理闭包仅propext/Classical.choice/Quot.sound |
| tidal_geometry_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/C2TidalGeometryCheck.lean | 596文件、0 findings |

所有编译经单项目flock串行执行。旋转profile和屏幕lift独立开发检查的真实失败/成功日志全保留；未补旧PASS。阶段回执 `logs/tidal_geometry_stage2_checkpoint/receipt.json`，首块独立语义报告 `logs/tidal_g1_firstblock_independent_review_20261124.md` 仅覆盖其明确首块，不冒称已审本阶段全部新证明。新goal最终fresh尚未运行。

## 下一条明确数学义务

先完成正超解Picone积分分部，给所有固定平行单位e及C∞紧支撑f的Q(fe)≥0（最好给严格强制下界，以处理Kánnár–Rácz含等号条件）；构造预定光滑端点截断，证明有限负余量，形成六维空间中的显式c。再证明有限pulse IMS、可积负Ricci和真实各向异性平面波中心完整null/平行v方向generic失败。补ω≠0下六函数线性无关与frame/affine/reflection相容。

G2仍为解析筛选：原BounceWindow的NCC排除负L1 null；原plane wave违反全体max generic。对角BianchiI主轴正Jacobi标量排除负指标。最可推进候选为负L双潮汐管+紧FLRW collar+几何双门；实际clock/屏幕baseline和显式buffer界已列，但Good开域、same component/紧carrier、Lorentz/所有ramp、全部complete线N与H、新旧严格性仍OPEN。该模型不能因“可设计”而标proved。

G3 N尚未冻结；三支法向shape边界项、全部光锥生成线/锥顶、紧carrier传递以及new→有限实际最大端点均OPEN。V文献比较在独立读取原图推进：KR原Prop3.3使用 ≥2/δ、0<δ≤(t2−t1)/2；FG未来完整法向族与双端完整族必须分开。未完成的全文读取/失败谓词/推广适用性保持UNKNOWN，不声称文献首次或超出所有Fewster结果。
