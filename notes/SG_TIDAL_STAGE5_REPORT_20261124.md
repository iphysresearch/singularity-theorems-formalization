# G1 第五阶段：真实光滑有限脉冲的全量固定方向分离

2026-11-24。**新 goal ACTIVE；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。** 基线 `singularity-lab@3a9e0312e2cda9e3eac3c5b4fb03b7345f3b49e8`。三个新增生产模块352行，累计十六模块1975行、186条源码公共声明（新增38）全部进入生产根。`logs/tidal_stage5_public_declarations_20261124.json` 存全部真实 Lean 类型/假设/公理。本阶段完成有限脉冲的矩阵分析；没有声称已实现实际平面波时空或完整全局目标。

## 公开结果与全部假设

`MatrixODE/TidalPartitionIndex` 定义实际 `tidalPartitionProfile K a ap bp=a²K−(ap²+bp²)Id`。`tidalPartition_density` 对任意自然维数d、任意实K/W/P及实a,b,ap,bp，在明确的 `a²+b²=1` 和 `a ap+b bp=0` 下给出逐点真实指标恒等式

`Qdensity_Ktilde(W,P)=Qdensity_K(aW,apW+aP)+Qdensity_0(bW,bpW+bP)`。

不要求K对称；若K对称，另有 `tidalPartitionProfile_symm`。`tidalPartition_fixed_density` 要求实际a,b,f在该点可微，将上式两项写成**真实乘积导数** `(af)′,(bf)′`，没有独立输入所谓导数值或index-positive字段。

`MatrixODE/RotatingFinitePulse` 对每个实L固定

`β_L(t)=(π/2)(1−χ_(L+4)(t+2)), a_L=cosβ_L, b_L=sinβ_L`，

`Ktilde_L(t)=a_L(t)² rotatingK(t)−(a_L′(t)²+b_L′(t)²)Id`。

全部截断参数在Jacobi数据前选定。已证β/a/b为C∞、a²+b²=1及其真实导数恒等式、a′²+b′²=β′²。在 `t∈[-2,L+2]`，β及β′都为0，故 `Ktilde_L=rotatingK`；a在 `[-3,L+3]` 外为0，a、a′、b′以及整个Ktilde具有真实紧支撑。`rotatingPulseK_contDiff L i j` 给每个矩阵分量的C∞性，`rotatingPulseK_continuous` 给整个矩阵连续性；没有为矩阵暗选一个未声明的范数。

真实迹公式为

`trKtilde_L=−(2/5)a_L²−2(a_L′²+b_L′²)≤0`。

`rotatingPulse_trace_integrable L` 对每个实L证明真正Integrable；`rotatingPulse_trace_total_neg` 只要求 `0≤L`，由a_L(0)=1和连续紧支撑正函数积分严格正，推出 `∫ℝtrKtilde_L<0`。不是把周期常数迹当L¹，也不是非可积Bochner积分默认0。`rotatingPulseSixMatrix_negative` 在先定L=200π和原无量纲六测试上，逐元素证明实际积分矩阵等于上阶段rotatingK矩阵，保留**同一明确非零c**的负证书。

`MatrixODE/RotatingPulseIndex`：`tidalFixedIndex_integrable` 对任意自然维数d、实际连续K、任意实e、所有C∞紧支撑f，独立证明真实指标密度可积。`rotatingPulse_fixed_density` 使用实际cos/sin导数和乘积导数；`rotatingPulse_fixed_fullLine_identity` 对任意实L、任意e和所有C∞紧支撑f证明

`Q_Ktilde(fe)=Q_rotatingK((a_L f)e)+Q_0((b_L f)e)`。

加法两侧的Integrable均已证明，不用未检可积性的积分线性化。`rotatingPulse_fixed_fullLine_nonneg` 只额外要求 `e·e=1`，由旧的**每个**实单位e、**每个**C∞紧支撑af的正下界及free项平方非负，得到全实线指标≥0；没有只检查两坐标轴或某几个f。

公共闭定理 `SingularityLab.MatrixODE.rotatingFinitePulse_separation` 无外部假设，合取**同一显式**L=200π profile的：trace真正Integrable；trace全线积分严格负；对所有实unit e和所有C∞compact f，指标真正Integrable且非负；原c对预定六维矩阵严格负。其定义/证明没有Jacobi解、共轭点、因果核心、不完备或端点字段。这仍然是矩阵层，e对应实际平行单位屏幕方向的几何识别尚待实际度规实现。

## 真实验证、根入口及消费者

三个最终run的pre/post全部逐字同一845项清单，SHA256 `329cea7621e9fd2133fa0bbc90d4ae6fd138483c8dbb24b80e57d44bb73d6431`：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage5_root_r1 | lake build SingularityLab | 9311 jobs，rc0，完整性PASS |
| tidal_stage5_consumer_r1 | lake env lean -DautoImplicit=false audit/C2TidalPulseCheck.lean | 186条实际类型/公理及四个新消费者，rc0，完整性PASS |
| tidal_stage5_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/C2TidalPulseCheck.lean | 606文件、0 finding，rc0，完整性PASS |

只import生产根的消费者从新separation定理真实提取L¹、负总迹、全称固定测试指标非负与同一c负M。186条声明公理闭包均为标准 `{propext,Classical.choice,Quot.sound}` 的子集。没有 sorry/admit、新axiom、环境升级或其他项目改动；保留实际style warnings。

增量回执：partition_index_r2/build_r1、rotating_pulse_r4/build_r1、pulse_fixed_r2全rc0。首轮IMS误用矩阵smul引理及乘积导数命名、pulse首轮多余tactic/矩阵无范数实例、trace连续性函数表达式化简和积分μ推断、free项0函数化简等失败已保留，分别新tag修复；没有覆盖旧日志。单一项目flock串行运行。阶段汇总 `logs/tidal_stage5_checkpoint/receipt.json`；本阶段没有把stage4独立审查范围延伸到这三模块，独立最终语义/全依赖fresh仍属于未完成V。

## 仍需完成的数学与验证

1. **实际平面波**：在同一真实光滑各向异性Brinkmann度规 `g=−2du dv+dx²+dy²−(xᵀKtilde(u)x)du²` 上，从度规推导实际Γ/Riem/Ric。证明完整中心affine null、真实parallel frame、实际tidal=Ktilde，应用已有C²一般负矩阵消费者得到真实共轭点；证明实际parallel-v complete null线nongeneric。现有PlaneWave模块只有各向同性q/2 Id，不能代换成新Ktilde。
2. **相容性**：已验e+ργ′的pointwise tidal/M不变仍保留；实际quotient connection、任意parallel O(2) frame、affine平移/缩放、time reversal的完整一致性仍OPEN。不能只以一个固定坐标算例宣布G1整体完成。
3. **G2**：确定模型 `notes/SG_TIDAL_G2_MODEL_20261124.md` 仍是解析草案，所有same S真实度规/曲率/affine clocks/Good同component/紧载体/全部max generic/所有complete测试/两类nonempty/负L¹-null与负M/¬NewFixed消费者均需Lean。固定N仍需按同一initial carrier明确分支量词；双门整线筛选不覆盖任意future-complete normal半线。单Brinkmann控制例nongeneric，不能当G2。
4. **G3**：在共同H与同一实际初始载体上，冻结可核对N、证明NewFixed⇒N及严格逆向失败，使用实际shape/原全部cone generators连接三支/对偶与既有primary p538因果核心，导出实际最大G/D及有限未取到的上下端点。最终不得预置D=ℝ、焦点/core/边界退出/端点或GH/非紧Cauchy；当前没有新G3闭合声明。
5. **V**：本阶段仅增量/root类型/公理/scan，不是新goal的同提交隔离干净build/full fresh。Borde原文、KR分段光滑桥与其它文献适用状态按原表保留OPEN；∞固定方向的局部严格分离不代替同一全局实例的适用性反证。原ABV已完成验收保留，不能借作新源码V。

当前无运行Lean或未修编译失败。固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474。自动三份交接和提交后真实HEAD/dirty回读另存；未知未跟踪内容原样保留。
