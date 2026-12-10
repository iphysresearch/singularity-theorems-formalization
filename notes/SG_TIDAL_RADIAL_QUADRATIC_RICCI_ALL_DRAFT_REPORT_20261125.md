# 任意实际向量的同N Ricci二次式差：未编译草稿

2026-11-25 +08。**NOT COMPILED / NOT IMPORTED**。候选文件 `notes/SG_TIDAL_RADIAL_QUADRATIC_RICCI_ALL_20261125.lean.txt`，185行、9个公开候选和1个private C∞→C²辅助；SHA `94c24020f9b21359b505984e487d5f6611c7094c7424daf4ab444697d1668428`。只读工程与mathlib、仅写新notes/logs；未运行Lean/lake/validator，未改生产/root/audit/HEAD/旧回执。历史或未来生产回执不覆盖本txt。

## 结论与完整输入

目标是同一实际P=nullCirclePoint(t,φ)、实际基准M=metric a ha hp、同一实际接收N下，对**任意v:E4**证明

**`N.ricci P v v − M.ricci P v v = (Q t).trace * (θ+ P v)^2 + (L t).trace * (θ− P v)^2`**。

全部输入：a全线C∞、∀t a(t)>0；Q/L的每个实际标量分量全线C∞；实际N:LorentzMetric E4；实际P∈N.U；真实定义邻域germ `N.g =ᶠ[nhds P] quadraticMetricField a Q L`；实际t/φ/v。基准P∈M.U由已有P成员证明。**无需Q或L对称，无需v causal/null/非零，无Ricci/trace/curvature-provider字段。** 一般式无额外a⁻²整体系数；取v=k才由θ+k=1/a、θ−k=0回到已验null差traceQ/a²。

## 实际导数与曲率槽位

`quadraticHessianAt`仅是实际 `fderiv(fderiv quadraticAmplitude)` 的命名，没有外供Hessian字段。先直接特化已验 `quadraticAmplitude_secondJet`：k/l的实际第2/3坐标全零，故Hess(k,V)=Hess(V,k)=Hess(l,V)=Hess(V,l)=0。两个方向槽均直接计算，不借未证明的Hessian对称性。actualscreen公式继续是Qij+Qji。

Stage15 `doubleCoframe_metric_secondJet` 实际证明 H=D²gN−D²gM 为−HessA·θ+²−HessB·θ−²，所有四个C²条件由具体C∞开域定理得到，两个幅度的实际0/1jet已证。真实germ先于求导；没有对point Γ等式求导。

`MetricJetComparison.Rm_sub_of_firstJet` 在当前冻结 convention 给

`ΔRm(U,v,v,Z)=1/2*[−HA(U,v)θvθZ+HA(U,Z)θv²+HA(v,v)θUθZ−HA(v,Z)θUθv] + B同式`。

真实第二导数方向槽为前二槽，metric槽为后二槽。草稿给一般vv展开，继而实际证明：

- ΔRm(k,v,v,l)=ΔRm(l,v,v,k)=0。消去k/l Hessian方向后仅剩HA(v,v)θkθl和HB(v,v)ψkψl，分别由θ+l=0、ψk=0消去。
- ΔRm(e_i,v,v,e_i)=Qii θv²+Lii ψv²。实际θ/ψ消去screen，Hess(ei,ei)=2Qii/2Lii和1/2相消。这里也可改成直接调用已有 `doubleCoframe_Rm_screen`，其名为k的参数没有null前提，可直接取任意v；只是代码路径选择，不是数学强化。

## 基准一套真实dual frame的trace

只构造M的实际k/l/e Gram，均由已有 `nullPointK_g_zero`、l-null/cross/screen配对及Minkowski.finrank_E4消费。`M.null_dual`给b=(k,l,e)、b′=(−l,−k,e)。不重复构造N的一套dual。

对实际线性算子 `N.riemOp P v v − M.riemOp P v v` 调一次 `dual_trace (m:=3)`；`LinearMap.trace ℝ E4`是实际线性映射，所以map_sub给actualRicci差。由已有actualfirstJet.1的N.gP=M.gP及M.symm，将每个真实metric pair转换为同一ΔRm。两个null项的符号必须保留：

`δRic=−ΔRm(k,v,v,l)−ΔRm(l,v,v,k)+Σi ΔRm(ei,v,v,ei)`。

它们分别已证为零，screen求和即得到traceQ/traceL两项。没有把Ricci trace关系作为输入，也没有将不同N/M的metric外层配对混用。

准确API：`Geometry/Frame.lean:70 dual_trace`、`:113 LorentzMetric.null_dual`；`MetricJetComparison.lean:62 Rm_sub_of_firstJet`；`DoubleCoframeMetricJets.lean:103 doubleCoframe_metric_secondJet`和`:122 doubleCoframe_Rm_screen`；`Curvature.lean:114/125 riemOp/ricci`；mathlib `LinearAlgebra/Trace.lean:75 LinearMap.trace`。

## 可实施顺序与边界

可先生产尝试actual Hessian及零方向→actual2jet→一般Rmvv块，再验cross/screen，最后验一次dual_trace消费者。草稿所有proof为具体候选代码，但section include、nested Fin.cons求和、map_sub与pair转Rm等仍需真实Lean elaboration/内核检查；未以无sorry文本冒充已验。

本稿保留实际N/germ/P域前提；不证明N存在，不扩展新局部度规的定义域或构造全局时空，不证明全轴Ric<0、Good、双门、任何global H/N或最终G2/V。root独立推进open-subtype工厂，未在此重复。新goal保持原OPEN状态。
