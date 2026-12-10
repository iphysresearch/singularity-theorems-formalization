# 实际 intrinsic 焦后类时连接与统一法向边界界（2026-11-24）

数学源码 `3a1ab3626cffad3bff46a4cad516452f42d30b08`，基 `0d0ace13`；新增7生产模块、1消费者审计，共1098行，全部进入 `SingularityLab.lean`。本块14项同源码检查全部PASS，root9204。结合前两块14+5模块，当前累计26新A模块已入根并逐块通过non-fresh内核检查。A的**实际指定端点post-focal连接和闭陷俘面固定尺度法向界**已证明；A的全局HP核心仍OPEN。B一般实际同一时空witness保持PROVED；V FINAL_OPEN。原 A∧B∧V goal ACTIVE，不缩小或标记完成。

## 已证明的核心行为

从一个实际 `C2FocalTimeCertificate F`、同一实际null-normal曲面 `hσ`、仅当前初始法向的未来条件 `hfut`，以及指定 `b∈normalDom`、`F.t₁<b`，现在构造出从原曲面变分点到**该指定** `normalGeo(b)` 的实际未来类时连接。Chron按原定义为有限分段C¹未来类时曲线；每段真实C¹、实际图源/速度/负密度及精确端点都经过证明，角点不假设导数匹配。

给同一实际 `C2EmbeddedCarrierChart Z σ u₀`，这个指定点属于实际 `C2IFut Z`，不在 `C2EFut Z`，也不在拓扑 `frontier (C2JFut Z)`。EFut与frontier没有被宣称相等；两个退出结论分别由IFut及其实际开放/因果包含推出。无whole-ray单/双图覆盖、无affine-transition、无SG40 provider、无TLPiece/Chron provider、无GH/Cauchy条件进入公共结论。

随后用此前从真实紧归一化方向总空间/连续负θ构造的 ε>0，得到同一紧陷俘面、同一全局固定仿射尺度上的共同 B=2/ε。每条真实法向射线要么具有 ≤B 的有限未达到最大域LUB，要么在其**实际域内**所有 b>B 都进入同一carrier的IFut并退出EFut。EFut或frontier(JFut)成员沿这些法向射线的参数均≤B；在显式因果完备性反设下，所有实数b>B均属于真实域且满足退出结论。这里仍未证明任意边界点由这些法向射线覆盖。

## 公共定理与全部输入

全部几何使用同一 `LorentzSpacetimeC2 E X`，E为有限维实赋范空间，X为Hausdorff、第二可数、具有实际光滑atlas的流形。局部结论使用 d>0、σ/ell/u₀/frame u/J 与实际SG34 certificate类型；四维和紧陷俘面只在uniform消费者中使用。

公共完整命名前缀：`SingularityLab.Geometry.LorentzSpacetimeC2.`。

- `C2FocalTimeCertificate.chron_after_specified_b`：输入实际F、实际 `IsNullNormalSurfaceAt S σ ell u₀`、ONE `S.IsFutureVecC2 (σ u₀) (ell u₀)`、指定b的实际normalDom成员关系和F.t₁<b；结论∃δ>0，对全部非零|s|<δ有实际Chron。F保留实际nullFrame、正focal时间及由SG34构造的actual negative-index结果。没有对每个±法向的future要求。
- `C2FocalTimeCertificate.mem_ifut_after_specified_b`、`not_mem_efut_after_specified_b`、`not_mem_frontier_jfut_after_specified_b`：再给同一 `C2EmbeddedCarrierChart Z σ u₀`，使用parameterOpen/image_eq把真实非零小参数起点放回同一Z。没有独立surface witness替换，也不把图代表相等当作物理点相等。
- `C2EmbeddedFutureTrappedSurface.uniform_fixedScale_exit_or_finite_end`：输入实际紧嵌入未来陷俘面D、`Module.finrank ℝ E=4`、actual `S.C2RicciConvergence`；给共同ε>0及上述真实finite-max-domain-LUB或全部实际域内b>B退出的二择一。Ricci convergence是明确数学假设，不是本块给任意度规证明的控制。
- `...uniform_fixedScale_horismos_parameter_bound`、`...uniform_fixedScale_frontier_parameter_bound`：完全相同D/四维/Ricci假设；分别对actual EFut和actual frontier成员给b≤B，范围仅为构造的实际固定尺度normal rays。
- `...uniform_fixedScale_exit_of_complete`：额外显式 `S.C2IsCausallyComplete`，仅用于完备性反证内部：实际最大future-null geodesic的域等于univ，故所有实数b>B都在域且IFut/EFut退出。没有在其余定理中暗用b∉Dom时的任意总函数值。

`C2IntrinsicPostFocal.lean` 与 `C2FixedScaleHorismosExit.lean` 的实际声明节在本文件末尾逐式收录；消费者 `audit/C2IntrinsicPostFocalCheck.lean` 实际读取类型并检查公理。

## 七模块定理矩阵与控制状态

| 模块 | 已证内容 | 状态/剩余外部输入 |
|---|---|---|
| `C2ThreeBlockProfileRestriction` | 从ONE actual SG39 `Q=famSecond(surfFam)` 和negative SI构造显示的global ν，证明所有active cell的OPEN系数等式/CLOSED积分差 | PROVED；需要真实SG39 V₁/V₂/C1/屏边界、负SI、小head source和真实两strict grids。所有这些在intrinsic proof由F和实际细分构造 |
| `C2FiniteCanonicalFamilies` | 为ONE完整列表同时构造所有Le_i/ν_i/ρ_i，实际source、C0/C1/HasDeriv、中心γ germ、共同κ=-avg/4的实际famDensity及精确首点 | PROVED；one actual nullFrame/negative-index与实际grid source输入由上游提供。不存在独立未实例化phase、margin或curve provider |
| `C2FiniteCanonicalCompatibility` | 同一globalν的接点值相等、同一物理n的actual trD对应；actual raw joint连续性；ONE初始future推出全部canonical中心future配对 | PROVED；EqOn/germ输入是上一构造的实际结论，hsrc来自相同actual grids，最终路径中均已消除 |
| `C2FiniteRepairedChron` | 闭σ盒上从实际相位连续性构造环境连续性与overlap/mismatch C0；first Δ0恒0；逐段真实非线性修复/TLPiece/精确node，有限交δ和Chron | PROVED CONDITIONAL ANALYTIC CONSUMER；其source/HD/C1/负密度/future/Δo(s²)全部在intrinsic proof中用实际构造实例化。无TLPiece/Chron作为输入 |
| `C2IntrinsicJunctionInputs` | 从实际raw接点、实际连续性、同ν/同n/trD得全部真实Δ_i=o(s²)；最后canonical node对ALL s精确等于指定γ(b) | PROVED；physical equality不是仿射坐标近似。ν_i(b)=ν(b)=0与raw_last(s,b)=γ(b)及实际源保证最后端点 |
| `C2IntrinsicPostFocal` | 上述minimal-input指定b的actual Chron/同carrier IFut/EFut及拓扑frontier退出 | PROVED；不再要求旧 `C2FocalSG40Provider`。实际小τ、两strict atlas分段、globalν、全部cell、future/Δ/闭盒修复和首末等式都在证明中构造 |
| `C2FixedScaleHorismosExit` | 同一D、同一global affine scale的共同界/真实finite LUB或post-bound退出、EFut和frontier参数界、显式完备性反设消费者 | PROVED；D/四维/实际Ricci为经典几何输入，最后一条另用actual causal completeness。generator coverage/compactness/HPcore不在结论中 |

κ只对一个指定normal ray与指定b的有限变分族在全部cells共用；它不被当作跨所有q/b的统一变分余量。跨整个紧归一化方向空间统一的是实际ε与固定仿射B。global连续尺度不被微分，每点需要的C¹normal extension/parallel partner按已验构造产生。

## 实际总装与正则性处理

F.negative_index给w=Σ F.c(a)*u(a)、同一ray上的实际V₁/V₂及屏正交/初末边界/negative SI。仅一个初始future条件产生整域实际future/null/非零和真正小head τ∈(0,F.t₁)。分别对[τ,F.t₁]、[F.t₁,b]用实际γ连续性构造strict finite atlas subdivisions；head+[两grids]作为ONE列表，所有段长>0。

实际globalν(t)=¼∫₀ᵗ(Q−avg)，avg=2SI/b<0，ν0=νb=0。每cell的ν_i是构造出的global C¹延拓，值等于同一ν，导数可在τ/F.t₁处跳变；Le_i是同一实际parallel null partner的chart代表延拓，实际g(Le_i,deriv(eγ))=-1。所有support之外光滑性用真实零germ证明。真实inverse-chart曲线求导给显式速度；共同Peano余量是actualmetric密度估计，不是抽象index符号的替代。

raw family在人工接点相同，在τ处实际head_aux相同，在F.t₁处由V₁=V₂相同；同ν节点值与actual trD构造Δ=o(s²)。修复使用β=(b_i−t)/(b_i−a_i)，显式相位误差≤(1+abs((b_i−a_i)⁻¹))*normΔ，实际紧相位像的Lipschitz常数使负密度保留至少一半。first previous=C₀使Δ0=0，其余anchor是前一RAW cell右端，不累计误差。actual closed-overlap缩小+有限交得到共同δ；每段C¹future timelike，实际PW连接精确到指定γ(b)。

uniform消费者从同一 `D.fixedScaleExpansionPoint_spec` 取真正carrier chart CP；聚焦ell与该spec的ell₀仅在初始点具有同一 `fixedScaleNormalMap` 值，这已足以转移ONE future初值。没有声称两个normal extensions在全部点相同。actual hgeo/hdom把intrinsic结果转回同一全局固定尺度ray/domain。

## 仍需完成的全局链

1. **实际所有边界点的覆盖/初始法向性**：从任意y∈EFut(D.carrier)的真实有限PW因果witness，证明整条witness achronal，再得到一个actual maximal future-null geodesic image；其初始向量必须对同一真实嵌入曲面正交，最后按实际正尺度归一化为q。y在carrier的reflexive分支须独立处理，不能伪造非零constant causal curve。初始normality仍是独立C²几何证明义务。
2. **实际联合流连续与紧性**：在实际intrinsic归一化紧方向总空间×[0,B]上证明maxGeo联合连续。不能假设preferred-chart向量坐标或chosen patch全局连续；要用真实tangent bundle localTriv和已有C2局部flow等式。由coverage、uniform退出和实际compact image再证明horismos紧性/closedness。
3. **忠实trapped-set/HP核心**：原surface不能直接假设achronal。须构造HP实际trapped set并证明对应compact causal disconnection。p.538仍缺实际C² ChronStrong、双侧近最大长度受控曲线/全双侧maximal causal line与CauchyHorizon相关链；单侧past boundary trace不能排除未来区间的任意共轭对，timelike line必须全段lengthMax而非仅achronal。
4. **原三支与时间对偶**：闭陷俘面支在本块达到normal-ray统一退出；reconverging cone须覆盖原文全部null rays；紧类空超曲面须真实同一嵌入/图/cover。actual revC2构造已有，但完整causal/PW/geodesic/conjugacy反向API仍需完成。非紧Cauchy面仅用于含该原假设的独立Penrose子定理，不加入HP原假设。
5. **实际不完备与最终V**：忠实A总定理/真实有限最大仿射端点还须由全局反证闭合。未将local焦点或normal-ray退出命名为完整Penrose/HP。仅A与B都完成后，才在同一源码提交执行最终隔离干净构建和fresh全依赖检查。

P-03状态：Q2实际曲面变分/显式timelike correction/指定端点post-focal Chron已证；Q3的实际有限atlas→global Chron接口已证，但HP global continuation/core仍OPEN；Q4紧方向/连续θ/ε/固定affine焦界及normal-boundary参数界已证，full coverage/compacthorismos仍OPEN；Q5真实Cauchy projection与最终因果矛盾仍OPEN。SCC/WCCC/EFE/MGHD不在本块新增结论中，未宣称任何物理发展或曲率爆破结果；原剩余链见SG_REMAINING_CHAIN。

## B、witness、控制与验证

B源 `94884642` 的一般 `BounceWindow.actual_goalWitness : P07PlusGoalWitness` 与实际有限最大仿射端点保持PROVED，并在本源码消费者中实际消费。同一实际连通四维smooth Window承担全部H/New/¬Old、两类完整测试分别非空、同一TL16真实负Ricci和冻结平均补偿；所有null测试/起点/双向平均由actual NCC覆盖。冻结Spec SHA `b26d46d1bdff89e241c6686f33a14dbcdf65b7508ed4aafe61fae4f0156c474e` 不变。旧更强双类负补偿证书未宣称，未用独立witness替代同一时空见证。B细列仍见 `P07PLUS_BOUNCE_GOAL_REPORT_20261124.md`。

原Minkowski controls和旧future/Cauchy premise反证全部保留，未把控制模型视为真实奇性/EFE解。全部七新增生产模块真实入root。14项同提交检查均rc0/完整性PASS：root9204，504 production/audit源码扫描0 findings、新公共消费者/旧反证回归/冻结witness/actual B回归、全库11830 constants / 9046 public，仅 `{propext, Classical.choice, Quot.sound}`，7新模块各自non-fresh kernel PASS。722项清单一致，SHA `1cdf86bbf352546ac992241af1807f87bf7b4901524a78604fe674a188505ceb`；实际argv/rc/HEAD/清单见 `logs/intrinsic_postfocal_checkpoint/receipt.json`。前19模块保留各自精确通过记录且源码未变。语义记录 `logs/intrinsic_fixed_scale_semantic_review.md` 明确作者自检与root frontier消费者独立阅读的范围，不冒充最终V独立总验收。

全部源检查命令显式 `lake env lean -DautoImplicit=false <file>`；14项统一检查均经独占 `bash scripts/sg_scoped_verify.sh <unique-tag> <command>`。包括 `lake build SingularityLab`、`python3 -I scripts/sg_abv_source_scan.py ...`、5个消费者/回归/全库Lean检查，以及逐个 `lake env leanchecker SingularityLab.Geometry.<newModule>`；精确14条在回执展开。所有失败run原样保留：scalar外层let/alias、finite-family alias与dite、compat comma、uniform hgeo alias均经新tag修正重验；intrinsic完整主证明首次source已过，加入topological-frontier消费者后source_r2及module通过。未清缓存/未改环境/未写其他工程/未执行final isolated/fresh。

## 实际 Lean 声明

以下省略proof但逐字保留生产声明；局部上下文为上述S/E/X以及d>0、σ/ell/u₀/frame u/J。所有定理位于完整前缀 `SingularityLab.Geometry.LorentzSpacetimeC2.`。

```lean
theorem C2FocalTimeCertificate.chron_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      S.C2Chron (σ (u₀ + s • ∑ a, F.c a • u a)) (normalGeo S σ ell u₀ b)

theorem C2FocalTimeCertificate.mem_ifut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) : normalGeo S σ ell u₀ b ∈ S.C2IFut Z

theorem C2FocalTimeCertificate.not_mem_efut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) : normalGeo S σ ell u₀ b ∉ S.C2EFut Z

theorem C2FocalTimeCertificate.not_mem_frontier_jfut_after_specified_b
    (F : C2FocalTimeCertificate (S := S) d σ ell u₀ u J)
    (hσ : IsNullNormalSurfaceAt S σ ell u₀)
    (hfut : S.IsFutureVecC2 (σ u₀) (ell u₀)) {b : ℝ}
    (hbD : b ∈ normalDom S σ ell u₀) (htb : F.t₁ < b)
    {Z : Set X} (CZ : C2EmbeddedCarrierChart Z σ u₀) :
    normalGeo S σ ell u₀ b ∉ frontier (S.C2JFut Z)
```

```lean
theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_exit_or_finite_end
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      (∃ T : ℝ, IsLUB (D.fixedScaleNormalDom q) T ∧
        (∀ t ∈ D.fixedScaleNormalDom q, t < T) ∧ T ≤ 2 / ε) ∨
      (∀ b ∈ D.fixedScaleNormalDom q, 2 / ε < b →
        D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier ∧
        D.fixedScaleNormalGeo q b ∉ S.C2EFut D.carrier)

theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_horismos_parameter_bound
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b ∈ D.fixedScaleNormalDom q,
        D.fixedScaleNormalGeo q b ∈ S.C2EFut D.carrier → b ≤ 2 / ε

theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_frontier_parameter_bound
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b ∈ D.fixedScaleNormalDom q,
        D.fixedScaleNormalGeo q b ∈ frontier (S.C2JFut D.carrier) → b ≤ 2 / ε

theorem C2EmbeddedFutureTrappedSurface.uniform_fixedScale_exit_of_complete
    (D : C2EmbeddedFutureTrappedSurface S) (hdim : Module.finrank ℝ E = 4)
    (hRic : S.C2RicciConvergence) (hcomplete : S.C2IsCausallyComplete) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : S.c2NormalDirectionSet D.carrier,
      ∀ b : ℝ, 2 / ε < b →
        b ∈ D.fixedScaleNormalDom q ∧
        D.fixedScaleNormalGeo q b ∈ S.C2IFut D.carrier ∧
        D.fixedScaleNormalGeo q b ∉ S.C2EFut D.carrier
```
