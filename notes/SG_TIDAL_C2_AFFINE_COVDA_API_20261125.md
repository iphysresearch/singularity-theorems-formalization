# 最小 C² affine β 协变导数候选

2026-11-25 +08。**NOT COMPILED / NOTES ONLY**。草稿 `notes/SG_TIDAL_C2_AFFINE_COVDA_20261125.lean.txt`，70行，SHA `285f3a6a90bdfc2cb201aafd8fb3d0a0a8f01111d86b28c7a7e303f93e3c6a56`，拟生产 `Geometry/C2AffineCovariant.lean`。本代理没有运行 Lean/lake/validator，没有修改production/root/audit/scripts/HEAD或旧回执，没有另开代理。后续Stage32回执不覆盖这个未来候选，除非root另以实际生产/新run纳入；历史txt始终NOT COMPILED。

目标：φ(s)=αs+β，γhat=γ∘φ，Vhat=V∘φ。对实际 C² S、真实 `CurveDiffAt γ (αs+β)` 与真实 `AlongDiffAt γ V (αs+β)`，证明 `S.covDA γhat Vhat s = α • S.covDA γ V (αs+β)`。输入是旧点实际正则性，不含所求导数/连接/框架字段。

## 精确接口与证明链

- `Along.lean:127 rep` 的定义为真实transition derivative作用于preferred-chart场。固定任意basechart e 后，`rep e γhat Vhat = fun r => rep e γ V (φ r)` 是**整函数**的定义相等，不从单点等值推导导数。草稿 `rep_comp_affine` 给这个整函数等式。
- `C2AlongDefs.lean:52 AlongDiffAt` 是固定 `chartAt E (γ t)` 下rep的真实DifferentiableAt。`AlongDiffAt.comp_affine` 用整函数composition和实际可微φ链式法则拉回；它只需hV，不需要γ可微或α非零。
- `Along.lean:159 CurveDiffAt` 明确包含preferred-chart坐标整函数在旧点的DifferentiableAt。取固定e=chartAt E(γ(φs))，旧曲线读图函数与φ复合是整函数等式hRead。
- Mathlib `Analysis/Calculus/Deriv/Comp.lean:107 HasDerivAt.scomp` 用于vector-valued外函数，其真实导数是hφ′•g′；代码用 `.scomp s hφ`，避免误用只适于scalar-valued外函数的`.comp`。hφ由id的const_mul/add_const给导数α。
- 两个真实HasDerivAt链式公式分别计算rep导数与固定读图速度。`C2Defs.lean:76 LorentzMetricC2.covD` 是deriv V+Γ(γ)(γ′)V；Γ速度槽为真实CLM，线性给α缩放，最后smul_add合并。未输入Γ的重参数化结论。
- 既有 `SG30Scale.lean:34 covDA_comp_mul` 只做β=0并由total-deriv affine规则给更强的无正则版本；新稿不重写它，使用当前任务明确要求的hγ/hV证明任意β的局部版本。实际已有 `SG29Reparam.lean:80 vel_comp_affine_local` 覆盖任意β；本稿不重复velocity证明。

## 最小公开候选和域/时间边界

四声明：`rep_comp_affine`、`AlongDiffAt.comp_affine`、`LorentzSpacetimeC2.covDA_comp_affine`、`covDA_comp_affine_on`。最后一个公开消费者保留旧真实D及 `hs : s∈φ⁻¹'D`，从实际hG.curveDiffAt和全D hV取得旧点正则性，没有假设D=ℝ或新域完备。

局部导数公式允许α=0以及α<0；它们都不自动给新geodesic/最大性/未来方向。若用于实际最大曲线，另外消费已存在 `IsMaximalSpacetimeGeodesic.comp_affine'` 的α≠0条件及真实preimageD；α<0的未来性要与revC2正确适配。此稿不扩展fullparallel frame、tidal、积分/六矩阵、reflection或新G2/H/N/端点；相关完整链仍OPEN。

实际参考源码SHA、读时HEAD及本稿/API/Snapshot的SHA均见独占snapshot/readback。proof写法未经Lean；特别是固定chart let包装、rw/simp elaboration或import可见性若需修复，必须在root的新生产run中据真实错误处理，不回写本历史草稿。
