# SG-29 §0 (P0) 收口：SG-28 SH null 控制对 §6 `RadialChainProps` 的真实消费

2026-11-08 +08。本件只记录 P0 补验；不计 SG29 新科学成果，不倒补 SG28 原包。

## 1. 缺口与补法

SG-28 原合同 §7 必选 SH null 控制（`SG28CtlHalf.controlSHNullCorner`）构造了同一实际 SH、
同一 `Φ/R/U`、`x = 0`、`z = λ(e₀+e₂)`、`y = 2λe₀`、两真实 null 径向、shift、非正比例与留域，
但严格长度由数值 `0 < 2λ` 与 SG27 输出得出，§6 `RadialChainProps` 未被实例化（REVIEW.md）。

P0 在**新模块** `SingularityLab/Geometry/SG29P0Spec.lean`（具名目标）与
`SingularityLab/Geometry/SG29P0.lean`（证明）补验。SG-28 源、规格、封存全部未改。

## 2. 具名目标（事前登记，先于证明）

`SG29Spec.SHNullRadialChainConsumption`：
`chart (chart.symm 0) = 0 ∧ ∃ ρ κ ro ri Φ ε, LocalComparisonAt SH chart chart_mem (chart.symm 0) ρ κ ro ri Φ ∧
RadialChainProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ ∧ 0 < ε ∧ ∀ lam, 0 < lam → lam < ε →
（x/z/y 留 U；x≠z；z≠y；logRel0 x z；logRel0 z y；实际 join 速度非正比例）∧ §6 返回
(链长=ρ_x(z)+ρ_z(y)；链长<ρ_x(y)；RelT(x,y)；TLPiece(radialC x y) 0 1；长度=ρ_x(y)；radialC x y 留 R)`。

`SG29Spec.SHNullChainReadings`：同实例读数 `ρ_x(z)=0`、`ρ_z(y)=0`、`ρ_x(y)=2λ`、链长 `0`。
读数与消费分名，严格比较只来自 §6 返回，不来自 0/2λ。

## 3. 真实记录

- C1（具名目标 + 精确类型，先于证明）：`d84c7ff`（`SG29P0Spec.lean` + root 追加 1 行 import）。
- 证明：`3ac85e1`（`SG29P0.lean` + root 追加 1 行 import）。
- 单文件 typecheck：`logs/sg29_dev/p0_typecheck4.*` rc=0，0 行输出。
- 模块 build：`logs/sg29_dev/p0_build.*` rc=0，`Built SingularityLab.Geometry.SG29P0`（8855 jobs）。
- root build：`logs/sg29_dev/root_build.*` rc=0（8990 jobs；含既有库 warning，未新增 error）。
- Expected：`audit/SG29Expected.lean` 两条 `example` 与目标精确同型，
  `logs/sg29_dev/p0expected_typecheck2.*` rc=0。
- 公理：`logs/sg29_dev/p0_axioms2.*` rc=0 —
  `shNullRadialChainConsumption` 与 `shNullChainReadings` 均
  `[propext, Classical.choice, Quot.sound]`，无额外公理。
- 正向依赖：`set_option pp.proofs true in #print …` 输出 2426 B
  （`/home/disk/lean-work/sg29_scratch/p0_dep.txt`，logs/sg29_dev/p0_dep.* rc=0），
  出现 `radialChainProps` 1 次、`localComparisonAt_exists` 1 次。

## 4. 全文自审：同一实例的输入→输出链

1. `localComparisonAt_exists SH chart chart_mem (chart.symm 0)` 给出 `ρ κ ro ri Φ` 与
   `hA : LocalComparisonAt`；`hA.1` 解构出 `ExpDomainProps/ExpLogProps/ExpRadialProps/ExpGaussProps`
   与内球包含 `hUR : U ⊆ R`。同一 `Φ, ro, ri` 也出现在 `hA` 的 §6 分量。
2. `hPWC := hA.2.2.2.2.2.1`、`hRM := hA.2.2.2.2.2.2.2.2`，经冻结的
   `radialChainProps hA.1 hPWC hRM` 得到 `hRC : RadialChainProps SH chart chart_mem (chart (chart.symm 0)) ro ri Φ`
   ——与 `LocalComparisonAt` 内部同一 `Φ`，不是另建数据。
3. 对 `lam` 给出实例假设：`hxU/hzU/hyU`（`mem_ballSet` + `norm_smul_wz_le/ev0_le`）、
   `hxz/hzy`（坐标第 0 分量的 `lam ≠ 0`）、`hrel0xz/hrel0zy`（`log_half`/`log_flat` 得
   `w_x(z)=λ(e₀+e₂)`、`w_z(y)=λ(e₀−e₂)`，`coneC0` 用 `η` 值）、`hnotprop`
   （`vel_radial_chart`/`vel_shift` 得左右速度 `λ(e₀±e₂)`，第 2 分量矛盾）。
4. 结论 `hRC x hxU z hzU y hyU hrel0xz hrel0zy hxz hzy hnotprop` 即 §6 的返回元组：
   strict、`RelT`、`TLPiece`、`properTimeC2 = logRho`、留 `ro` 均为该块输出。
   所有 have 均被最终元组或 §6 调用使用（`hρxz` 等读数只在 readings 定理内使用）。
5. 读数定理独立计算 `ρ_x(z)=0`、`ρ_z(y)=0`、`ρ_x(y)=2λ`、`nullChain` 长度 0
   （`logQ`/`logRho`/`spliceProps`/`properTime_shift`），不作严格比较来源。

## 5. 边界

- P0 不重做一般角点分析，不改 SG28 原包；原控制缺指定消费、C1/C2 时序、autosave 首 FAIL/缺原
  exit 等事实仍在 `notes/SG28_ERRATA.md`。
- P0 不是 SG29 唯一主目标；主目标另行开发。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+ OPEN。
