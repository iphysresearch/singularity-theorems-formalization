# SG-00 环境与库能力记录

日期：2026-10-28（Asia/Shanghai）。全部为本机实际命令输出；原始日志见 `logs/`、`env/`。

## 1. 项目与 Git

- 目录：`/home/disk/lean-work/Prove2Me-SingularityLab`。启动时**不是** Git 仓库（`git status` → `fatal: not a git repository`）。
- 启动包 `SHA256SUMS` 全部 14 项 `OK`（`sha256sum -c`，exit 0）。基线提交内容的复核：`logs/SG00_starter_sha256_check.log`（`git archive b3f0a0c` 解出后 `sha256sum -c`，exit 0）。
- 本轮在此目录 `git init -b singularity-lab`；仓库级本地身份 `cc-SingularityLab (local)`；**无 remote**。
- 基线提交 `b3f0a0c`：原样导入启动包（未改动）。

## 2. 候选旧工程（只读核对）

| 项 | `Prove2Me-AtlasV` | `Prove2Me-Kerr` |
|---|---|---|
| 性质 | `Prove2Me-Kerr` 仓库的 git worktree（`.git` 文件指向 `Kerr/.git/worktrees/Prove2Me-AtlasV`） | 主仓库 |
| HEAD / 分支 | `252abb3e84dda791bca031e8de4020451e561e75` / `atlas-v` | `7c2796ac9ece4fadf6dfbb41c6dd3f390a89ac41` / `atlas-ii` |
| 工作区 | 有未跟踪 release/任务书文件（未触碰） | 有已修改/未跟踪文件（未触碰） |
| `lean-toolchain` sha256 | `7bc3447c…62e3`（`leanprover/lean4:v4.33.1`） | 同左，字节一致 |
| `lake-manifest.json` sha256 | `1cdc2175…923f` | 同左，字节一致 |
| `lakefile.toml` sha256 | `a33f711a…49e1`：顶层 `leanOptions = { autoImplicit = false }` + `moreLeanArgs` | `677b5fee…14fb`：仅在 `[package]` 表下写 `-DautoImplicit=false`（AtlasV 注释称随 Lean v4.33.1 附带的 Lake——实测版本 `Lake 5.0.0-src+819816b`——不读该表） |
| `.lake/packages` | 符号链接 → `Prove2Me-Kerr/.lake/packages` | 实体目录 |

原始命令输出（事后只读重跑，带时间戳）：`logs/SG00_atlas_readonly_check.log`。
`git worktree list` 另显示 AtlasIII/IV/VI/LightBending/Kerr-parity 工作树；均未读取或写入。
`Prove2Me-Kerr/credentials.json` 存在，**未读取**。

**差异记录**：两者依赖锁定（toolchain + manifest）完全一致；仅 lakefile 中 autoImplicit 的写法不同。本项目采用 AtlasV 的顶层 `leanOptions` 写法。

## 3. 完整锁定版本（来自 manifest 原文，非推测）

| 包 | rev | 包目录 HEAD（实测） | dirty |
|---|---|---|---|
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` | 同 | 0 |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | 同 | 0 |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | 同 | 0 |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` | 同 | 0 |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | 同 | 0 |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | 同 | 0 |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` | 同 | 0 |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | 同 | 0 |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` | 同 | 0 |

历史记录前缀 `0df444a3` 与实测完整 SHA 一致。

## 4. 本项目锁定配置

- `lean-toolchain`：从 AtlasV 字节复制。
- `lake-manifest.json`：从 AtlasV 复制，**唯一改动**为根包名 `Prove2MeKerr` → `SingularityLab`（`env/manifest_diff_vs_atlasV.txt`）。所有依赖 rev 不变。
- `lakefile.toml`：新写；`name = "SingularityLab"`、顶层 `leanOptions = { autoImplicit = false }`、`moreLeanArgs`/`moreServerArgs = ["-DautoImplicit=false"]`、唯一 `lean_lib SingularityLab`、mathlib `rev` = 完整 SHA。
- 哈希：`env/config_sha256.txt`（toolchain `7bc3447c…`，manifest `d9fd5e80…`，lakefile `ccdf8625…`）。
  - 2026-10-28（SG-02 补注）：上行 lakefile 哈希 `ccdf8625…` 为**历史值**（对应 SG-01 审阅输入时的 lakefile）；当前 lakefile 为 `c1652b5f…`（仅注释差异，`logs/run3` 已认证）。当前三项摘要见 `env/config_sha256_current.txt`；原 `env/config_sha256.txt` 保留不改。
- 依赖缓存：`cp -a --reflink=auto` 从 `Prove2Me-Kerr/.lake/packages` 复制成**本项目独立实体拷贝**（8.7G，非符号链接；`logs/SG00_copy_packages.log`），复制后 9 包 HEAD 与 manifest 一致、dirty=0（`logs/SG00_package_revs_after_copy.txt`）。旧项目无写入。
- 未运行 `lake update`；未升级 Lean/Mathlib；未清理任何旧缓存。

## 5. 工具版本（项目目录内，elan 依 `lean-toolchain` 覆盖）

```
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Lake version 5.0.0-src+819816b (Lean version 4.33.1)
```

（elan 全局默认为 v4.35.0 stable，见 `env/SG00_elan_global.txt`（在 `/` 下运行 `elan show`）；本项目内被 `lean-toolchain` 覆盖为 v4.33.1，见 `env/SG00_versions.txt`。）

`lake build --no-build Mathlib` → `All targets up-to-date (8705 jobs)`，exit 0：拷贝的 Mathlib 构建产物被接受，不重建（`logs/SG00_lake_nobuild_mathlib.log`）。

## 6. `autoImplicit=false` 生效证据

`SingularityLab/Env/AutoImplicitOff.lean` 是库的一部分：
- `run_cmd` 读取 `Lean.Elab.autoImplicit` 选项，若为 true 则 `throwError`；
- `#guard_msgs` 断言 `example : x = x := rfl` 产生 “Unknown identifier `x` … autoImplicit option is set to false”。

`lake build SingularityLab` 构建该模块成功（exit 0）→ 构建时选项确为 false。
负对照：同一文件用不带 lakefile 选项的 `lake env lean` 编译，两项检查均失败（exit 1），说明检查有区分力（`logs/<run>/autoImplicit_negative_control.log`，由 `scripts/sg01_verify.sh` 生成并要求 exit=1）。

## 7. 锁定源码能力表

范围：`.lake/packages/mathlib/Mathlib`（rev `0df444a360eaa60ab8c11dca51a86af692955474`）全部 `*.lean`；Atlas 为只读检索。
证据：
- 检索脚本 `scripts/sg00_capability_scan.sh`（GNU `grep -rlE --include=*.lean`；逐模式记录 argv、退出码、命中文件数、前 15 个路径）→ `logs/SG00_capability_scan.log`。
  （开发期探索用的 `rg` 是 Claude Code 会话内的 shell 函数，脚本环境中不存在，故最终证据统一用 GNU grep 重跑。）
- 声明名存在性探针 `env/SG00_NameProbe.lean`（`(← getEnv).contains n`）→ `logs/SG00_name_probe.log`。
- 正面条目中的 API 名称另由本项目实际编译使用（`lake build` 成功）。

**措辞约定**：“未定位”只表示“按所列检索模式在锁定源码中未找到可直接复用的接口”，不是“库中不存在任何等价物”的证明。

| 能力 | 精确文件 / 声明 | 直接可用？ | 缺失的桥 |
|---|---|---|---|
| 一元导数 | `Mathlib/Analysis/Calculus/Deriv/Basic.lean`：`HasDerivAt`、`HasDerivWithinAt`、`hasDerivAt_deriv_iff` | 是（SG-01 使用） | — |
| C^n ↔ deriv | `Mathlib/Analysis/Calculus/ContDiff/Deriv.lean`：`contDiff_succ_iff_deriv`、`ContDiff.continuous_deriv`、`contDiff_infty_iff_deriv`、`ContDiff.iterate_deriv` | 是（SG-01 使用前二者） | — |
| 区间积分 / FTC | `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`：`intervalIntegral.integral_eq_sub_of_hasDerivAt`、`intervalIntegral.integral_hasDerivAt_right`；另 `intervalIntegral.integral_mono_on`、`intervalIntegral.integral_nonneg`、`intervalIntegral.integral_add_adjacent_intervals` | 是（SG-01 使用） | — |
| 单调性 / 中值 | `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`：`antitoneOn_of_deriv_nonpos`、`monotoneOn_of_deriv_nonneg`、`exists_hasDerivAt_eq_slope`；`Mathlib/Analysis/Calculus/MeanValue.lean`：`image_le_of_deriv_right_le_deriv_boundary` | 是 | — |
| 介值 | `Mathlib/Topology/Order/IntermediateValue.lean`：`intermediate_value_Icc'` | 是（SG-01 使用） | — |
| ODE | `Mathlib/Analysis/ODE/PicardLindelof.lean`：`IsPicardLindelof`；`Mathlib/Analysis/ODE/ExistUnique.lean`：`ODE_solution_unique`；`Mathlib/Analysis/ODE/Gronwall.lean`：`norm_le_gronwallBound_of_norm_deriv_right_le` | 是（向量值一阶 ODE） | 矩阵 Riccati / Jacobi 方程需组装为一阶系统 |
| 流形 / 切丛 / 积分曲线 | `Mathlib/Geometry/Manifold/IsManifold/Basic.lean`：`IsManifold`、`TangentBundle`（l.1067）；`Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean`：`IsMIntegralCurve`；`.../IntegralCurve/ExistUnique.lean`：`exists_isMIntegralCurveAt_of_contMDiffAt` | 是（一般光滑流形） | 测地线需切丛上的测地流 |
| Riemann 度规（正定） | `Mathlib/Topology/VectorBundle/Riemannian.lean`：`Bundle.RiemannianMetric`、`Bundle.RiemannianBundle`；`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`：`IsRiemannianManifold`；`.../Riemannian/PathELength.lean`：`Manifold.pathELength` | 仅正定内积 | 伪 Riemann / Lorentz 度规：模式 `pseudo-?riemannian|semi-?riemannian`、`lorentz`、`spacetime` 均 0 文件；`minkowski` 的 15 个命中为 Minkowski 不等式/数的几何等，非时空 |
| 二次型符号 | `Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`：`sigPos`、`sigNeg`（根命名空间，probe 确认 `sigPos`） | 代数层 | 需桥接到切空间逐点度规 |
| 联络 | `Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Basic.lean`：`CovariantDerivative`、`IsCovariantDerivativeOn`；`.../Torsion.lean`：`IsCovariantDerivativeOn.torsion`；`.../Metric.lean` l.85：`derivMetricTensorAux`（位于 `namespace CovariantDerivative` 段内的 section 变量下，完整限定名 probe 未确认） | 部分 | 模式 `levi-?civita`、`christoffel` 0 文件：未定位 Levi-Civita 存在唯一性 / Christoffel |
| 曲率 | 模式 `curvature` 唯一命中为 `MeasureTheory/Measure/Doubling.lean` 的注释；`ricci`、`sectional` 0 文件；`Riemann[A-Z_ ]` 22 文件均为 Riemann ζ/Riemann 和/Riemann 映射 | 否 | 未定位 Riemann/Ricci 曲率张量 |
| 测地线 | 模式 `geodesic` 3 文件（Quiver arborescence、Nielsen–Schreier、上半平面不动点），均非微分几何测地线 | 否 | 测地方程、最大定义区间、完备性未定位 |
| Jacobi 场 / 共轭点 / 焦点 | `jacobi ?field` 0 文件；`conjugate point|focal point` 唯一命中为单位圆盘复共轭（`Analysis/Complex/UnitDisc/Basic.lean`） | 否 | 未定位 |
| 因果结构 | `timelike|lightlike|null ?cone|light ?cone|causal ?curve`、`achronal|horismos|cauchy surface|globally hyperbolic` 均 0 文件 | 否 | 未定位 |
| 极限曲线 / Raychaudhuri / Riccati | `limit curve|inextendible|inextensible`、`raychaudhuri`、`riccati` 均 0 文件 | 否 | 未定位 |
| 测地完备性 | `geodesically complete|geodesic completeness|incomplete` 13 文件均为无关用法（序、Gödel、tactic 等） | 否 | 未定位；`Incomplete` 须在真实最大测地线上定义 |

Atlas（`Prove2Me-AtlasV/Atlas`，只读，同一脚本）：
- `Atlas/Core/Basic.lean`：`abbrev Metric (n) := Fin n → Fin n → Pt n → ℝ`、`christoffel`、`ricci`、`ricciOf`、`metricMatrix`——**单坐标图分量公式**，不是抽象流形上的张量。`Atlas/Transport/Connection.lean`：`structure MetricData`。
- 同一脚本下 `geodesic`、`jacobi ?field`、`conjugate point|focal point`、`raychaudhuri`、`riccati`、`achronal|horismos|…`、`limit curve|inextendible|…`、`geodesically complete|…|incomplete` 均 0 文件；`timelike|…` 3 文件、`levi-?civita` 3 文件、`christoffel` 38 文件、`ricci` 60 文件（坐标分量层）。
- 结论：Atlas 可作为曲率约定/分量计算的参照；SG-01 不导入 Atlas。

## 8. 公理与禁项

批准公理闭包 `{propext, Classical.choice, Quot.sound}`；审计脚本 `audit/SingularityLabAudit.lean` 对所有 `SingularityLab.*` 常量用 `Lean.collectAxioms` 判定，越界即失败。
源码禁项扫描：`scripts/lean_source_scan.py`（先剔除嵌套块注释、文档注释、行注释与字符串字面量，再按记号检查 `sorry|admit|sorryAx|axiom|opaque|unsafe|implemented_by|extern|native_decide|#exit` 及任何以 `autoImplicit`/`relaxedAutoImplicit` 结尾的 `set_option`），覆盖库与审计源码；自检见 `logs/SG01_scanner_selftest.log`。
