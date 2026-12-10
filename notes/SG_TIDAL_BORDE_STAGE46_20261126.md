# Stage 46 — Borde 原文条件与同一 G2 光线的实际判定

2026-11-26 +08。**本子块通过；D2 整体及 D3、新最终 V 仍 OPEN。** HEAD 为 metadata 基线 `24674a2d8f2c3db298f2a36943311c8e216ef5ef`；本块源码尚待 checkpoint。原 ABV、G1/G2/G3 和旧 source V 按原哈希保留。

## 新声明与假设

新生产模块 `SingularityLab/Geometry/RadialWarpBordeFailures.lean` 已进入 `SingularityLab.lean`。22 个公开定义/定理的完整实际类型、行号、公理和源码哈希见 `logs/tidal_borde_stage46_actual_inventory_20261126.json`（SHA-256 `674a81ebbc5c3b858546725aa586afd28f4ad73d03680dfb3f7f5390ecc6fbd7`）；模块 SHA-256 `af094869d530eb3a11acefce1d027dd4ca66137ff30eabfde9a0559f5398059b`。

- `Borde1987RepeatedIntervals` 逐字保留 p.347 的量词次序：∀ε>0、∃b>0 先于 ∀t₁<t₂，左右闭区间、长度≥b、矩形中所有 u,v 的积分≥−ε。定义允许 a≤d，但正长度 b>0 与 d−a≥b 已推出 a<d；数学谓词与原文严格端点相同。
- `independentIntegral_uniform_negative_gap` 仅需 f∈L¹、全线积分 I<0；取 ε=−I/4，得到 R>0，任意 u≤−R、v≥R 的实际截断积分均<−ε。使用真正 `atBot ×ˢ atTop` 收敛，未把独立两端换成对称截断。
- `not_Borde1987RepeatedIntervals_of_negative_total` 取原条件给出的两个非空闭区间的合法端点，与该统一严格界相矛盾。无需任何更强收敛或 positivity 假设。
- 同一 `G2Strict.negativeNullLine` 的 actual complete/maximal、L¹、负总量已实例化；`negativeNullLine_Borde_failure_and_actual_focusing` 同时交付原重复条件失败、原先预定 six-matrix 负证书和这条实际线的共轭点。没有换成 G1 wave 或 Bounce。
- p.345–346 Focusing 1、p.351–352 Focusing 3(a)/(b) 的积分谓词分别定义。保留 t₀≥t₁ / t₀>t₁ 的差别、n/t₁ 门槛、3(b) 的区间位置量词 q>t₁，以及所有≥等号。通用否定用连续且处处严格负的 f；3(b) 另需 n>0。
- `negativeNullLine_all_affine_scales_Borde_half_failure` 覆盖每个实际起点 a、任意非零仿射速度 α、任意 F1 参数起点 start；实际密度为 α²r(αt+a)，连续且严格负。另有 actual 完整仿射 geodesic 声明。α=±1 的逐起点两取向结果亦独立导出。半线结论不借全线负总量代推。

原文 PDF 已目视核对印刷 p.345–347、351–353（PDF4–6、10–12，页码 1-based）。全文 15 页/771467 字节，SHA-256 `eaad26506a4f856b162eeb04806f3556f66e22d669051d5984ad393d42d35e27`。完整原谓词及23项冻结比较范围见独立读取的 `SG_TIDAL_D2_INDEPENDENT_BORDE_PRIMARY_20261125.md` 和 `SG_TIDAL_D2_INDEPENDENT_FROZEN_COMPARISON_20261125.md`。

## 检查与真实退出码

每条命令均通过唯一新 tag 的项目互斥 harness，源清单 pre/post 相同且相应 external integrity PASS：

| Run | 实际命令 | rc | 范围 |
|---|---|---:|---|
| tidal_borde_repeated_r2 | `lake env lean -DautoImplicit=false SingularityLab/Geometry/RadialWarpBordeFailures.lean` | 0 | 首个独立端点/闭区间反证 |
| tidal_borde_half_r3 | 同上 | 0 | 新三个半线谓词与两取向实际 Ricci |
| tidal_borde_root_metric_r1 | `lake build SingularityLab.Geometry.MetricHomothety SingularityLab` | 0 | Borde 首次根导入；另编译 D3 metric 工具块 |
| tidal_borde_allscales_r1 | `lake build SingularityLab` | 0 | 增加全部非零仿射尺度 |
| tidal_borde_consumer_r4 | `lake env lean -DautoImplicit=false audit/Borde1987Check.lean` | 0 | 仅 root import，22 actual types/axioms、9 actual examples |

所有新声明仅依赖 `{propext, Classical.choice, Quot.sound}`。失败的 repeated_r1、half_r1/r2、consumer_r1/r2 以及未扩展前的 consumer_r3 均原样保存；本表不改写旧失败。最初直接执行未设 executable bit 的 wrapper 返回126、未启动 Lean；随后均以 `bash scripts/sg_scoped_verify.sh` 调用。未运行新增合同的最终隔离 build/fresh，旧最终 V 不作替代。

## 可主张范围与剩余链

p.347 的单线积分充分前提在这条 G2 光线上失败，但该线仍有实际共轭点；这是覆盖差异，不是反驳 Borde 结论，也未证明对 Borde 的严格推广。原同线 genericity 属其聚焦定理的另一个假设，未偷塞进积分定义。

p.353 的独立全局定理要求单连通、NCC、stable causality、无紧 achronal edgeless 三维 slice、一点过去 null cone 再会聚，结论是过去 null 不完备。仅根消费者调用本例既有 `not_nullRicciConvergence`，已足以否定其前提合取；未判断其余前提。该原 theorem 没有被换成单线 Focusing 2。

控制条件：通用分析引理显式依赖 L¹/负总量或连续/逐点负；这些条件在同一 G2 上都由既有实际度规定理证明，无新增 witness/provider。原 half-line 的 α<0 对应反时间方向，不称原时间定向下未来线。

D2 仍需 KR 原分段帽函数（含 δ 等号和任意平行方向）实际桥、同 I 的 II=0/未来完整 unit-TL 法向线、GS/FG/FK 精确触发判定、非紧 Cauchy 必要输入的实际排除或精确共同问题判定，以及 FG 的 S-ray 备注。D3 ALL-H/ALL-N 和实际负线/一般端点消费者仍需新检查；D1 独立意见处理中。更强 Penrose、SCC、WCCC 主张均未因本块新增。
