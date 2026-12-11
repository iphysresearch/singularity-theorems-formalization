# SG-26 验收条目索引（合同 `SG26_CONTRACT.md` SHA256 `2974c0ed87c7d35612ca8551901a8dfd6ae02dbe6a3433ec6ce6a93c02d0969d`；此后只按节号取）

| 合同节 | 义务 | C1 目标 | 状态 |
|---|---|---|---|
| §3 | 纯 expCurve/expPoint/expRead/endPair（同一 famC e 0 time-1） | `C2ExpDefs` | C1 typecheck rc0；身份检查字节同 C1 blob |
| §4.1–4.2 | 共同真实域 J×B×B、留图、测地、相读数共同 C¹、位置连续、expRead 联合 C¹ | `ExpCommonDomain` | Lean 证明，`sg26_run1` PASS（V e94af5f；M1 `00779b4` `expCommonDomain`） |
| §4.3–4.4 | expRead(x,0)=x、真实 Fréchet ξ+η、D_v=id、endPair shear 可逆 | `ExpZeroSection` | Lean 证明，`sg26_run1` PASS（V e94af5f；M1 `expZeroSection`） |
| §5 | 单射/D_v 可逆、双端点 C¹ log Φ、Φ(x,x)=0、局部唯一范围、DΦ=η−ξ | `ExpTwoPointLog` | Lean 证明，`sg26_run1` PASS（V e94af5f；M2 `351839f` `expTwoPointLog`） |
| §6 | 径向重标 [0,1] 与 1 的两侧邻域、t=1 真实导数 | `ExpRadial` | Lean 证明，`sg26_run1` PASS（V e94af5f；M3 `0b43a95` `expRadial`） |
| §6 | 初值 Jacobi、配对 t·g_x(u,v)、Gauss | `ExpGauss` | Lean 证明，`sg26_run1` PASS（V e94af5f；M3 `expGauss`） |
| §4–§6 | 主根（同一 ρ,κ,r,Φ） | `UniformLocalExp` | Lean 证明，`sg26_run1` PASS（V e94af5f；M3 `uniformLocalExp`） |
| §7.2 | 一般 chart 协调 | `ExpChartChange` | Lean 证明，`sg26_run1` PASS（V e94af5f；M3 `expChartChange`） |
| §7.1 | SH 正控 affine Exp/Φ=y−x/Dexp=id/η Gauss | `ControlHalfExp` | Lean 证明，`sg26_run1` PASS（V e94af5f；M4a `38175de` `controlHalfExp`） |
| §7.1 | SH 负控 1∉domC(0,e₁) | `NegativeHalfExpDomain` | Lean 证明，`sg26_run1` PASS（V e94af5f；M4a `negativeHalfExpDomain`） |
| §7.2 | strict C² 双图 c e₀ / c e₀+c² e₁、log 读回、Gauss 实例 | `ControlTwoChartExp` | Lean 证明，`sg26_run1` PASS（V e94af5f；M4b `89b3f08` `controlTwoChartExp`） |
| §7.3 | PW (0,πe₀) 真实 C¹/Fréchet、jPWpi、Dexp(e₂)=0 非单射 | `ControlPWExpKernel` | Lean 证明，`sg26_run1` PASS（V e94af5f；M4c `5976325` `controlPWExpKernel`） |

口径：只“统一局部指数反演/正常数据”；不称小球 geodesically convex、全局 inverse、局部因果比较、C² Chron/Caus/最大曲线类、push-up/角点/极限曲线、聚焦/三触发或完整 C² HP。P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+=OPEN；H/Old/New 不改；不称新颖性或经典定理漏洞。
