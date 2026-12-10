# SG-27 验收条目索引（合同 `SG27_CONTRACT.md` SHA256 `3e54ccb5d9495f4df7dc9460af8ebd095ddb68af0949e99fd02aaf8e167fdaf5`；此后只按节号取）

唯一目标：任意实际 C² S/合法 chart e/p 的局部因果锥传播与径向固有时比较（同一 log/Gauss、实际有限分片 C¹ 曲线、null/zero 边界、R/U 两域、真实积分）。不称 U/R 测地凸或因果凸、全局 Chron/Caus、全局极大或完整 C² HP。

| 合同节 | 义务 | C1 目标 | 状态 |
|---|---|---|---|
| §3 | 纯锥 CT/CC0/CC、C² 因果/类时单片、有限 PW、logVec/Q/rho/Rel0/RelT/radial、ChronIn/CausIn | `C2CausalDefs` 纯定义 + `PWProperTime` | dev 证毕（`C2CausalPW`），未正式验证 |
| §4 | 同一 ρ,κ,r_outer,r_inner,Φ；R/U 开、p∈U⊆R；T₀ 外球 future timelike；径向留 R | `LocalCausalData` | dev 证毕（`C2CausalMain`），未正式验证 |
| §5 | 单片：闭锥传播（含 log=0/null）、Q antitone、积分比较；类时单片 (a,b] 上 CT | `LocalPieceComparison` | dev 证毕（`C2CausalRadial`/`C2CausalPiece`），未正式验证 |
| §6 | 有限 PW 比较；U 上 RelT↔ChronIn_R、Rel0↔CausIn_R；径向留 R/L=rho/上界达到 | `LocalPWComparison`、主根 `LocalCausalComparison` | dev 证毕（`C2CausalPW`/`C2CausalMain`），未正式验证 |
| §7.1 | SH 两片角点竞争者 L=(√3/2)λ<λ | `ControlHalfCorner` | dev 证毕（`C2CausalCtlHalf`），未正式验证 |
| §7.2 | SH null/spacelike/past 边界、rho 在 null 边界不可微 | `ControlHalfBoundary` | dev 证毕（`C2CausalCtlHalf`），未正式验证 |
| §7.3 | strict C² 双图两套一般根、读数协调、两片 Carrier 竞争者 L≤(√15/4)λ<λ | `ControlTwoChartCompare` | dev 证毕（`C2CausalCtlTwo`），未正式验证 |

P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+=OPEN；H/Old/New 不改。

状态更新 2026-11-06 12:10 +08：C1 `c9a174a`；8/8 目标 dev 证毕（M1 `e5b648b`/`d0b9991`、M2 `53c7c0b`）；T `d5b7575`；V 前预演 PASS；V/正式 run/N/D/core/outer 未做。

状态更新 2026-11-06 16:20 +08：V `c94065b` / `sg27_run1` FINAL VERDICT FAIL（步骤 PASS、结构 FAIL：无公理定义 `logVec` 的 `#print axioms` 输出不被冻结结构检查解析）；run1 无效、原样保留；以上各节仍为 dev 证毕、未经有效正式运行；下一步新 tag `sg27_run2`。

状态更新 2026-11-06 22:18 +08：V2 `91f15f8` / `sg27_run2` `FINAL VERDICT: PASS (steps + structure)`（363 步、结构 PASS、axioms 195=195、身份 PASS、8/8 期待）——上表 §3–§7 各节由该有效正式运行验证（提交方自审）；`sg27_run1` FAIL 保留。下一步 N/D/core/outer。

状态更新 2026-11-06 22:30 +08：N `4e78140` → D `f10d226` → core r1（README 包装外清单不全，不交付）→ V3（只改打包器 README 文字）→ `sg27_run3`；数学与各节验证状态不变。

状态更新 2026-11-07 00:11 +08：V3 `e481f9f` / `sg27_run3` `FINAL VERDICT: PASS (steps + structure)`（363 步、结构 PASS、axioms 195=195、身份 PASS、8/8 期待）为有效运行；上表 §3–§7 各节由其验证（提交方自审）。下一步 N2 → D2 → core r2 → outer。

状态更新 2026-11-07 00:21 +08（封存后记录，不在 core 内）：D2 `7e1ac7b` → core r2 `32744eb1…3e3d` → 外层 `SingularityLab_SG27_review.zip` 110807421 B `7e8d258f…3cb9`，独立复核 PASS。
