# SG-25 验收条目索引（合同 `SG25_CONTRACT.md` SHA256 `20d15dcf47ec16c123d3ec21ac2b8eb1a24119967a428afd34b162a955cc536f`；此后只按节号取）

| 合同节 | 义务 | C1 目标（C1 `e526409`） | 状态 |
|---|---|---|---|
| §3 | 纯 corrVar/corrSlice/corrEnergy；aux G(r,u,t) 共同盒、phase 读数联合 C¹、U/P/W 读数联合连续、e_r/e_rr 与联合连续；corrVar 合法域、位置读数联合 C¹、t 速度读数联合连续、slice C¹（含 a=b） | `CorrCommonFamily` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullFamily.corrCommonFamily`） |
| §3 | null + g(D_tV,γ′)=0 ⇒ 统一 Peano |corrEnergy−s²Q|≤εs² | `CorrEnergyUniform` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullPeano.corrEnergyUniform`） |
| §4 | 负总指数 + 给定 parallel L（g(γ′,L)=−1）⇒ 累计 h/Z C¹、h′=c−q、Q≡c、Z 外端 0/接点匹配、同 δ 逐点 corrEnergy ≤ c s²/2、三片 futureTL、∀s 外端/接点严格相等 | `NullCorrectionBridge` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCorr.nullCorrectionBridge`） |
| §4 | 同上但 L 由 timeField 归一化初值内部构造 | `NullCorrectionExists` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCorr.nullCorrectionExists`） |
| §5.1–5.2 | null/非零传播、全 I 正交、DJ(t₁)≠0、DJ(t₁)∉span γ′、α>0 | `NullConjugateScreen` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullScreen.nullConjugateScreen`） |
| §5.3 | null 版 broken 指数 ΣI=−2εα+ε²β<0 | `NullBrokenIndex` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullScreen.nullBrokenIndex`） |
| §5.4 | 一般 null 共轭主根 → 三片 C¹ futureTL 同端点连接 | `NullConjugateConnection` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullMain.nullConjugateConnection`） |
| §6.1 | PW γN 实际共轭 (0,π)，主根两次调用 | `ControlPWNullConjugate` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCtlPW.controlPWNullConjugate`） |
| §6.2 | PW 显式修正 F、energy=−3s²/8，辅助桥调用 | `ControlPWCorrection` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCtlPW.controlPWCorrection`） |
| §6.3 | TwoChart strict C²、Z 非 C²、统一 Peano 调用 | `ControlTwoChartPeano` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCtlTwo.controlTwoChartPeano`） |
| §7.1 | 未修正 energy s²(−3+5cos t)/8、t=0 正、非 futureTL；修正对照 | `NegativeUncorrectedPW` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCtlPW.negativeUncorrectedPW`） |
| §7.2 | SH 平直 null 无共轭、无三片 futureTL 连接 | `NegativeFlatNullNoConnection` | Lean 证明，`sg25_run1` PASS（V 10c9400）（`C2NullCtlHalf.negativeFlatNullNoConnection`） |

口径：P-03 OPEN；P-07=CLOSED/VACUOUS_STRICTNESS；P-07+=OPEN；H/Old/New 不改。只分片 C¹ 连接，不是 null 共轭非极大性/因果关系/C²HP 的完成。
