# SG-24 验收条目索引（合同 `SG24_CONTRACT.md` SHA256 `f4571bff3170e37ce03dc447d9cef7b29b3a6317dddb92bb53c215fd271cd9dd`；此后只按节号取）

| 合同节 | 义务 | C1 目标 | 状态 |
|---|---|---|---|
| §3 | C² 透明共轭谓词；smooth↔C² 同对象 iff 桥 | `ConjugateBridge` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjBridge.conjugateBridge`；C1 后由 `C2ConjAlong` 移入独立模块） |
| §4 | J/P C1Along；全 I 正交；D_tJ(t₁)≠0、α>0；broken W；I(J)=0、B=−α、ΣI=−2εα+ε²β<0 | `JacobiParallelC1`、`JacobiTangentAffine`、`ConjugateOrthogonal`、`BrokenJacobiIndex` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjAlong`/`C2ConjIndex`） |
| §5 | 单片不固定端点长度二阶；共同 s 拼接；外端固定、接点严格相等；Λ″(0)=−ΣI；a=t₀ 退化；一般主根 | `TimelikeFreeVariation`、`TimelikeSplice`、`ConjugateLonger` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjFree`/`C2ConjMain`） |
| §6.1 | PW q≡2 共轭(0,π) → 调用主根 [0,2π] 三片 >2π（首片退化） | `ControlPWConjugate` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjCtlPW.controlPWConjugate`，调用主根） |
| §6.2 | TwoChart [-2,0]/[0,2] 拼接引理，总 I=5824/9、L″=−5824/9 | `ControlTwoChartSplice` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjCtlTwo`，调用拼接根） |
| §7.1 | PW [0,π] 终点共轭：I(J)=0、族 e=−1+s²cos2t、L″(0)=0、|s|<1 时 L≤π | `NegativeEndConjugate` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjCtlPW.negativeEndConjugate`） |
| §7.2 | SH 平直：J0=J1=0 ⇒ D_tJ0=0，共轭(0,1) 不成立 | `NegativeFlatNoConjugate` | Lean 证明，`sg24_run2` PASS（V2 8df5b2b；run1 亦 PASS）；（`C2ConjCtlHalf`） |
| §8–9 | C1 先于证明、guard、单写、V→run→N→重放→D→core→outer | 流程 | C1 `63a9a48` → M1 `120a992` → M2 `eeced2f` → M3 `a1a1619` → 预 V `9dc39d8` → V `1b9cd7c` / `sg24_run1` PASS → N `eaf615a` → D `79cd855` → core r1（README 文字缺陷，不交付）→ V2 `8df5b2b` / `sg24_run2` PASS → N2 `62320e7` → D2 `c5f6663` → D3 `39c372e` → core r2 `26e2d1b4…f6d9` → outer `10e42dcc…cbef`（已封存） |
