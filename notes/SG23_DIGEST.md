# SG-23 验收条目索引（合同 `SG23_CONTRACT.md` 161 行，SHA256 `e540f0f7…747d`；此后只按行号取）

| 合同节（行） | 义务 | C1 目标 | 状态 |
|---|---|---|---|
| §3（21–43） | 共同 η/J 径向族；s 测地；图内 C¹；相流识别；U=∂tF 真实 Jacobi、初值 γ′/covDA γ V；联合连续 | `RadialSecondVariation`（RadialFamilyProps/RadialJacobiProps） | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明（radialFamilyProps/radialJacobiProps） |
| §3（42） | Va=Vb=0 ⇒ 有限 s 严格端点 | `RadialSecondVariation` 末项 | Lean 证明（radialVar_of_zero），`sg23_run4` PASS |
| §4（44–82） | e/e_s/e_ss 实际导数与联合连续；q_V、I、E 透明；E′=E₁、E₁(0)、HasDerivAt E₁ I 0 | `RadialSecondVariation`（EnergyProps） | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明（radialSecondVariation） |
| §5（83–100） | 单位 future timelike+正交：共同 δ、L₁(0)=0、HasDerivAt L₁ (−I) 0；I<0 ⇒ 更长曲线 | `TimelikeSecondVariation`（ProperTimeProps） | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明（timelikeSecondVariation） |
| §6.1（103–117） | TwoChart I=5824/9；Vsharp C¹ 非 C² 实例 | `ControlTwoChart`、`ControlTwoChartSharp` | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明 |
| §6.2（118–137） | PlaneWave q=2 I=−3π/4，长度>2π | `ControlPlaneWave` | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明（调用 timelikeSecondVariation） |
| §7（138–142） | famT(s²,t) 端点漂移；SH 切向 I=−1/3 L 恒 1 | `NegativeEndpointDrift`、`NegativeTangential` | Lean 证明，`sg23_run4` PASS（V3 6da0f73）；dev 证明 |
| §8（143–156） | C1 先于证明、guard、单写、V→run→N→重放→D→core→outer | 流程 | C1 bc5d02c → V b124bea/run1 FAIL → V2 351ec7c/run2 INCOMPLETE/run3 PASS → N f4d6c19 → D 4582e49/core r1（工具文字缺陷，不交付）→ V3 6da0f73/run4 PASS → N2 7456349 → D2 d8877b1 → core r2 2107e2ae → outer d37f16f3（已封存） |
