# SG-22 验收条目索引（合同 `SG22_CONTRACT.md` 14134 B，SHA256 `c8e473ed…84a1`；此后只按行号取）

| 合同节（行） | 义务 | C1 目标 | 状态 |
|---|---|---|---|
| §1（3–9） | 任意 a≤b、[a,b]⊆I、t₀∈[a,b]（含端点、a=b）；L<a≤b<R，J=(L,R)⊆I 共同 | `CompactSegment` | Lean 证明，`sg22_run1` PASS |
| §3（19–44） | 共同 V/J/C；整 J 测地；中心=γ（SG19 唯一）；joint 连续、输出图 phase 共同 C¹、transition 运输；实际 Fréchet 初值导数 + 一阶变分方程；有限次缩邻域 | `FamilyProps` | Lean 证明，`sg22_run1` PASS |
| §4.1（48–58） | 任意 C¹ zc：整 J Jacobi；初值 j / w+Γ₀(v₀,j)；任意图 W/Z/covD/Γ 由同一 C 实际导数读回 | `VariationProps` | Lean 证明，`sg22_run1` PASS |
| §4.2（60–70） | 任意给定 J₀：精确 affine 路径、整 J F 0=γ、varField=J₀、covD 同（SG19/SG20 唯一） | `RealizationProps` | Lean 证明，`sg22_run1` PASS |
| §5（72–92） | End/EndPhase 在 V′ C¹、z₀ 处 HasFDerivAt；D End h=(j_a,j_b)、D EndPhase h=((j_a,p_a−Γ_a),(j_b,p_b−Γ_b))；J(a)=J(b)=0 ≠ 有限 s 端点固定 | `EndpointProps` | Lean 证明，`sg22_run1` PASS |
| §6（94–104） | 同一 TwoChart.S，[-2,2]，t₀=0；eMinus/ePlus 各不覆盖；famT/famN 整 J 识别、tJ/nJ、(a′/a)e₁；zV：B e₁、a⁻²e₁、covD、A/P；端点 B(±2)e₁、(1/81)e₁、B(2)>0 | `ControlCompactT`、`ControlCompactN` | Lean 证明，`sg22_run1` PASS |
| §7.1（108–110） | 调用 SG19 control_chartBoundary + [-2,2] 一般族 | `NegativeChartBoundary` | Lean 证明，`sg22_run1` PASS |
| §7.2（112–118） | 真实 flat 开半空间七字段；γ=te₀ 全 R 单位时类；候选解坐标仿射（不调用越界直线）；无共同全 R 条带（不假设 joint C¹） | `NegativeHalfspace`（输入 `C2HalfDefs`） | Lean 证明，`sg22_run1` PASS |
| §8（120–132） | C1 先于证明；guard 写盘前内存预检；单写者；V→run→N→BASE/source/docs 重放→D→core→outer；正式输入随 core（含 logs/sg18_run2/audit.log）；V 前核当前 packet 路径 | 流程 | guard 全程使用（1 次 /tmp 偏差已登记）；V `bedbe00` → `sg22_run1` PASS；N `cfdc6cf` → D `2417b03` → core（400 输入自包含、解包树结构检查 PASS）→ outer `cfa3940c…` |
| §9（134–138） | 完成后表述及未闭项 | 文档 | packet/README/FINAL_HANDOFF 已写（未闭项如实） |
