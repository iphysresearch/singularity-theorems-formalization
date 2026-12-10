# SG-16 合同摘要（cc 复用；原文只全文读一次，此后按行号 `sed -n` 取）

任务书：`/home/disk/lean-work/SingularityLab-SG15-Review-and-SG16-20261102/`（README、START_CC_PROMPT、WORKFLOW、AUTO_HANDOFF、HANDOFF、REVIEW、RESEARCH_STATUS、SG16_CONTRACT、MATHEMATICAL_PREPARATION、LITERATURE_AND_CROSS 各全文读一次，2026-11-02）。
基线 D=`d6931ce`（SG-15 验收）；起点 HEAD `d43da5a`（D 的 post-seal 记录后继）。

## 合同行号索引（SG16_CONTRACT.md）
- §0 目标/增量 7–14；§1 不变定义+共同输入（r 连续+Integrable；total/prefix/tail=univ/Iic/Ioi；可积性不加入 New；禁默认 0）15–39
- §2.1 实数 atTop 极限 Q→I、halfQ→Tail、反射 half→F 42–51；§2.2 四个 iff（阈值可依 a）52–63；§2.3 零总量 ⇒ r≡0（需连续性提升，双向）64–73
- §3 任意 S 完整量词桥（L¹ 共同域透明定义；连续性由几何导出；timelike 不叫 AWEC）74–93；独立物质 null ANEC 桥（κ>0，任意 Λ，可积等价+∫ricA=κ∫fluxT）94–102
- §4.A q3 三脉冲：C∞/紧支/L¹/q3(0)=−1/total=J/prefix 公式/两侧界 → TwoSidedHalf；平面波每条完整测地线 L¹（c=0 单列）、New 两项、γT/γN 实际 Ric=−1 于 s=0、¬Old、¬CausalGeneric 107–133
- §4.B controlQ：真实 total=J、全测地线 L¹、TimelikePA 与 NullPA 经实际积分、¬NullHalf 经真实 γN 与起点 3、¬CausalGeneric 134–146；§4.C 可选 q0 147–150
- §5 文献与命名（FOP gr-qc/0609007 Eq1；FG 1012.6038 导言）151–162；§6 完成标准/PARTIAL 163–177；§7 冻结/审计/封存顺序 178–199；§8 后续 200–

## 命名（本库）
- 合同 prefix/tail → `MatrixODE.pastPart`/`futurePart`（`prefix` 是 Lean 关键字）；q3 → `MatrixODE.plateau3`。
- L¹ 共同域：`LorentzSpacetime.TimelikeRicL1`/`NullRicL1`；积分读数 `timelikeRicNonneg`/`nullRicNonneg`/`nullRicPastNonneg`。

## 口径
P-07=CLOSED/VACUOUS_STRICTNESS；P-07+=OPEN。q3/controlQ 平面波 ¬CausalGeneric，不是完整 H 见证。沿线 Ric≡0 不推出潮汐/Weyl/generic。timelike ∫Ric 叫 averaged timelike convergence，不叫 AWEC。不新增 HP 根；不称 Tipler/Fewster/C²/新颖性完成。
