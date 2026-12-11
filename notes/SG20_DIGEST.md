# SG20 验收条目索引（→ 文件:行号；此后只用 grep -n / sed -n 取片段）

包根 `P=/home/disk/lean-work/SingularityLab-SG19-Review-and-SG20-20261103`（`sha256sum -c SHA256SUMS` rc=0，2026-11-03 21:1x +08 启动时核）。
已全文读一次（2026-11-03）：START_CC_PROMPT、README、REVIEW、RESEARCH_STATUS、SG20_CONTRACT、SG20_PREP_REVIEW、CROSS_PROJECT_SYNC、AUTO_HANDOFF、WORKFLOW；工程 CLAUDE.md 与 SG_HANDOFF 最新 SG-19 段。
SG20_CONTRACT.md 15328 B，SHA256 `adaa51163b513b0b088f9d6bcc89187b020b04ca0cb51e27e57e42ac27e1d261`（与 SG20_PREP_REVIEW 绑定值一致）；START_CC_PROMPT SHA256 `c9225bfd…6112`。
已审 SG19 D=`00a1f63cfa489feeab211e399d669a7959809517`；起点 HEAD `52ca709`（SG19 seal record，D 的合法后继），工作区 clean。

## 唯一科学目标（语义核对锚点）
任意实际 `LorentzSpacetimeC2 E X` 与任意实际跨图测地线 γ（I 非空开连通，不要求单 chart/有界）上：真实沿线 `covDA`（冻结基点 chart）、`riemA/ricA` 及任意 chart 字典；
全 I 平行运输与 Jacobi 初值 `(J, D_tJ)` 存在唯一（连续系数真线性系统 + chart 变换 + 连通 gluing）；实际时类(d=3/finrank=d+1)与零类 screen(d=2/finrank=d+2) 平行标架；
连续实际潮汐矩阵 `K_ij=g(e_i,R(e_j,γ')γ')` 与 `A'=P, P'=−KA, Kᵀ=K, trK=Ric(γ',γ')`；一般矩阵初值与点源 `A(t₀)=0,P(t₀)=1`；旧 smooth 一致性桥。
控制：SG19 同一 `TwoChart.S`（a=1+|t|³），γ_T=H⁻¹(s e0) 时类、γ_N=H⁻¹(s(e0+e2)) 零类，物理场经实际 chart 导数读入；负控制 trK 连续 0 处不可微、vel γ_T 平行但 preferred 读数 0 处不可微。
非目标：C¹ flow/初值依赖、实际变分实现、exp、指标/非极大性、因果/三触发/HP 根、模型搜索；P-03 OPEN、P-07=CLOSED/VACUOUS_STRICTNESS、P-07+=OPEN；H/Old/New 不改；不称新颖/经典漏洞。

## SG20_CONTRACT.md 行号
- §1 唯一目标、K 为完整潮汐矩阵、只 g C²：3-13
- §2 输入/冻结 172/171/4217、复用表、不迁移 flow/exp：15-32
- §3 一般输入、covDA 冻结基点 chart、正则性谓词、禁止输入：34-44
- §4.1 曲率代数（不求 D²Γ/DR）、chart 字典、germ/限制/线性：48-54
- §4.2 全 I 平行运输、线性、配对恒定、vel 平行：56-60
- §4.3 Jacobi 真系统 `J′=P−Γ(γ′,J), P′=−R(J,γ′)γ′−Γ(γ′,P)`、识别 P=covD J、全 I 存在唯一：62-79
- §4.4 标架两分支、维数等式、零速度不可空真、K/A/P 定义、连续/对称/A′=P/P′=−KA/迹、一般矩阵初值与点源：81-102
- §4.5 旧 smooth 一致性：104-106
- §5 同一 two-chart 时空、物理场经 DP 运输：108-116
- §5.1 时类控制（e1/a 标架、J=e1、D_tJ=(a′/a)e1、唯一性识别、A_11=a、P_11=a′、K=diag(−a″/a,0,0)、K_11(1)=−3、点源实例）：118-128
- §5.2 零类控制（k=e0+e2、l=(e0−e2)/2、screen、cross=−1、K=diag(−a″/a,0)、跨图）：130-138
- §5.3 两强制负控制：140-145
- §6 C1/开发纪律（开发稿禁洞、单写、历史保留、status 原始记录、自动保存）：147-159
- §7 验收/PARTIAL/允许与禁止表述/后续顺序：161-171

## 工具约定
- 构建：`scripts/sg20_run_logged.sh <name> <cmd…>`（新文件；日志 `logs/sg20_dev/<name>.log` + `.exit`，拒绝覆盖）。屏幕只看 exit 与 `grep -nE "error|warning|sorry|axiom"`。
