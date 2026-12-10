# SG21 验收条目索引（→ 文件:行号；此后只用 grep -n / sed -n 取片段）

包根 `P=/home/disk/lean-work/SingularityLab-SG20-Review-and-SG21-20261104`（`sha256sum -c SHA256SUMS` rc=0，2026-11-04 11:3x +08 启动时核）。
已全文读一次（2026-11-04）：START_CC_PROMPT、REVIEW、RESEARCH_STATUS、SG21_CONTRACT、SG21_PREP_REVIEW、CROSS_PROJECT_SYNC、AUTO_HANDOFF、WORKFLOW；工程 CLAUDE.md 与 SG_HANDOFF 当前段（行 1–80）。
SG21_CONTRACT.md 14983 B，SHA256 `b80ba17a0eb55fee36583dba92b28a6a99b30fe81652055fd40018b3c3ffef39`（与 SG21_PREP_REVIEW 绑定值一致）；START_CC_PROMPT SHA256 `c3ac4f91…082b`；REVIEW `a17febbd…66b0`；PREP `1224fcc7…a583`。
已审 SG20 D2=`be98f276f74ad2124134c6ec64f6b5778232b936`；起点 HEAD `ed922a9`（SG20 post-seal record，父 = D2，仅 notes/history 增量），工作区 clean；三锁与 D2 相同；Mathlib `0df444a…`。
写者核查（11:2x）：本工程唯一 SG cc 进程 982251（cwd 本工程，`--continue` 启动后 /clear）；另两 cc 进程 cwd 为 GravityGrail/AtlasVII，其近期 transcript 仅在记忆文本中提及本工程，无写入迹象。

## 唯一科学目标（语义核对锚点）
任意实际 C² 时空 / 任意有限维 E / 任意初值（含 0、null、timelike、spacelike 速度）：共同开放初值邻域 V 与共同非零时间区间 I 上的真实位置+速度 **共同 C¹ 相流** Φ（喷流 G(x,v)=(v,−Γ(x)(v,v))，W=U×E）；
Y(t,z)=fderiv(q↦Φ(t,q))z 为同一 Φ 的真实初值导数，连续、Y(t₀)=Id、满足 `Y′h = DG(Φ)(Yh)`，DΦ(t,z)(δt,h)=δt•G(Φ)+Yh；DG 展开 `(w, −DΓ[j](v,v)−Γ(w,v)−Γ(v,w))`；
实际 X 曲线族与任意输出图相读数共同 C¹；初值曲线的实际参数导数 = SG20 Jacobi（W′=Z、Z′=…、D_tW=Z+Γ(v,W)），初值 `(j, w+Γ(x₀)(v₀,j))`；
任意给定 Jacobi 场在任意 t₀ 附近由真实局部测地变分实现（z(s)=(x₀+sj, v₀+s(p−Γ(x₀)(v₀,j)))，SG19 测地唯一 + SG20 Jacobi 双初值唯一）。
控制：同一 SG19/20 `TwoChart.S`（a=1+|t|³）：TL/NL 位置平移族 → tJ/nJ；t₀=1 的 Γ 修正 j=e1、p=(3/2)e1、w=0；速度变化 z_v(s)=(0,e0+se1) 真实非线性族导数 W=Be1、Z=a⁻²e1、B=∫a⁻²、A=aB、P=a′B+1/a；
负控制：实际喷流在 (0,e1) C¹ 非 C²（`−3t|t|−3t⁵`，导数 `−6|t|−15t⁴`）；线性假族 te0+sBe1 残差 s²a′/a³>0。
非目标：全 I / 有限 compact 段统一变分、最大联合 flow 域、exp、指标非极大性、因果三触发、C² HP；P-03 OPEN、P-07=CLOSED/VACUOUS_STRICTNESS、P-07+=OPEN；H/Old/New 不改。

## SG21_CONTRACT.md 行号
- §1 唯一目标与“局部”量词（共同 V、共同 I；可缩 t₀ 附近）：3-9
- §2 输入/冻结（192 旧模块/191 非 root、4586 公开名、4595 模块记录）、可复用、禁止消费 exists_smooth_solution/旧 smooth flow/C³ jacobi：11-19
- §3 共同 C¹ 相解族四条（初值/ODE/共同 C¹/唯一/测地+速度）、t₀ 平移、IFT 降阶注意：21-38
- §4 Y=fderiv、连续、Y(0)=Id、变分 ODE、DΦ 分解、DG 展开、禁 Schwarz/C³：40-64
- §5.1 X 曲线族、初值、任意输出图相读数共同 C¹（不要求 raw preferred 共同 C¹）：68-78
- §5.2 初值曲线 → 真实 Jacobi、W′=Z/Z′/D_tW/D_t²W+R=0、初值 (j, w+Γ(v₀,j))、任意图线性运输：80-97
- §5.3 任意给定 Jacobi 局部实现（preferred 基点图仿射初值曲线、I′⊆I、∂sF=J、covD 相等、phase 共同 C¹、SG19/SG20 唯一性）：99-117
- §6.1 TL/NL 位置平移族、与构造族一致、tJ/nJ、左右图转换、t₀=1 Γ 修正：119-134
- §6.2 速度变化真实非线性族、B=∫a⁻²、W/Z/D_tW、非零、A=aB/P=a′B+1/a：136-153
- §6.3 两负控制（喷流 C¹ 非 C²；线性假族残差 s²a′/a³>0）：155-172
- §7 C1 先行/修订记录/开发稿禁洞/单写/自动保存/流程链/PARTIAL 规则：174-188
- §8 允许表述与后续：190-196

## 工具约定
- 构建：`scripts/sg21_run_logged.sh <name> <cmd…>`（新文件；日志 `logs/sg21_dev/<name>.log` + `.exit`，拒绝覆盖）。屏幕只看 exit 与 `grep -nE "error|sorry|warning"` + 末 20 行。
- 自动保存：`python3 -I scripts/sg21_autosave.py <event> [extra notes…]`（新文件；唯一快照目录 + receipt + 语义闸）。
