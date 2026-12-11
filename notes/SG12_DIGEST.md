# SG12 任务摘要（DIGEST；任务书各全文读一次后写，2026-11-01）

任务目录 `T=/home/disk/lean-work/SingularityLab-SG11R-Review-and-SG12-20261101/`；合同 `C=T/SG12_CONTRACT.md`。
此后按锚点 `grep -n`/`sed -n` 取片段，不整份重读；compact 后只读本文件 + HANDOFF 最新小节。

## 基线与环境
- 基线 D=`d2ad301718b048194024f60a94a5856e4390abfb`；起点 HEAD=`1d8521d`（D 后仅 notes/POST_SEAL_SG11R.md，保留）。
- 旧 V=`c4517c4`、N=`bb335cf`、run=`sg11r_run4`。Lean v4.33.1，Mathlib `0df444a…`；锁/CLAUDE 不改。

## 唯一主目标（C:7,66-68）
任意 C∞ 四维 S、p、hk:CCone p k、hnull:g(k,k)=0：`AreaReconvergingDir S p k ↔ S.IsReconvergingDir p k`，
提升到 future/past cone iff（past 用 S.rev，C:83），area 版三分支 trigger ↔ 旧 trigger，一般经典 HP 根 + 有限最大端点见证（C:85）。

## 必须交付项（义务 → 锚点）
1. 合法初始 null frame（l0,f0）定义 + 存在性已证（C:17-22）。
2. k_F(w)=k+Σw_j f0_j+(Σw_j²/2)l0；Ψ_F(w,t)=geodAt p (k_F w) t；D=geodDom p k（C:24-25）。
3. k_F null 恒等式；w=0 附近非零/future；每个 (0,t),t∈D 局部开 family 域与图内光滑（C:27）。不假设全 ℝ/统一时间盒/单射。
4. J_j(t)=∂_s|0 Ψ_F(s e_j,t)（varField），vel/rep 读取并证坐标相容；geodFamily_jacobi ⇒ Jacobi、J(0)=0、covDA J(0)=f0_j（C:29-33）。
   禁止直接 choose 自由 Jacobi 场当“光锥导数”字段（C:33）。
5. Gram B_ij=gA G J_i J_j；a=sqrt(det B)（C:37-40）；J⊥G′、B=AᵀA、a=|det A|，纵向 k 分量不影响 Gram（C:42）。
6. 正则点 Θ=deriv(log a)，真 HasDerivAt，Θ=a′/a=theta(A,P)；总函数缺省值不得当几何（C:44-48）。
7. 顶点：A/t→I，a/t²→1，tΘ→2；∃ε>0, 0<t<ε ⇒ t∈D ∧ a>0 ∧ Θ>0（C:50）。
8. 规范独立：图选择、null partner、O(2) 反射、加 k 的屏变化（C:52）；不能只固定一个 frame。
9. 正仿射 c>0：l0→l0/c、f0 保持；a_{ck}(t)=c⁻²a_k(ct)，Θ_{ck}(t)=cΘ_k(ct)（C:54-58）。
10. AreaReconvergingDir 独立定义（不调用旧 IsReconvergingDir/IsConjugateAlong）：∃合法 frame，∃0<a<b, b∈D,
    ∀0<s≤b: s∈D ∧ a(s)>0，Θ(a)>0，Θ(b)<0；并证任意合法 frame 等价（C:62-64）。
11. 两方向：Area⇒旧负 theta 分支（全部字段由构造提供，C:72）；旧⇒Area 必须处理共轭分支与较早焦散（C:73）。
    路线：det A(b)=0 ↔ IsConjugateAlong G D 0 b（反向用端点零 Jacobi 场分解+唯一性，C:77）；首零前 MVT 得 Θ<0（C:78-79）。
12. 正控 q2 PlaneWave：p=gamN0、k=vel gamN0，实际 Ψ 角向导数=sinJ（Jacobi 唯一性），a=sin²t，Θ=2cos/sin，
    π/4 正、3π/4 负，(0,3π/4] 面积正，π 正焦散且非正则；实际调用一般桥（C:89）。保持 gamN 全 ℝ、¬CausalGeneric，不升级为主定理（C:91）。
13. 负控 Minkowski p=0、kN：a=t²、Θ=2/t，Area False，经桥 ⇒ 旧 IsReconvergingDir False；t=0 不得充当共轭（C:93）。
    可选辅助：A=(1−t)I 非点源（不替代）。
14. c=2 真实缩放、一次屏基反射实例（C:95）。数学负控与编译负控分列。
15. 独立 expected harness 固定完整类型，生产 proof 直接匹配（C:99）；先透明定义+期待类型 checkpoint（C:101）。

## 禁止项
- 核心桥不输入 Ricci/EFE/KG/chronology/genericity/budget/complete/已有共轭/所求负膨胀（C:9, SG_12_CC）。
- 不改旧 IsReconvergingDir；不把面积/θ身份或目标塞进 structure 字段（C:11, C:101）。
- 一般主定理不含 PlaneWave/ScalarField/FLRW/Einstein（C:13）；不续加同内容 KG 包装；q2 ¬generic 不计严格例。
- 冻结：旧 126 数学模块、3018 公开身份/曝光、旧 audit/control、CLAUDE、三锁；root 只加 imports；新证明进新文件。
- 无 sorry/admit/新 axiom/unsafe/native_decide；autoImplicit=false；不升级/清缓存/重建 Mathlib/lake update/共享 .lake。
- 不启动子 agent 或第二 cc；不写其他工程；不 push/上传/Submit/Confirm/对外发送。
- 只有矩阵身份/模型/单方向/无共轭特例 ⇒ 如实 PARTIAL，不改期待类型凑 COMPLETE（C:103）。

## 审计与验证入口（C:109-121）
- 新模块建议 PointConeVariation / PointConeArea / PointConeTrigger / ConeAreaControls。
- 新 audit：先断言目标模块存在非空，全模块归属枚举 public/private/generated/self，标准三公理，完整 type/def/proof body、关键 pp.all。
- 依赖：核心定义不得达旧重汇聚/共轭/HP 结论或 Ricci/genericity/chronology/complete；实际光锥须达 geodAt/varField/度规 Gram；
  正对照须见 geodFamily_jacobi、Jacobi 唯一性、面积/θ桥；q2/Minkowski 必须调用一般桥。
- 旧 SG11R…SG06 回归、旧导入/autoImplicit/generic 负控保留。
- 工具先小 fixture 冒烟；新 V 一次独占完整增量验证（`scripts/sg08r_harness.sh` 锁，新 tag，不复用目录）。
- 顺序：V → 验证 → notes N → BASE(D)→V source patch、BASE→N docs patch 与实际 ZIP 重放 → review-only D → core
  → final handoff 全文回读 → receipt → outer `/home/disk/lean-work/SingularityLab_SG12_review.zip`（包外 SHA/bytes，包内不写自身 hash）。
- notes：GAP_LEDGER 按 CLASSICAL_SCOPE 改分类（保留原记录；P-01 结为对 1970 第三支无此缺口；L-01/L-02 维持文献线索；P-03 本库未覆盖）；
  CONCEPT_INDEX 追加真实新声明；L1 无需求不导入。

## 自动交接（AUTO_HANDOFF；用户 SG12 token 口径 2026-11-01）
- 每子块/阻塞/长回复结束/compact 前/验证/封存：Edit 追加或改首行三份 handoff/progress/cross；回读只读本次改动段落（cat + sha256），
  原字节 snapshot + receipt（时刻、event、HEAD/status、paths、bytes、SHA256）。handoff 不写自身 hash；N 后 notes 不动，封存事实写 outer FINAL_HANDOFF。
- 同一 lake 命令未改代码前最多 2 次；第 3 次前先在 HANDOFF 写最小失败记录。
- 全量验证只在子块收口与最终交付各一次；中途 `lake env lean -DautoImplicit=false <file>`。
- 对话只给：结论 / 首个失败行与原因 / 下一条命令。

## 范围纪律（CLASSICAL_SCOPE / RELAXATION_LEDGER / LITERATURE_CHECK 要点）
- 完成本桥后才可称 C∞ 四维经典推论第二触发几何释义结案；C²、物理能量字典、高维/双覆盖仍未覆盖。
- 严格性 H∧New∧¬Old 仍未证，SG12 不关闭；q2 是 ¬generic 局部正控。
- 不宣称发现原定理漏洞或新经典奇异性定理；立体角物理解释与面积释义分开记账。
