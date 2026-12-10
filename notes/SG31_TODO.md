# SG31 TODO（WIP）

- [x] 现场核查（HEAD `4ad6bde` → 交接提交 `0bbd6eb`）
- [x] C1：`SG31Spec`/`SG31CtlSpec` + `P07PlusSpec` 先于证明，独立 typecheck
- [x] M1 `C2ActualTimelikeFocusing`
- [x] M2 `C2ActualNullFocusing`
- [x] M3 `C2ActualFocusingConsumer`（+ 预算/曲面焦点）
- [x] M4 `CompleteFocusNoMax` + `SG31MainRoot`
- [x] 控制 `SG31Ctl`（4 项）
- [x] P-07+ 解析筛选 + 结构排除（`P07PlusMain`）
- [x] 审计 `audit/SG31Audit.lean` 与 `audit/P07PlusAudit.lean`（各自 PASS）
- [x] Expected 闭合（`SG31Expected` 17 项；`P07PlusExpected` 2 结构项，witness 仅登记类型）
- [ ] 14 件 notes 全部更新（进行中）
- [ ] 派生 `sg31_identity.py`、`sg31_verify.sh`、`p07plus_verify.sh`、autosave/package/outer/paths/omitted/review_diffs、`gen_types_appendix_sg31.py`
- [ ] 冻结 V；`sg31_run1`、`p07plus_run1`
- [ ] N；两套 BASE 真实重放；review-only D；core；outer；最终回读与收据
- 未闭科学：见 `SG31_DIGEST` 边界。

- [x] 2026-11-10 22:20：`sg31_run1` FAIL 记录保留；审计门禁修复（补审计不放松）；`.pyc` 清理；撇号名改名；开发检查 exit 0。
- [ ] V2 提交 → identity 预检 → `sg31_run2` → `p07plus_run1` → N → BASE 重放 ×2 → D → core → outer → 收据。

- [x] 2026-11-11 03:00：`sg31_run2` PASS / `p07plus_run1` 结构 FAIL 保留；V2 交付工具缺陷修复；P-07+ 审计改名；V3。
- [ ] `sg31_run3` → `p07plus_run2`（V3）→ N → BASE 重放 ×2 → D → core → outer → 收据。
- [x] V3 pyc 泄漏 → V4（无正式运行被替代）。

- [x] 2026-11-11 06:30：`sg31_run3` / `p07plus_run2`（V4）双 PASS；SG31_N。
- [ ] review 记录 → D → core → outer → 收据 → 封存后交接。
- [x] D `5e19dbb` 打包 FAIL（C1 缩写）→ N2 → D2。
- [x] review 记录 → D2 → core → outer → 收据（封存完成，待外部复核）。
