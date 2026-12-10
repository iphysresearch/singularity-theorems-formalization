# SG-28 只追加勘误（SG-29 轮沿用摘要）

完整原文在交付包 `ERRATA_SG28.md` 与既有正文；此处只登记本轮仍有效的事实，不改 SG-28 源与历史。

1. SG-28 原合同 PARTIAL 的具体原因是 §7 SH null 控制未实例化 §6 `RadialChainProps`（已由本轮 P0 `d84c7ff`/`3ac85e1` 补，但原包不倒补为完整合规）。
2. 初始一般 C1 `c4923eb`；控制 C2 在一般主根之后；Spec 修订与 proof 同提交（`87be2ae`、`c6350fd`）不能称"全部规格先于一切证明"。
3. 7 次 autosave 无原进程 .exit；首份语义 FAIL 保留。
4. SG-28 HANDOFF 顶部当前段陈旧；本轮新写唯一当前段，历史段保留。
5. 一个 apostrophe 名 `continuousAt_logQ'` 未进显式请求，但有完整 audit；AXIOM_FREE=[]。
