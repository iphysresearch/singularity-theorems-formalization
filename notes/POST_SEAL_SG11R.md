# SG-11R 封存后记录（本文件不在已交付的 core 内）

写入时间：2026-11-01（封存链完成之后，D=`d2ad301718b048194024f60a94a5856e4390abfb` 之后的新提交）。
本节只记录封存后的事实，不修改已冻结的 notes，也不改变已交付的 ZIP。

## 交付物（实际核验）

- `/home/disk/lean-work/SingularityLab_SG11R_review.zip`
  SHA256 `fd1e3bdf2199c11cea3f8f3ef46a0df54f60329c60420452f4c276637bbc22ca`，16189060 bytes，4 成员（core / receipt / FINAL_HANDOFF / SHA256SUMS）。
- core：SHA256 `17134a8e26865c4040e70c2bb0136d96287380009dd1d7b76c26e3cc4631ece1`，16761102 bytes，2357 成员，ZIP 注释 = D。
- 有效 V=`c4517c42`、N=`bb335cfe`、D=`d2ad3017`；有效运行 `sg11r_run4`（`FINAL VERDICT: PASS (steps + structure)`）。
- 独立复核：外层与 core 的清单逐项哈希一致（0 不匹配）、receipt 的 core/V/N/D/handoff 绑定全部成立、handoff 不含自身哈希、
  core 内 `logs/sg11r_run4/FINAL_VERDICT.txt` 结论为 PASS、16 份 notes 含 L0 三件（协议 / 概念索引 / 缺口登记表）。

## 已保留但不是交付物

- `SingularityLab_SG11R_review.superseded_v1_d3c0ec71.zip`、`SingularityLab_SG11R_core.superseded_v1_48ce9cb9.zip`、
  `SingularityLab_SG11R_out.superseded_v1/`：打包器漏列三份 notes 时的第一版，作为历史保留，明确不是交付物。

## 如实登记的遗漏（不影响已验证结论）

- `logs/sg11r_run3`（V `e242ab0`，本身 PASS）在仓库中原样保留，但**未随本包交付**：打包器的 PATHS 显式列出了
  `sg11r_run1`、`sg11r_run2` 与本轮 tag（run4），漏了 run3。补入需改动打包器 → 新 V → 新一次完整验证，本轮未做。
  因此本包内 SG-11R 的运行记录为 run1（FAIL，结构）/ run2（PASS，被取代）/ run4（有效）；run3 只存在于仓库中。

## 复现入口

`notes/SG_11R_REVIEW_PACKET.md`、`audit/SG11RExpected.lean`、四个新数学模块、`scripts/sg11r_verify.sh <新 tag>`。
