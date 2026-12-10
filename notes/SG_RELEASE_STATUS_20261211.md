# 发布推进回执（2026-12-11，Asia/Shanghai）

用户确认仓库 `iphysresearch/singularity-theorems-formalization`；代码/文档 Apache-2.0，作者所有 PDF CC BY 4.0；唯一作者 He Wang，ICTP-AP/UCAS，ORCID 0000-0002-1353-391X，hewang@ucas.ac.cn。致谢 Li Li（李理），Institute of Theoretical Physics, Chinese Academy of Sciences。

实际开发源码 HEAD：`071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7`，分支 singularity-lab，数学生产源码未改；保留全部已有修改与未知 untracked。发布候选为独立 allowlist 源码快照，初始本地提交 `71bfd054da07a745863f0e1afdb08415dc7d9966`，位置 `release/publish_20261211/repository`。820 个生产模块均逐字节匹配基线。独立导出审查和敏感 token/私钥/第三方 PDF 扫描通过。

## 两个 Project 与清单

- Smooth Lorentzian Geometry and Focusing（cinf-focusing）：20 个展示入口，228 个依赖模块，3123 个有源码范围的公开 theorem-kind 常量。
- C² Actual Causal Geometry and Hawking–Penrose Interfaces（c2-causal-geometry）：25 个入口，635 个依赖模块，6395 个相应常量。
- 两者共享 214 个模块；171 个其他生产模块仍完整保留在仓库 master inventory 中。常量数量包含结构投影，不能视为独立数学成果计数。

权威清单来自 Lean 环境：13120 个声明，实际完整 types/binders、源范围、axioms、TYPE/VALUE 依赖；820 个模块的真实 import metadata。文件在 `notes/SG_RELEASE_DRAFT_20261210/`。完整源码清单逐项核对 frozen commit。初版缺失的 Geodesic.lean 入口已由真实 GeodesicFlow 替换，原失败日志保留。

## 已运行验证

- C∞20/20、C²25/25 各自 `lake env lean -DautoImplicit=false` 通过；`lake build SingularityLab` rc0。
- 所有导出常量 axiom closure 仅标准三公理；820 个生产文件词法扫描 0 findings。
- 首批 deriv_neg_of_pos → budget_focusing → classical_focusing：精确发布 statement、无 sorry solution、已证明依赖 mirror 共 12 步全部 rc0；原/移植 printed types 逐字相同；solution 无 own-target import 且公理仅 std3。
- CITATION.cff 经 cffconvert 2.0.0 与官方 1.2.0 schema 验证通过；Zenodo JSON 可解析，作者/许可跨文件一致。
- 新导出快照隔离 cold root 已真 rc0（20分05秒，820 own Built，MathlibBuilt0）；全依赖 fresh/收口仍在独立运行；没有把原 2026-11-26 full V 冒充新发布验收。

主要回执：`logs/release_entrycheck_20261211_r1.receipt.json`、`logs/release_oracles_20261211_r2.receipt.json`、`logs/release_first_batch_20261211_r1.receipt.json`、`logs/release_expanded_entries_20261211_r1.receipt.json`、`release/publish_20261211/receipts/export_review.json`。

## 外部状态与阻塞

用户已创建公开空 GitHub 仓库；本地实际 push rc128，原因缺少 HTTPS 认证（terminal prompts disabled）。GitHub connector 的实际检查仍返回 USER_NOT_LOGGED_IN；用户正连接账号。不能把公开仓库存在当作写入凭据已配置。

Prove2Me 既有授权可用，平台 0.14.5 与工程 Lean4.33.1/Mathlib0df444 完全同 pin。已创建两份请求 public visibility 的 Project proposal：

- https://prove2.me/mission-proposals/8fbb11a7-cf7c-4367-a069-a153bd6228d1
- https://prove2.me/mission-proposals/3450cbfe-32ff-4344-839c-c60e7b56ffde

两者实际状态均为 Draft；不等于公开上线或全部节点 Proved。首批三个 theorem 已实际公开发布，服务器 solution 验证 ACCEPTED、theorem 状态 Proved，C∞ proposal 已替换为它们的 reference items。source 使用明确标注 GitHub 推送待认证的精确冻结源码 citation；来源字段以后可按实际公共提交补充链接，不阻塞独立证明验证。上传器记录每次写入前后状态，不对未知结果自动重试。C² 全依赖移植仍待执行；不要把本地语义图直接当平台已验图。

尚未 push 成功、创建发布 tag、Zenodo deposition 或 DOI；尚无最终 Project public-launch 回执。未修改其他项目（只读复用了既有 Prove2Me 授权文件，未复制入发布包）。

后续本地整理：新增15项带准确限定名称的 theorem highlights，以及 C² 的400模块/2194声明离线移植计划（不是平台验收图）。Zenodo REST草案显式 open access，并按实时公开许可证 vocabulary 使用 apache-2.0；软件主记录不混放独立CC BY PDF，若后选PDF则采用相关的CC BY4.0附录记录。冻结候选没有因此改写。

## Prove2Me 首批真实验收

三个公开节点及精确返回证明 SHA 已核对：

- deriv_neg_of_pos: https://prove2.me/theorems/fad13857-29a8-54d1-87da-98703ec18b55
- budget_focusing: https://prove2.me/theorems/d372306d-9dc2-5122-8955-64a8cd85a233
- classical_focusing: https://prove2.me/theorems/4b0eb8f7-6da0-5e4b-8189-2517b1ccda4d

每项 publish job PUBLISHED、verify ACCEPTED、theorem visibility public/status Proved；下载的三份实际 solution SHA 与上传字节逐一相同。回执 `release/publish_20261211/receipts/prove2me_proof_readback.json`、`remote/first_batch_result.json`。C∞ Project 是引用这三项的 Draft，并非整个清单已上传。C² 主因果目标实际 declaration reachability 不使用该组三标量定理，不能挂它们伪作主证明基础；早先共享候选检查在 API 写入前被断言挡住，失败日志 r1 保留，r2 只回读并记录不替换 C² 主目标。C² Project 保持其独立 causal-core/endpoint 移植义务。

## 当前续接点：fresh仍运行

新隔离run `logs/release_isolated_20261211_r1`，绑定发布候选commit71bfd054da07a745863f0e1afdb08415dc7d9966 / tree968bc04dd71aee6071c5689545c13667705d2ba7。Cold820/MathlibBuilt0、公理16860/std3、DAG11833/objectparts56705及inventory13120/820与原始SHA完全相同，前16/22步骤真rc0。01:49:00+08开始实际全根 `lake env leanchecker --fresh SingularityLab`；最后心跳约30分钟、CPU100%、无错误，仍无退出码。唯一验证锁由 lean_entry_audit agent持有，不启动第二Lean进程。

另：三条公开Prove2Me节点的 theorem_name/title/NLP/formal_statement/preamble/source/env/public状态均再回读完全匹配；`prove2me_metadata_readback.json`已写。GitHub最近仍USER_NOT_LOGGED_IN，无push成功。

后续授权内步骤：
1. 等实际fresh与6项closing全部rc0及最终receipt，不能提前写V完成。
2. fresh释放锁后，运行 `bash release/publish_20261211/staged_second/validate_second_batch.sh`。第二批仅静态候选：expansion定义，first_zero、scalar_raychaudhuri_iff、theta_blowup三定理；尚无VALIDATION_RECEIPT，未上传。精确源/oracle/方案在PREPARATION_REPORT中。
3. 仅实际type/axiom检查通过后移植第二批；复用现有公开三个基础node，source可使用明确披露GitHub镜像待推送的源码citation（平台允许且source可编辑），不把GitHub认证人为设为证明验证前置。
4. 新V结束后按LICENSE_SCOPE_AMENDMENT_RECOMMENDATION澄清：源码/文档（含历史MD/TXT稿源）Apache-2.0，只有明确列出的作者PDF CC BY4，当前导出零PDF。同步Zenodo/Project措辞；候选若改metadata须单独新提交、保持820数学源SHA不变，旧receipt仍绑定原71bfd，不伪称验证了新档案字节；重新生成checksums和archive/metadata检查。
5. GitHub认证完成后推送用户创建的repo。普通git曾rc128且无凭据；插件当前未登录。备用connector Git-tree传输 payload已为原71bfd备于github_transport（79个text tree batches+24large blobs），尚无任何GitHub写入；若元数据HEAD改变需新plan，不改旧计划。
6. C²主目标仍是400模块/2194声明计划；不挂无关标量定理冒充因果主证明，不把源码图当服务器验收图。两个Project proposal都仍Draft，整体public launch未完成；Zenodo未deposit/无DOI/无tag。

## 新隔离 V 已真完成，第二批局部移植 r2 通过

`release/publish_20261211/receipts/release_isolated_20261211_r1.receipt.json` 与 `ISOLATED_VALIDATION_REPORT_20261211.md` 已生成。22/22 rc0 + external integrity PASS，cold820/MathlibBuilt0用20分05秒，实际全根全依赖fresh43分46秒rc0；所有源码/controls/实际DAG对象/原与ISO依赖包/整工具链前后相同。绑定71bfd054da07a745863f0e1afdb08415dc7d9966，锁已释放。无新数学源码改动。只读loaded_dependency_source_audit也确认9锁定包HEAD匹配且所有loaded依赖都有tracked源码，项目模块全部从项目自身加载，没有旧Mathlib未跟踪草稿shadow。

第二批validation r1真实失败于Lean模块路径：verified/Theorems目录遮蔽dependency_inputs/Theorems，缺已证明预算依赖的olean，不是数学公式失败。r1日志保留。r2将三个既有proof-bearing镜像与三个新镜像置同一Theorems根再逐一编译，25/25真实rc0、结构审计PASS、所有声明/solution/mirror实际类型逐字等于原始类型、solution/definition公理std3、控制及源pre/post哈希同。回执 `staged_second/VALIDATION_RECEIPT.json` 与 `logs/release_second_batch_20261211_r2.integrity.json`。

第二批当前正在API上传（session83906），记录 `receipts/prove2me_second_batch_upload_r1.log`：先expansion定义，再first_zero、scalar_raychaudhuri_iff、theta_blowup三定理逐项publish/verify；未见真实terminal回执前不标Proved。现有release_prove2me.py已支持upload-second-batch，硬依赖r2 receipt/integrity/输入Hash和精确solutionHash。

release_metadata_audit agent正执行新的metadata-only本地提交：仅许可证PDF例外措辞、Zenodo及描述、portable新V回执/当前清单等，不改820生产源码、不动第二批输入。完成后会产生新export HEAD与archive；旧V仍绑定原71bfd，明确区分metadata档案字节和实际数学源相同关系。无GitHub/API写入由该agent执行。GitHub最近仍USER_NOT_LOGGED_IN。

## 本轮第二批服务器验收完成

expansion定义已公开： https://prove2.me/definitions/0a5c08d5-7e49-56c1-a36b-c1a119e91222 。新增三个定理均publish PUBLISHED、verify ACCEPTED、读回Proved/public，返回证明字节SHA逐一匹配上传值：

- first_zero: https://prove2.me/theorems/01a51fd5-865e-56aa-bf3a-51977ba4f9bf
- scalar_raychaudhuri_iff: https://prove2.me/theorems/39aa5952-a278-5aa5-aca7-5438850eeda0
- theta_blowup: https://prove2.me/theorems/0c6506cd-0c03-5269-bba5-249e515c1877

C∞ Project已引用6个公开Proved定理+1定义，5个标量目标、1个bootstrap支持milestone；Project容器仍Draft。C² Project描述明确主因果节点未移植，未借标量节点替代实际依赖。全部未列条目在PLATFORM_STATUS中默认not-transferred。两Project说明已同步PDF-only许可范围及真实V/源码等价边界。

源码格式化source引用允许后续PATCH；所有来源写明冻结开发commit071b...、发布快照71bfd...、文件/行号以及GitHub认证推送未完成，不假装链接已经可读。第二批准备时“先读publicsource”是流程建议，实际平台source接受精确citation；出处策略的细化未改变任一Lean声明、proof、type/axiom gate或已绑定输入。

独立导出已由metadata agent更新到2b7e9ac1c41bf5989f4ef302529cfa3a1761c0d8（parent71bfd）：仅许可/清单/便携V证据，820生产源及827受保护输入全部原字节，归档校验/解包通过。root正在再保存6条实际公开回执等metadata-only最终快照，仍保持数学源等价。尚未GitHub push成功、无发布tag、无Zenodo DOI/deposition；不能把发布全流程标complete。
