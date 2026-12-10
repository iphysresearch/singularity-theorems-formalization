# Borde 1987 原文访问：有界补查 r6

2026-11-25 +08。**UNKNOWN / PRIMARY_ACCESS_OPEN 保持；没有新增数学比较结论。**
本补查仅新写本notes及logs。未调用Lean、构建、validator或scanner，未修改生产源码、root、audit、scripts、HEAD、总goal或三份全局交接文件。实际起始HEAD `f672ab70811d9f32f73561444caa7c205575b662`；主线继续编译，不能把本页当形式化回执。

目标文献为 A. Borde, *Geodesic focusing, energy conditions and singularities*, Classical and Quantum Gravity 4 (1987), 343–356，DOI 10.1088/0264-9381/4/2/015。原有publisher/ADS和作者站失败回执均保留不改。

本次用标题、DOI、作者、Syracuse/preprint及CERN、OSTI、Syracuse SURFACE、Stony Brook等公开域检索，仍未找到可读的原始全文。只有书目、后续论文引用及作者后来的课程讲义。正常打开[作者主页](https://arvind-borde.org/)一次仍TimeoutError；打开[后续论文INSPIRE记录](https://inspirehep.net/literature/2908718)只返回JavaScript要求，无原文。未重试已标记robots non-retryable的IOP route，未重试旧ADS PDF/gateway route，未关闭TLS验证、使用登录、凭据或账户API。

[MaRDI书目页](https://portal.mardi4nfdi.de/wiki/Geodesic_focusing%2C_energy_conditions_and_singularities)仅用于识别可能的路由；[作者后来的课程讲义](https://arvind-borde.org/courses/phy19/PHY19Notes5.pdf)和[后续论文](https://link.springer.com/article/10.1007/s00023-022-01240-7)均未作为1987原定理的数学证据。没有摘抄其定理表述或从中补写原文量词。

| 所需原文项目 | 本次状态 |
|---|---|
| 原定理编号与实际完整陈述 | UNKNOWN |
| 全体/某条最大因果线、类时/类光、完整/半完整的精确量词 | UNKNOWN |
| 双端、每起点、重复区间、积分阈值等平均条件 | UNKNOWN |
| genericity与全局几何入口 | UNKNOWN |
| 结论、时间方向和端点类别 | UNKNOWN |
| G1单线固定方向分离是否违背某项Borde前提 | UNKNOWN，不能宣称已排除其适用 |
| G2同一时空的全局适用与严格超出Borde | OPEN；未由G1分离推断，未称G2已内核闭合 |

实际访问记录及18条检索字符串存于 `logs/tidal_borde_primary_access_bounded_r6_20261125.json`，SHA `abc27b73009aeef975c0cefe5af464d0f573f75c2c28f36cd5a997a9fd5b9d87`。本页只记录一手原文未取得这一证据边界；原矩阵 `notes/SG_TIDAL_LITERATURE_MATRIX_20261124.md` SHA `b8658c454540fa1683952689fd2cb858fa851e531e0b53bfa844634e67d594ee` 保持不变。后续只有合法取得原始全文并核对实际定理，才可改变UNKNOWN或提出对应失败谓词。
