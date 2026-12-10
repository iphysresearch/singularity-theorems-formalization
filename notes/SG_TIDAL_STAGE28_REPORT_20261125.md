# Stage28：实际类光屏幕商空间、Riemann 下降及真实迹

2026-11-25 +08。测试 HEAD `dee87610816ac1788919c1c8d5df7c49b95f9a00`。**有界数学模块、生产根、实际类型/公理消费者与源码扫描全部通过；独立复核另登记。G1 PARTIAL，G2/G3/新最终V OPEN，goal ACTIVE。原 A∧B∧V 验收保持。**

四模块370行36公开声明；累计116模块11456行1304公开声明。四模块已实际入生产根；只 import SingularityLab 的163 examples消费者已通过。完整真实类型、全部假设和公理见最终清单。

| 新模块 | 行/public | SHA256 |
|---|---:|---|
| NullScreenQuotient | 185/22 | `8e67d7f700cf824fdf2cecc30ec2ce269682e7d907232517e6bfefab457e58ce` |
| C2NullScreenOperator | 62/7 | `4dfe20d067e9811c47c4ee4b15ded1a57a2350887008e2f2c5972ace3a6195a4` |
| C2NullScreenSelfAdjoint | 71/4 | `689466120fc3fc16de293c669971c8e619365b449f3696cdfcbc94b038107c74` |
| C2NullScreenTrace | 52/3 | `b1623381a2aba7eaa419773320cb1070fb720d55ece3d7bd2e1a89bf8e853b5e` |

## 实际对象和证明

NullScreenQuotient.Perp 是实际连续度规余向量 b(k,-) 的 kernel；Ray 是实际 ambient span{k} 的 submoduleOf；Screen 是这两个实际空间的商。商类型不隐藏 null 证明、frame 或任意 provider。双线性型从真实 b 限制到 Perp，经两槽 kernel 消去 Ray 后 liftQ₂。非零商类代表不能落在 span{k}，真实 Lorentz 正定性给 quotientForm.toQuadraticMap.PosDef。

coordinates 是真实 b(e_i,v)，证明 kernel 恰为 Ray、实际 screen 线性组合给 surjectivity。coordinateLift 经实际商下降并证明单射/满射；screenEquiv 直接 ofBijective 该 lift，screenEquiv_mk 真正计算为真实度规配对。pairing_eq_coordinates 从真实 null_expand 和 Perp 条件推出度规等于坐标 dot。

C2NullScreenOperator 的 tidalOnPerp 是实际构造 R(v,k)k，g_riem_tangent 保证像仍在 Perp；R(k,k)k=0 和真实线性性杀掉 Ray，mapQ 构造 tidalOnScreen。quotient_tidal_pairing 与 coordinate_tidal_mk 将真实商算子分别计算成 g(w,R(v,k)k) 与真实矩阵项。这里采用正号 A[v]=[R(v,k)k]，与既有 actual Jacobi 方程 J''=-R(J,k)k 一致。

C2NullScreenSelfAdjoint 通过两个实际 quotient induction、实际 metric symmetry 与 tidal_form_symm，证明 quotientForm.IsSelfAdjoint tidalOnScreen；不是仅假设选定矩阵对称。实际 screen e_j 的类映为 Pi.single j 1，逆标准基即真实类；逐项证明 Ψ.conj A 的真实 toMatrix 恰为 g(e_i,R(e_j,k)k)。

C2NullScreenTrace 经实际 trace_conj' 将商空间 trace 移至真实 Fin2 坐标，toMatrix 精确计算与实际 ricci_null 给 tr A=actual Ric(k,k)。最终 trace_tidalOnScreen 与 actual_screen_operator_spec **不输入外部 frame**：由 M.lorentz、非零 null k 和真实维数4构造 l/e。实际 PosDef、自伴和 Ricci 迹三个结论由定理组合，未藏在结构字段中。

## 全部假设与控制状态

纯 b 层明确 NormedSpace/FiniteDimensional；下降需要 symmetry，PosDef 需要实际 IsLorentzian、bkk=0、k≠0。坐标等价/坐标矩阵的中间代数明确真实 l/e、null/perp/orthonormal 和 finrank4。实际 M 层有 C² LorentzMetric、x∈M.U；自伴与下降不额外要求输入 nullness。最终实际 trace 与三合一 spec 只需 x 在真实 domain、非零 null k、finrank4；frame 条件由真实 Lorentz 签名证明。Nonempty actual linear equivalence 同样由真实 frame 构造，hx 明确保留在公开类型。

这些是点上的真实商空间定理，**尚不等于沿曲线的 quotient bundle/connection、任意平行标架 O(2) 变换、实际最大 D 的 affine/reflection 相容性**。G1 这些义务继续 OPEN。此前六维矩阵/实际共轭消费者保持，Stage28 不宣称全局不完备、最终 gated G2 的 H/N、G3 或新最终 V。

## 增量命令与真实失败

tidal_null_screen_quotient_r4：lake build SingularityLab.Geometry.NullScreenQuotient SingularityLab.Geometry.C2NullScreenOperator，真实 rc0/integrityPASS，8745jobs/965项。r1 Fin2 Kronecker case、kernel 属性显式改写、mk_eq_zero 命名 p；r2 proof-only hx 需 include；r3 include 必须在 doccomment 之前。均新 tag 重验，旧失败目录未改。

tidal_null_screen_trace_r1 的实际 selfadjoint 模块 Built，但 trace 文件复制错误：root 从注释内字符串 import 截断，留下 “import below”，导致 unknown module prefix below。改为精确首行 startswith(import ) 复制，不改变数学；该失败总体 rc1，不能当 PASS。tidal_null_screen_trace_r2：lake build SingularityLab.Geometry.C2NullScreenTrace，真实 rc0/integrityPASS，8747jobs/967项。未提高 heartbeat，无 axiom/sorry/provider。

## 下一步

沿同一 actual G/D 两套 full parallel null frame 的实际常数配对/O(2)/gauge；实际 quotient connection 与 K 变换；actual D 仿射平移/缩放/反射和预定六维试探矩阵 congruence。G2 新 restricted carrier 的 wholeΣ0 实际嵌入/compact/nonempty 转移、Good/gates/component/高速TL与NL同S完整族、ALLcomplete 因果门控及有限窗口 ODE 连续性；G3 N 冻结、旧条件蕴含、TL 矩阵/三支/时间对偶/有限未取到最大仿射端点、文献比较与新最终 isolated clean/fullfresh V 仍 OPEN。

## 最终实际阶段回执

三run全部 FINISHED、八字段实际rc0、外部integrityPASS；968项source pre/post/current逐字节一致，统一manifest SHA `cc77d2b84234519dfe98e290721f5c39b0c0e9582eca8887897a7f3f7e31da6f`。

| run | 实际命令 | 结果 |
|---|---|---|
| tidal_stage28_root_r1 | lake build SingularityLab | rc0，9411jobs |
| tidal_stage28_consumer_r1 | lake env lean -DautoImplicit=false audit/NullScreenQuotientCheck.lean | rc0，1304实际公开类型/逐项允许公理，163examples |
| tidal_stage28_scan_r1 | python3 -I scripts/sg_abv_source_scan.py audit/NullScreenQuotientCheck.lean | rc0，706生产/audit文件，0findings |

完整实际类型/全部假设与逐声明公理 `logs/tidal_stage28_public_declarations_20261125.json` SHA `ee07ea04babf855cf8b6ebdab7df2e401f0a470ed0e0856347987ea1e8d12abe`。全部只使用 propext/Classical.choice/Quot.sound 或其子集。新增5个消费者实际消费 E4 上 quotient equivalence、正定性、自伴、真实 Ricci trace 与 Riemann quotient pairing，非仅 #check。四新模块已入生产根。此为有界阶段回执；不冒充新最终 isolated clean/fullfresh V。

## 独立最终有界复核

SUPPORTED_BOUNDED_STAGE28_ACTUAL_NULL_SCREEN_QUOTIENT_OPERATOR_AND_TRACE，无阻断。实际review `logs/tidal_g1_stage28_independent_review_20261125.md` SHA `d8ba1a52838b7b36e651d6a266a1b575bdbd9cd5bb3d954ee4f45a6ac29ba59c`；snapshot SHA `c3fb8602d9a7dc80148d4c1634b5f292d5ec688b6e315dee9c711a0153ae3061`；readback SHA `a4200809467a31ba69c13a0daaaed33742286ab41ba42f2bcdcbb685fbc5b055`。独立snapshot绑定追加本节前report 9715b12d6251418c5da3bb306849ff662c18d373be30093db7f87067a43e9850，源/根/audit/1304清单及三run968项均实配；不改旧snapshot。所有后续parallelframe/restricted S3/chrono草稿仍NOTCOMPILED，不属本阶段。
