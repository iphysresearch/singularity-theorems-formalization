# 实际 C² null screen quotient：最小点上块与 API（2026-11-25 +08）

**NOT COMPILED / OPEN。** 本报告及配套 210 行 `.lean.txt` 是 notes-only 草稿；本代理未运行 Lean、lake、validator 或工程 scanner，未改 production/root/audit/scripts/HEAD/旧回执，未开新代理。读时 HEAD 为 `59ade7fc0252f3cf3150c1aef5ef6666bb3b76df`。Stage26 旧回执不验证这份新草稿。源码与锁定 Mathlib 文件的逐项读时 SHA 见独占 snapshot。

配套草稿：`notes/SG_TIDAL_NULL_SCREEN_QUOTIENT_20261125.lean.txt`，SHA256 `9784d8cfd26852619fec89cc4e46cf2f6b1bedfa74366fcee7ce43c90526e54a`。

## 最小几何定义和真实输入

固定有限维实 normed space E；实际 `M : LorentzMetricC2 E`、x∈M.U、k≠0、M.g x k k=0，dim E=4。

先对真实连续双线性形式 b 写纯点上块：

```lean
Perp b k := LinearMap.ker (b k).toLinearMap
Ray b k := (Submodule.span ℝ ({k}:Set E)).submoduleOf (Perp b k)
Screen b k := (Perp b k) ⧸ Ray b k
```

`span_le_perp` 用实际 null 条件证明 ambient span(k)≤Perp。Ray 是真实 ambient span 在 Perp 中的逆像；没有把一个 quotient 或其性质当字段，也没有用非零/正定条件改变商的底层类型。`mem_ray_iff` 精确为 `∃c, c•k=(v:E)`，不依赖未定义的“等价代表”。

`coordinates b k e v i = b(e i,v)` 是实际 LinearMap.pi。完整真实 null frame 条件仅是实际 b 的数值等式：bkk=bll=0、bkl=−1、k/e 与 l/e 正交、e_i/e_j=δij，加 dim=4。`FormAlg.null_expand` 给 v=−b(l,v)k+Σ b(e_i,v)e_i，因此 kernel(coordinates)=Ray；实际 Σ c_i e_i 给满射。`screenEquiv` 用这个已证明的核等式和已证明满射，调用真实 `quotKerEquivOfSurjective` 构造 `Screen≃ₗFin2→ℝ`。没有把线性等价放入假设。

`actualScreen_nonempty_equiv` 对实际 M 消费 `FormAlg.exists_null_frame (M.lorentz x hx) hk hk0 hdim`；故最外层不需要外供 frame provider。这里 nonempty 是实际 quotient 线性等价的存在，不是 G2 witness 的 nonempty。

## 实际 g 的下降、正定和坐标式

`restrictedForm` 用 `LinearMap.mk₂` 限制实际 b 到 Perp。Ray 在左右 kernel 的证明用实际 v=c k、w∈Perp 及 b 对称。然后 `LinearMap.liftQ₂` 真正构造 `quotientForm : BilinForm ℝ (Screen b k)`，代表元公式为 b(v,w)。

`quotientForm_posDef` 使用真正 quotient induction 和 `mk_eq_zero`：非零商类代表元 v 不可能是 c k，再调用已验 `IsLorentzian.pos_of_perp_null_not_mem`。结论精确为 `(quotientForm ...).toQuadraticMap.PosDef`。没有将“非零且与 null 正交”误判为正长度；k 自身在 quotient 中为零。

`pairing_eq_coordinates` 将实际 g 的下降式化为 C(v)·C(w)，证明来自同一个 null_expand。对任意商类通过两次 quotient induction 可得到相同公式；这一步若需要独立 theorem 可在生产中补一个 wrapper。`screenEquiv` 目前用核等式 transport 定义，若后续要把其 apply 公式作为 simp，可先以 `coordinateLift` 建立实际代表元公式，再证明二者相等；无需在大几何 proof 里强行化简 dependent rewrite。草稿已经有 `coordinateLift_mk`。

## 实际 Riemann 的下降

使用实际 constructed `M.riemOp x k k`，不是自由 K 或 curvature 字段：

1. `M.g_riem_tangent hx v k` 证明其像在实际 Perp。
2. v∈Ray⇒v=c k，实际线性和 `M.riem_self k k` 证明 actual tidalOnPerp(v)=0。
3. `Ray.mapQ Ray tidalOnPerp` 构造真实 `tidalOnScreen : Screen→ₗScreen`。
4. `tidalOnScreen_mk`、`quotient_tidal_pairing`、`coordinate_tidal_mk` 给实际代表元计算；取 v=e_j、w=e_i 得实际 `Kij=g(e_i,R(e_j,k)k)`，符号与生产 tidalA 一致，无额外负号。

**API 名称校正：** 已验 `LorentzMetric.riem_null_well_defined` 在 smooth `Frame.lean:177`；当前未查到同名 `LorentzMetricC2` theorem。草稿不错误调用 smooth 声明，而用 C² 的 `riem_self`（C2AlongLocal:44）、`g_riem_tangent`（:139）和真实 riemOp 线性直接证明所需下降。曲率接口不需要把 null/lorentz 结论存到字段；x∈M.U 必须保留，因为实际曲率对称/metric compatibility 在 U 内使用。

## 已核对的锁定 Mathlib API

| 精确 API | 实际位置及要点 |
|---|---|
| `Submodule.submoduleOf` | 实际 subtype inclusion 的 comap；Ray 正是 ambient span 的限制 |
| `Submodule.mem_span_singleton` | Span/Defs:449，`x∈R∙y ↔ ∃a,a•y=x`，注意等号方向 |
| `Submodule.span_singleton_le_iff_mem` | Span/Defs:546，用于 span≤Perp |
| `Submodule.liftQ`, `liftQ_apply`, `liftQ_mkQ` | Quotient/Basic:120/125/129；输入 p≤ker f |
| `Submodule.mapQ`, `mapQ_apply` | Quotient/Basic:174/179；输入 p≤comap f q |
| `Submodule.Quotient.mk_eq_zero` | Quotient/Defs:98；mk v=0 ↔ v∈Ray |
| `Submodule.mkQ_surjective` | Quotient/Defs:237；真实每类有代表元 |
| `Submodule.Quotient.induction_on` | Quotient/Defs 中实际依赖 quotient elimination；生产多处已采用 `induction_on p q` 模式 |
| `LinearMap.liftQ₂`, `liftQ₂_mk` | Quotient/Bilinear:28/38；分别需要左右 ker，不可只消去一槽 |
| `LinearMap.quotKerEquivOfSurjective` | Isomorphisms:47；apply_mk:57；输入真实 Function.Surjective |
| `LinearMap.BilinMap.toQuadraticMap` | QuadraticForm/Basic:676；apply:682，真实值 B q q |
| `QuadraticMap.PosDef` | 同文件:1101，精确 `∀q,q≠0→0<Qq` |

可先生产尝试前三块：Perp/Ray/coordinates → kernel+surjective+equiv → restrictedForm/liftQ₂/PosDef，再加 ActualC2 的短 actual R 包装。约束未编译风险主要是 CLM/subtype/flip 的 definitional 展开及 Fin2 sum 的 simp，生产须以真实失败逐项修复；不提升 heartbeat 掩盖类型错误。草稿无 axiom/sorry/admit/provider。

## 与已有 gauge/六函数的边界

已有 `c2_tidalA_add_tangent` 是任意点态代表 shift 的曲率不变，`c2ScreenLift_indexDensity_gauge` / `indexForm_gauge` 则通过实际 `D(N+ρk)=DN+ρ′k` 给物理 index 不变；可微性和端点条件分开，时变 ρk 不称 full parallel。已有 `C2ScreenRepresentative`、`C2ScreenLiftLinear` 可在此 quotient 骨架之后消费。

本点上 quotient 不构造 quotient bundle 的拓扑、连续截面、下降联络或 parallel transport；不声称任意 frame O(2) 常值相容、仿射/时间反射六矩阵变换已经完成。沿真实 G/D 的下个 wrapper 可令 b=Mγ(t).g(chartAt...); 每个 t∈D 分别应用，始终保留实际域。G1、G2/H/N、G3、finalV 及总 goal 仍 OPEN；本草稿不改变 Stage26 的实际共轭点结论，也不产生有限仿射端点。
