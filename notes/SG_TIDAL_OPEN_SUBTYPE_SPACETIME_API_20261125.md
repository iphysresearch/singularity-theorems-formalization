# 任意实际开域 Lorentz metric → subtype spacetime：API 检索与最小接口

2026-11-25 +08。状态：**只读API核对与待实现接口；NOT LEAN PROVED**。未运行Lean/lake/validator，未修改生产/root/audit/HEAD/旧回执；只写本项目新notes/logs。源读时SHA见配对snapshot。这里只给最小lemma图，不新写完整长工厂，不构造或完成G2。

## 结论：现有实例可抽取，未找到完整通用开域工厂

- `Geometry/PlaneWaveMetric.lean:46 LorentzMetric.globalSpacetime` 已存在，其实际输入为M、`M.U=univ`、T、`Continuous T`、∀y M.g y(Ty)(Ty)<0；返回LorentzSpacetime E E。环境是实normed space、FiniteDimensional和Fact(finrank=4)。它不能直接用于真开子集，不能把M.U改成univ以绕过domain义务。
- `RadialWarpSpacetime.lean:76 RadialWarp.spacetime` 固定 `Carrier={z//z∈RadialWarp.domain}`、实际radial metric及timeVector。它的15–22、42–74行是可参数化的拓扑/单包含图部分；23–40行具体point与path-connected证明不属于通用工厂的默认结论。
- `BounceWindowSpacetime.lean:97 BounceWindow.spacetime` 固定Window、metric、ev0。44–94行同构造实际包含图/单atlas；150行起已有特别有用的ambient geodesic字典。
- `C2HalfDefs.lean` 是固定半空间的C²实例，也不是任意actual smooth metric开域工厂。

## 明确而易遗漏的非空输入

`Topology.IsOpenEmbedding.toOpenPartialHomeomorph` 在mathlib `Topology/OpenPartialHomeomorph/Basic.lean:222` **真实要求 `[Nonempty X]`**。源/逆函数是全函数，不能仅由开性生成它。RadialWarp在chart之前实际给point/carrierNonempty，BounceWindow给origin/windowNonempty。

因此第一版工厂应显式使用 `M.U.Nonempty` 或 `[Nonempty {z:E4 // z∈M.U}]`，由实际点witness提供。它不表示存在完整测试线，不推连通性或same-spacetime trapped carrier。若未来要支持空域，需要另作空atlas分支；本目标不需要把此边界隐藏。

## 建议最小泛化接口（声明候选，未实现/未编译）

最省实际义务的首版是让metric自身提供开域，不重复输入未定义regularity：

```lean
-- proposed namespace OpenMetric, not existing declarations
Domain (M : LorentzMetric E4) := {z : E4 // z ∈ M.U}
-- Explicit nonempty typeclass supplied from a real point of M.U.
openSpacetime (M : LorentzMetric E4) [Nonempty (Domain M)]
  (T : E4 → E4) (hTc : ContinuousOn T M.U)
  (hTt : ∀ z ∈ M.U, M.g z (T z) (T z) < 0) :
  LorentzSpacetime E4 (Domain M)
```

必要的Topology/T2/SecondCountable继承真实subtype结构；M.isOpen_U给实际包含映射开嵌入。metric的真实C∞/Lorentz性已经在M.smooth/M.lorentz中定义，工厂无须重复增加它们为抽象新字段。时间场只需真实 `ContinuousOn T M.U` 和域上timelike，不要求T全空间连续或平滑。返回对象是**新域的实际subtype**，不是旧RadialWarp.Carrier。

若希望carrier仅由U而不依metric，另选 `U : TopologicalSpace.Opens E4`，构造 `OpenDomain U`，再输入M.U=(U:Set E4)。Opens自身记录已定义的真实开性。不要用未在实例目标中出现的裸hU参数，造成ChartedSpace实例推断歧义。首版 `Domain M` 更少搬运等式。

### chart/atlas最小lemma图

1. M.isOpen_U.isOpenEmbedding_subtypeVal → actual inclusion chart，source=univ、target=M.U、apply=Subtype.val。
2. `chart.singletonChartedSpace chart_source`；`chart.singleton_hasGroupoid chart_source _`；`singletonChartedSpace_mem_atlas_eq` 消去任意atlas chart，`chartAt_eq`及apply保持实际包含坐标。
3. self-transition source=M.U；在该真实域上transition值=id；由M.isOpen_U.mem_nhds建立实际邻域germ，再 `.fderiv_eq` 得导数CLM.id。不能把域上的点等式直接在全空间求导。
4. LorentzSpacetime.metric在唯一chart取同一M；domain由chart_target精确等式给出；metric compat通过self-transition/id导数证明。
5. timeField在唯一chart取同一真实T；timeField_timelike/cont使用上面两个明确输入；timeField_compat在singleton过渡下等于同一个M.g(T,T)<0。此字段是转换后时间向量的**负配对**，不是默认向量相等字段。

工程的 `LorentzSpacetime`（Spacetime.lean:145）要求HasGroupoid，并不要求额外IsManifold字段。若后续消费实际manifold API，可由mathlib `OpenPartialHomeomorph.isManifold_singleton` 或 `IsManifold.mk'` 从已经构造的同一atlas/groupoid得到；不应增加一个外供“smooth manifold”结论来替代atlas证明。

### 准确 mathlib 位置

| 文件 / 行 | 真实接口 |
|---|---|
| Topology/Constructions.lean:389 | IsOpen.isOpenEmbedding_subtypeVal |
| Topology/OpenPartialHomeomorph/Basic.lean:222 | IsOpenEmbedding.toOpenPartialHomeomorph，需Nonempty源 |
| 同文件:249、258、263 | Opens.openPartialHomeomorphSubtypeCoe，显式Nonempty subtype；source=univ/target=U |
| Geometry/Manifold/HasGroupoid.lean:215、222、230、237 | singletonChartedSpace / chartAt_eq / mem_atlas_eq / singleton_hasGroupoid |
| Geometry/Manifold/IsManifold/Basic.lean:787、989 | IsManifold.mk' / OpenPartialHomeomorph.isManifold_singleton |

## 真开限制：metric域与载体必须一起改变

未找到已有通用 `LorentzMetric.restrictDomain`。它可由真实5字段直接新增，接口应为

```lean
-- proposed only
restrictDomain (M : LorentzMetric E4) (V : Set E4)
  (hV : IsOpen V) (hsub : V ⊆ M.U) : LorentzMetric E4
-- U=V, g=M.g, smooth=M.smooth.mono hsub, lorentz=M.lorentz restricted
```

然后将restrictDomain喂入openSpacetime，并分别证明V非空及T在V上time条件。这正是未来Good/component/gates载体需用的新subtype；**不能**把原M送到target=V的chart，因LorentzSpacetime.domain要求metric.U=chart.target精确相等，只有V⊆M.U不足。

这个实际限制保留完整环境函数g=M.g，不把metric在域外改成截断零。故从实际Γ定义（LeviCivita:102）及actual Riem/Ricci定义，可尝试rfl证明restrict的Γ/riem/ricci与M同函数；或使用已验actual jet比较引理。新对象满足Lorentz等性质仍只在V，不能扩大其valid域。这里只登记待证consumer，不称其Lean已存在。

## 最小消费者字典与 same-I/germ 边界

建议随工厂证明实际 `metric/met`、`g`、`timeAt`、`ricci`、`vel`、`ricA` 包装公式；singleton chart下可沿用BounceWindow.spacetime_metric/met/g/ricci/timeAt/geodesic_iff/vel/ricA的形状。另复用RadialWarp `rep_chart_id` 的**整函数**相等以及 `covDA_coordinate`，不能只给rep点值后擅自求导。

关键新泛化consumer应接收已实际给出的G:ℝ→Domain M和原I：

```lean
-- proposed only, proof copied structurally from BounceWindow:150
(openSpacetime M ...).IsSpacetimeGeodesic G I ↔
  M.IsGeodesic (fun s => (G s : E4)) I
```

既有真jet传递可直接复用 `MetricJetAlong.lean`：`covD_eq_of_firstJet`、`IsGeodesic.of_firstJet`，后者准确要求同一γ/同I和逐点γ(s)∈接收metric.U。只有真实univ曲线可用 `isMaximalGeodesic_univ_of_firstJet` 立即封最大性；不把proper I/D的jet接触称作最大性传递。

若坐标γ只在proper I内落入V，它还不是类型ℝ→V的全函数。需明确构造I外的延拓/默认点并以I的开性证明实际局部坐标germ，或直接以已经给出的subtype曲线为consumer输入。完整测试线若实际全ℝ成员已证，则可直接逐s构造⟨γs,hmems⟩。不得因包装困难偷设I=ℝ，也不能遗漏真实最大域D。

same-germ具体消费者已存在于Stage15/16：Γ_eq_of_firstJet、riem/ricci_eq_of_secondJet、doubleCoframe_metric_firstJet/Rm_screen及RadialWarp quadraticMetric_firstJet/Rm_screen/PointTidal_eq。它们保留接收metric的真实域成员；工厂可用met=M的实际等式消费，不能让工厂暗中假定germ已证。

smooth→C²可直接用已存在 `LorentzSpacetime.toC2`，它保持同一个新X和atlas；`C2SpacetimeBridge.toC2_isSpacetimeGeodesic_iff/toC2_isMaximal_iff`、`C2AlongBridge.toC2_covDA/riemA/ricA/nullFrame_iff`等消费。不把旧Carrier上C²数据当成新Subtype V数据。

## 仍独立开放

非空仅是一个实际点；factory不证明PathConnected、chronology、完整测试族非空、sameS全局结构或G2。未来compact S³必须另证全carrier成员及实际嵌入/切映射；W>0本身遗漏S³上的W=0点。Good开域/选定连通分量/双门载体的实际开性与所有所需点/线成员都必须证明。域限制可改变最大域与可延拓性，不能从原域自动保留完整线、所有maximal generic或曲率平均全称条件。

本次检索和只读辅助结论一致：无现成任意非空开域smooth工厂，最小新增集中于已有实际包含图实现的参数化；未重复root实际径向S/局部quadraticMetric构造。所有新goal保持原OPEN边界。
