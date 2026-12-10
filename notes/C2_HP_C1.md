# C² HP C1 注册回执

本轮新增 `SingularityLab/Geometry/C2HPDefs.lean`，以实际 `LorentzSpacetimeC2` 对象注册：

- C² 首选图中的非零未来因果/类时锥、由实际 `PWC2` 曲线生成的 chronology 与 causal reachability；
- 实际 C² Ricci convergence、timelike Ricci convergence；
- 沿实际最大 C² 因果测地线的 genericity 与 causal completeness；
- 基于实际 C² causal reachability 的 future/past horismos 与 trapped-set 接口；
- 使用 SG31 实际 Jacobi/frame 数据的 point-source reconvergence 接口。
- 两个无条件的能量桥：点态 causal/timelike Ricci 非负分别推出 SG31 所需的 plateau 平均条件。
- 在 `[Fact (Module.finrank ℝ E = 4)]` 下，`c2_allCausalGeodesicsConjugate_of_complete` 已把实际 C² causal completeness、点态 Ricci convergence 和 C² genericity 接到 SG31 的 timelike/null focusing，得到 HP condition (2) 的实际 C² 共轭对。

源文件和 `audit/C2HPDefsCheck.lean` 已用 `lake env lean -DautoImplicit=false` 输出到 `/tmp/SG40_C2HPDefs.olean` 做源级检查，exit=0；随后对该模块执行 `lake env leanchecker SingularityLab.Geometry.C2HPDefs`，exit=0。

本轮没有把 smooth `LorentzSpacetime` 谓词别名化为 C²，也没有声明 HP 结论。仍缺：嵌入闭 trapped surface 与 compact spacelike hypersurface 的 C² 适配、强因果/ trapped-set 矛盾、三分支 C² HP 根及其全闭包验证。
