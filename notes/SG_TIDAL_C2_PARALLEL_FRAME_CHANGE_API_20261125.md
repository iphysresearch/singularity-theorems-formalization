# 同实际 γ/D 的 full-parallel null frame 比较：API（2026-11-25 +08）

**NOT COMPILED / OPEN。** 配套118行txt是新notes-only候选，未运行Lean/lake/validator/工程scanner，未改production/root/audit/scripts/HEAD/旧回执，未开子代理。读时HEAD `dee87610816ac1788919c1c8d5df7c49b95f9a00`。Stage28当前root/consumer通过不验证这份后续草稿。

草稿 `notes/SG_TIDAL_C2_PARALLEL_FRAME_CHANGE_20261125.lean.txt` SHA256 `a1948a9d6be4b0cf5840254557fd0723c3f3c8f383413065c970fa4dac43472e`。

## 精确输入与结论

真实 `S : LorentzSpacetimeC2 E X`，实际C∞ atlas/有限维normed实模型，`finrank ℝ E=4`；同一 `γ : ℝ→X`、同一实际 `D : Set ℝ`、t₀∈D，以及两套实际 `S.IsNullFrameAlong γ l e D` / `S.IsNullFrameAlong γ l' f D`。

IsNullFrameAlong字段已实际包含：geodesic（D open/preconnected/nonempty以及实际局部仿射方程）、l/e的实际full parallel（含AlongDiffAt和真实covDA=0）、k=vel γ为null、gkl=−1、screen正交/orthonormal。草稿没有忽略这些正则性/域假设，亦未用新抽象regularity字段代替。t₀合法成员显式保留；既不预设D=univ，也不要求D最大，故可原样用于真实proper最大域。

显式定义固定实矩阵/向量：

```text
O_ij := S.gA γ (e i) (f j) t₀
η_j := −S.gA γ l (f j) t₀.
```

目标为OᵀO=I、OOᵀ=I，以及**∀t∈D,∀j**，实际preferred-chart向量恒等式

```text
f_j(t)=Σ_i O_ij e_i(t)+η_j vel γ(t).
```

索引约定旧e在行、新f在列；因此未来实际tidal变换应为Knew=OᵀKold O。旧smooth FrameChange.frameChange定义为g(e'_i,e_j)，是这里的transpose；不得直接移植而漏一次转置。

## 可执行最小证明链

1. `IsParallelAlong.gA_const S hF.geod (hF.parallel i) (hF'.parallel j) ht ht₀` 给每个O系数沿全D等于同t₀值。再以hF.parallel_l与hF'.parallel j得到η系数常值。无需微分真实曲率，亦无需重新粘接charts或选择一个D外延拓。
2. 每个t∈D调用已验FormAlg.null_expand，b取实际 `(S.met (γ t)).g (chartAt E (γ t) (γ t))`，k=vel γ t，old l/e，v=f_j(t)。代入第1步常值，最后交换两加项，给全D真实向量式。没有先假设quotient/frame兼容结论。
3. 纯点helper `FormAlg.screenOverlap_transpose_mul` 按已验C2PointConeFrame.frameMatrix_orth证明模板：展开f_i，用真实b(f_i,f_j)=δij及b(k,f_j)=0，得到Σ_m O_mi O_mj=δij，即OᵀO=I。只需要new f⊥k且orthonormal；无需l=l'或orientation相同。
4. 在t₀调用真实point helper，得到固定OᵀO=I；用准确 `Matrix.mul_eq_one_comm_of_card_eq (Fin 2) (Fin 2) ℝ rfl` 得OOᵀ=I。无需捏造未查到的短lemma名，也不必额外引入det假设。允许det±1。
5. 拟议公共`nullFrame_const_orthogonal_change`合取以上两向正交与全D实际展开。O和η来自实际固定pairing，不作为自由控制输入。

## 已核对 API 与未闭边界

- `LorentzSpacetimeC2.IsParallelAlong.gA_const`：C2Along:301，实际输入hγ、两个IsParallelAlong、s/t∈D；proof使用实际metric compatibility及D open/preconnected。不能删D的几何假设，仅凭某点parallel推全域常值。
- `LorentzSpacetimeC2.IsNullFrameAlong`：C2AlongDefs:103，两个实际frame包含full-parallel companion与screen。
- `FormAlg.null_expand`：LorentzFrameAlg:171；实际对称form/null/交叉/正交/dim全列出。取b时必须**应用实际chart点**，不能把整函数M.g当成点上CLM。
- `LorentzSpacetimeC2.C2PointConeFrame.frameMatrix_orth`：C2PointConeFrameInvariant:47，已验点上模板；这里新增一般沿线wrapper而非声称旧声明已经覆盖任意γ/D。
- `Matrix.mul_eq_one_comm_of_card_eq`：锁定Mathlib/Data/Matrix/Mul:1251，假设IsStablyFiniteRing R（ℝ满足），等基数矩阵A*B=1 iff B*A=1。实际FrameChange.lean已有同一调用范式。

txt待真实compiler检查主要为gA点值的defeq、simp map_smul/CLM应用及有限sum归一化；数学不需增加控制字段或提高heartbeat。本任务不加三图复合、K/六矩阵/index congruence、affine/reflection或quotient bundle联络结论。

η常值依赖**full parallel**。若仅quotient-parallel代表允许时变η(t)k，就不能套此处η常值；需独立使用已有物理index gauge恒等式。结论仅在D，不能全函数改写D外；后续求导需先用D open取得真实germ。G1/G2/HN/G3/新finalV/总goal仍OPEN。restricted S³两稿保持NOT COMPILED暂停；Stage28最终回执到齐后优先有界独立复核。
