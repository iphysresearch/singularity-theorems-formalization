# 预定三谐波的纯反射：最小候选（2026-11-25 +08）

**NOT COMPILED。** 43行txt只给纯scalar/matrix恒等式，未运行Lean/lake/validator/scanner，未改生产/root/audit/scripts/HEAD/旧回执，未开代理。不引用Jacobi/焦点或实际仿射几何。Stage31 final通知到齐即暂停转独立review。

草稿 `notes/SG_TIDAL_HARMONIC_REFLECTION_20261125.lean.txt` SHA c3198f23528f53e350f5b1815305ce2126e1509fbad17caf1308b54bfb5e2a2f。

使用实际已有tidalHarmonic ω i u，其三分量hω(u)=(1,cos(ωu),sin(ωu))。明确真实矩阵

```text
Hω=[[1,0,0],[0,cosω,sinω],[0,sinω,−cosω]].
```

ω(1−u)=ω−ωu，Real.cos_sub/sin_sub直接给hω(1−u)=Hω hω(u)。H对称，sin²ω+cos²ω=1逐项给HᵀH=HHᵀ=I。第二/三分量都需cosω与sinω混合；不能把一般窗口反射误作diag(1,1,−1)。

实际 `tidalEndpointCutoff δ u=F(u/δ)F((1−u)/δ)` 的反射只交换两个乘法因子，故任意δ/u有χδ(1−u)=χδ(u)，不需要假设F自身反射对称，也不额外要求δ>0才能得到这个代数式。δ>0/plateau等在原其他消费者中另列。

一般χ**不能假定对称**：必须定义χhat(u)=χ(1−u)。只有已证明χhat=χ时，才说反射保留原同一fixed-cutoff六空间；否则得到变更cutoff的另一实际族。未来TidalSix仍是Fin3×Fin2（harmonic×screen），只在harmonic槽作用Hω、screen槽保持Id；本43行稿未构造或消费6×6反射矩阵，不把Fin3×Fin2暗换为Fin6。

拟新增名字在SingularityLab.MatrixODE：tidalHarmonicReflection、tidalHarmonic_reflect、transpose、transpose_mul、mul_transpose、tidalEndpointCutoff_reflect。全部未编译；潜在Lean风险仅Matrix literal !! notation/有限索引simp/三角恒等式归一化，实际compiler若修生产副本则保留本txt历史。

actual S/γ/实际最大D、负斜率速度与time orientation、升序窗口端点、导数反射、真实interval积分换元|alpha|、6×6矩阵/negative certificate affine反射、Jacobi共轭/端点以及bundle/connection均不在本候选结论。G1/G2/HN/G3/新finalV/总goal继续OPEN。
