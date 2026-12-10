# 通用双 null 双线性形式代数草稿

2026-11-25 +08。**NOT COMPILED / NOT IMPORTED**。唯一 Lean 文本为 `notes/SG_TIDAL_DOUBLE_NULL_BILINEAR_ALGEBRA_20261125.lean.txt`（210行；SHA `b4897d287d6e1f36f871da076cf135210988be204d220bffb90941cd559f220e`）。本代理只读生产与mathlib，仅写新notes/logs；零Lean/lake/validator命令，不修改生产、根、audit、HEAD或旧回执。root可从此草稿独立转生产并按真实失败修复，草稿历史状态不因此变为已验。

## 实际定义和准确输入

工作在现有实 normed space E，无有限维、坐标图、正则性、曲线或全局因果假设。输入一个实际连续双线性形式 b0、`hb0 : IsLorentzian b0`、实际向量 T/S 与准确配对

`b0(T,T)=−1, b0(S,S)=1, b0(T,S)=0`，

以及实际标量 A/B，**仅** `−2<A+B<2`。对称性由hb0.1使用；S/T线性独立等不作为额外字段。定义实际 CLM

`u=−b0(T,·), e=b0(S,·), θ±=(u±e)/sqrt2`，

`b=b0−A coframeSquare(θ+)−B coframeSquare(θ−)`。

`coframeSquare` 是已验真实连续双线性形式，非抽象tensor provider。草稿先将两个实际sqrt因子的乘积证明为1/2，导出对任意实际V/W的 `updated_apply` 展开；不把规范化平方设为输入。

## 从真实残量推出正性

实际定义 W(V)=V−u(V)T−e(V)S，P(V)=b0(W,W)+c u(V)²+d e(V)²，其中 c=1+(A+B)/2>0、d=1−(A+B)/2>0 直接由标量上下界得到。

实际双线性运算证明：

- V=uT+eS+W，b0(T,W)=b0(S,W)=0；
- b0(W,W)=b0(V,V)+u²−e²；
- W=0时b0(W,W)=0，W≠0时由原始 `hb0.pos_of_perp_timelike` 得b0(W,W)>0；
- V≠0且u≠0时c u²>0；u=0、e≠0时d e²>0；二者全零则实际W=V≠0，由同一原始Lorentz引理得正性。

所以 `positiveRemainder_pos` 的P>0是**证明结论**。它不使用新b的Lorentz性，亦不将P正性、residual正性、因果方向等塞入结构字段。`IsLorentzian.pos_of_perp_timelike`准确接口在 `Geometry/Lorentz.lean:126`；所需正交方向是b0(T,W)=0，无有限维要求。平方正性用mathlib实际 `sq_pos_of_ne_zero`。

## 真正消费的代数恒等式与结论

草稿证明实际展开

`b(T,V)=−c u−(A−B)e/2`，

`b(V,V)=b0(W,W)−c u²+d e²−(A−B)ue=P(V)+2u b(T,V)`，

及 `b(T,T)=−c<0`。不需要A−B的任何额外界。

`isLorentzian`直接使用工程的 `IsLorentzian` 定义：先证实际b对称，取T作真实timelike witness；V≠0且b(T,V)=0时，上式给b(V,V)=P(V)>0，故T的b正交补正定。整个证明不循环引用新b的Lorentz性。

在额外实际向量条件V≠0、b(V,V)≤0下，`causal_time_product_neg`从P>0和同一恒等式推出u(V)·b(T,V)<0。`future_iff_time_pos`再分符号证明

**`b(T,V)<0 ↔ 0<−b0(T,V)`**。

这是点态因果锥/时间定向结论，未预设future条件，也没有将chronology或时间函数严格单调作为输入或直接结论。T无需在新b中仍为unit：真实长度是−c。

## 最小生产尝试顺序与边界

建议先复制实际definitions、sqrt pairing、updated_apply、residual三块；再验P positivity；最后验actual identity、IsLorentzian和future iff。均只用已存在Lorentz/coframeSquare加实代数，未依赖径向S或Q/L构造。源码中先验数值假设就只有A+B上下界；未来cutoff构造仍须独立证明这些界，不能由本条件定理倒推出幅度满足界。

本稿不重复root正推进的实际径向S、unit配对、η=b0(S,·)和局部metric构造；未证明它们可满足此通用接口。也没有微分、全域smooth gluing、实际新N、Spacetime、chronology、完整线、紧S³、Good、双门、allmaxgeneric/allcomplete H/N或最终G2见证。G1/G2/G3/新最终V全部保持原OPEN边界。

所有Lean proof仅为待实际elaboration/内核检查的代码候选；可能仍需wrapper/simp/rw类型修复。这里的解析核对和读时SHA不借Stage16或未来生产回执。已完成源读时快照与新文件回读，位置见 `logs/tidal_double_null_bilinear_draft_snapshot_20261125.json` 及配对readback。
