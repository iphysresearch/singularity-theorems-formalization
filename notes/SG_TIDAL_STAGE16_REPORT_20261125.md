# Stage16：实际径向共向量、二次振幅与条件潮汐矩阵

2026-11-25 +08。**本有界阶段根构建、真实类型/公理消费者、源码扫描已通过；独立复核另附。G1 PARTIAL，G2/G3/最终V OPEN，goal ACTIVE。** 原A∧B∧V验收保持；不作为本轮最终V。测试基线HEAD `a109c82531ac96f987e821be31d471bd356895fa`，本阶段checkpoint另绑定post-checkpoint回读。

新4模块492行64公开声明、1个private实际C∞→C²辅助引理；累计60模块6454行745公开声明全部入根。真实类型/全部假设及公理在 `logs/tidal_stage16_public_declarations_20261125.json`，SHA `8a3a19791d3c11d1eb24a5f32c0722b27a989e2851b109412deb4b6164ad3077`。private c2_at不冒充公开名称，其证明是根消费者所用公开定理的真实依赖。

| 新模块 | 行 / 公开声明 | 实际源SHA256 |
|---|---:|---|
| RadialWarpQuadraticAmplitude | 135 / 17 | `423d624637830cd78a4302c78c958c6813f0c2ef58b087df30a3acec55112e82` |
| RadialWarpNullCoframes | 85 / 18 | `0ed082e5c1cd4fcf4d041ea3f6a0b3868e35b98a1e17d62a721202d49fd2efec` |
| RadialWarpNullCoframeValues | 130 / 21 | `b0372da067f5bf7b3a9b2ba778c18a98142c37989625ebc3a165cf1633ce5d6c` |
| RadialWarpQuadraticMetric | 142 / 8 | `cfc2b4b4d778641cf9075ab308c6d31af2c1ca3d1b6fe0d48facb257d0e0283e` |

## 1. 实际振幅，不冻结系数导数

在同一actual punctured E4/domain、same cosmicTime及辅助坐标Euclidean form上，实际transverseCoordinate i=proj(i+2)，定义实际Cij(z)=a(t(z))²/R(z)·Q(t(z))ij、四个实际项Cij(z) z(i+2) z(j+2)及它们的真实和quadraticAmplitude。若实际a与每个Qij全线C∞，证明amplitude在真实punctured开域C∞。不要求Q对称。

对所有实际P=exp(t)(cosφ,sinφ,0,0)证明A(P)=0、实际DA(P)=0，及全部真实D²A(P)(U,V)公式。实际variable-coefficient乘积微分使所有系数导数项由横向坐标零消失；没有输入Hessian字段或将点值一阶jet=0求导。

在已经构造的实际screen `e_i=exp(t)/a(t)·ev(i+2)`，仅需a(t)≠0，证明

**`D²A(P)(e_i,e_j)=Q(t)ij+Q(t)ji`**。

系数中的a²/R与两个screen归一化因子真实相消；只有另证Q对称后才简化为2Q。

## 2. 实际共向量函数与正则域

定义真实circleSquare=X0²+X1²和开域W={circleSquare>0}，证明W⊆实际punctured域。真实全函数

**`η_X=a(cosmicTime X)(X0 dX1−X1 dX0)/(sqrt(R) sqrt(circleSquare))`**，

及θ±=(radialUForm±η)/sqrt2。在真实W逐项证明C∞，明确两个sqrt分母非零。radialUForm在punctured域C∞且**实际等于真实fderiv cosmicTime**。全函数总化定义不代表在W补集光滑；尚未证明全域cutoff/gluing。

这正式选择normalized angular coframe，offaxis与旧解析raw a dφ不同；在中心真实同值。Stage15真实productjet只使用coframe点值，故零振幅/零一阶jet的中心二阶metric计算不依赖未证的Dη相等。后续实际时空必须采用此明确新函数，不能混用两种offaxis定义。

`RadialWarpNullCoframeValues` 真实计算circleSquare(P)=exp(t)²及P∈W、η(P)P=0、η(P)F=a、η(P)e_i=0。对于已经冻结的实际canonical k/l，证明

**θ+(k)=1/a，θ−(k)=0，θ+(l)=0，θ−(l)=a**，以及两个θ均消去实际screen。

沿已经构造的实际完整nullCircleCoords/actualVelocity直接消费，实际仿射尺度没有改成dt/ds=1；原dt/ds=1/(sqrt2 a)与θ+(k)=1/a明确不同。一般point纯代数不需a光滑；k归一化需a(t)≠0；沿线消费者实际a:C∞及∀t,1≤a(t)，这些对既有collarWarp已证。

## 3. 实际张量场与条件接收度规

`quadraticMetricField` 是真实函数 **g0−Aθ+²−Bθ−²**，A=quadraticAmplitude a Q、B=quadraticAmplitude a L。实际a、Q/L各标量分量C∞，则此真实field在W C∞；中心actualg=g0。它在本阶段**没有**被包装成已证明全域Lorentz的时空。

公开 `quadraticMetric_firstJet` 输入一个**实际 `N : LorentzMetric E4`** 和真实定义germ `N.g =ᶠ[𝓝P] quadraticMetricField a Q L`，从已证振幅和coframe正则性推出N/g0的实际零、一阶jet相等。此纯全函数jet等式不要求P∈N.U，不额外声称接收域成员或最大性。

公开 `quadraticMetric_Rm_screen` 另要求**真实P∈N.U**，并用实际Stage15 metricjet消费链得到

**`Rm_N(e_j,k,k,e_i)−Rm_g0(e_j,k,k,e_i)=(Qij+Qji)/(2a²)`**。

这里actuala:C∞、∀t a(t)>0、actualQ/L分量C∞均为明确数学假设。所有先前外供的coframe regularity/Hessians/scale已由具体函数证明；**actualN的Lorentz构造、定义germ及域成员仍是待后续构造消去的显式输入**，不把它们当nonempty或same-spacetime witness。

`quadraticPointTidal` 定义为实际N.g(e_i,N.Riem(e_j,k)k)，公开证明

**`quadraticPointTidal = C(t) Id + (2a²)⁻¹ (Q+Qᵀ)`**，C=(1+a′²−aa″)/(2a⁴)。

真实background曲率来自Stage14已证actualRiem；用N.symm(hN)处理lowerRm槽位，未预置tidal矩阵字段。新增 `quadraticPointTidal_eq_of_symm` **另输入实际Q(t)ᵀ=Q(t)**，才给 `C Id+(a²)⁻¹Q`。这些是点态实际曲率结论，尚未证明新的N完整线/parallelframe/spacetimeC²桥或全局H/N。

## 4. 假设状态与根消费者

| 内容 | 本阶段真实状态 |
|---|---|
| punctured域、P/F、既有screen和canonical k/l | 复用已验实际构造 |
| actual amplitudes C∞/D0=0/D1=0/实际D2屏幕公式 | 已证明，无Hessian provider |
| actualη/θ±在W的C∞、实际dt与point/actualVelocity尺度 | 已证明，无未定义regularity |
| actualquadraticMetricField在W的C∞及中心接触 | 已证明 |
| 接收actualLorentzMetric N及定义germ、P∈N.U | 显式输入，最终构造OPEN |
| N上的整条实际最大曲线、sameCarrier、全域smooth/Lorentz/时间定向 | OPEN，未从点态jet自动转移 |
| compact全S³、Good/component、gates、allmaxgeneric、allcomplete族N/非空、负L1 null、¬NewFixed | OPEN |

root-only audit保留22个已验frame/jet/actualconj消费，新增13个：实际amplitude正则/DA/HessScreen、actualdt/coframe正则/actualVelocity、screen消去、actual张量场C∞、接触/完整矩阵/对称矩阵消费。第13个以真实接收度规N=实际bare radial metric、Q=L=0证明定义germ并调用新矩阵定理，得到实际C Id；**此零扰动仅为接口控制，不是G2实例**。Stage15另有实际非零H=x² Lorentz消费者，亦不替G2。

## 5. 命令、真实退出码与失败保留

全部由root经 `scripts/sg_scoped_verify.sh <唯一tag> ...` 串行执行。最终三run FINISHED、真实八字段manifest的rc0、外部integrity PASS已读回。900项source pre/post相同且当前实际字节零差异，统一manifest SHA `f3dbb7674643de3f8e8d9fd94e5f80be60ce8a00394403fc5fe8edd3e80115af`。

| 最终run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage16_root_r2 | `lake build SingularityLab` | rc0，9355jobs，integrity PASS |
| tidal_stage16_consumer_r2 | `lake env lean -DautoImplicit=false audit/RadialWarpQuadraticCheck.lean` | rc0，745实际类型/公理列表、35 examples，integrity PASS |
| tidal_stage16_scan_r1 | `python3 -I scripts/sg_abv_source_scan.py audit/RadialWarpQuadraticCheck.lean` | rc0，650 files、0 findings，integrity PASS |

公理并集恰为 `{propext,Classical.choice,Quot.sound}`。root import包含全部四新模块。scope-only回执不称为fresh/最终V。

增量最终PASS：tidal_radial_quadratic_amplitude_r4(8869jobs)、null_coframes_r2(8844)、null_coframe_values_r2(8845)、quadratic_metric_r4(8872)，后三tag也有tidal_radial_前缀。历史失败全部保留：amplitude_r2/r3的CLM0类型、sum函数wrapper/Fin索引改写；coframes_r1的inv/常scalar函数wrapper；values_r1的trig factorization、分配及NoGoals；metric_r1的implicit M/N推断whnf超时，**显式指定实际M/N后修复，未提高heartbeats**；stage16_consumer_r1零扰动Matrix推断与transpose/simp包装，显式typed Q/L和逐分量核查后consumer_r2通过。root_r1已通过但audit实际字节改变，统一最终采用root_r2。所有NOT COMPILED历史txt保持原状态，不追认草稿为验收源码。

## 6. 精确下一步

需从明确的actualS/T/η双null扰动代数证明Lorentz与future iff actualdt>0，并实现真实global tube cutoff及W补集邻域零拼接、构造实际最终度规。解析路线 `notes/SG_TIDAL_DOUBLE_NULL_LORENTZ_ROUTE_20261125.md` 尚未Lean化。再从同一实际度规得到中心同Γ、实际complete line/fullparallel和实际Ricci/新K，证明真实目标Q/L曲率及负L1/有限负矩阵；不能以这里给定N替代这一步。

G1的quotient/任意fullparallel常O2+gauge/真实域affine±一致性，G3的N冻结/NewFixed⇒N及TL/focal/全cone生成线/三支对偶端点，最终G2全H/N和无外供实例、Borde原文全文与新最终isolated clean/full-fresh V均保持OPEN。Stage13指定bare(S,G)的L1失败不被扩大为另一线或最终Q/L的排除。只有G1∧G2∧G3∧V全部闭合，才可完成总goal。
