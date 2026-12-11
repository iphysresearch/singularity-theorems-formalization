# G2下一条实际证明链（Stage16后，解析备忘）

2026-11-25 +08。**NOT LEAN PROVED / 全部下列新步骤OPEN**，只记录后续可核对构造，不作为H/N/全局时空或回执。基线a109c825，Stage16实际振幅/coframe/conditional pointtidal已另验；不重新做旧ABV。

1. 先实现 `SG_TIDAL_DOUBLE_NULL_LORENTZ_ROUTE_20261125.md` 的真实双null形式引理：b=b0−Aθ+²−Bθ−²，T/S实际unit timelike/spacelike正交，u=−b0(T,·)、η=b0(S,·)，−2<A+B<2。W=V−u(V)T−η(V)S，P=b0(W,W)+[1+(A+B)/2]u²+[1−(A+B)/2]η²。实际恒等b(V,V)=P+2u(V)b(T,V)，V≠0给P>0；证明IsLorentzian b和causal非零时future(T) iff u(V)>0。不用Γ/curvature字段。实际径向S=sqrtR/(a sqrtcircle)(−X1,X0,0,0)，需逐项证明g0(S,S)=1、g0(T,S)=0、η=g0(S,·)，不能只由point值推广。

2. 实现明确ρ²和tubeχ及全punctured光滑拼接，再构造实际LorentzMetric。可先构造包含整条中心线的局部N来消费Stage16，仍不能把局部W载体当最终G2，因W排除全S³的两极。最终χ在W补集邻域恒零才保留整个初始S³。需要可复用的任意openU→实际Subtype Carrier/单包含图LorentzSpacetime工厂；旧RadialWarp实例是固定domain，不能把N.U变化自动等同sameCarrier。

3. 实际Q/L采用原解析模型（含ζ零collar、目标Ktarget、D0与P>0的L控制）。Stage16已给中心K=(1−ζ)C Id+ζKtarget的代数接口；仍需实际Q/L C∞、完整Riem/Ric全因果负估计、全axis真实成员、同一实际curve/fullparallel/trace和负L1/负6矩阵。中心之外最终取实际Good曲率不等式的开连通分支；须先证明Good真开、全中心与整个Σ0实际落入同分支。不能把generic/globalcore字段藏入域定义。

4. 内collar的原背景全因果负Ric可显式估计：a²=1+4t²时Acc=4/a⁴、B=(1+20t²)/a⁴，causal给Ric≤(−6+40t²)u²/a⁴<0于|t|≤3/16；ζ过渡支撑在该范围。Stage11只证明Σ0，不已证明这条collar界；须从实际函数germ和真实导数补出。ζ=1处由完整actualQ/L轴Ric公式严格负；这不是只看一条null的trace。

5. Gate取t=±h(h=1/32)层上参考null两端点的开小cap，写成 `{t≠h ∨ cap+}∩{t≠−h ∨ cap−}`，实际是开集。Σ0保留。全双完备causal须cosmicTime向两端覆盖R：在每个有限cosmic annulus利用全域实际Lorentz/temporal与光滑Γ的紧致界，证明∥X′∥≤C t′、|t″|≤C(t′)²。沿cosmic参数积分log t′界，若t有有限端点则t′在无限affine端不趋0，矛盾。**保留实际最大域D，只在明确doublecomplete反设下用D=R**。此全称估计尚未Lean化，不拿几条控制curve替代。

6. Gate唯一初始状态纤维可在真实ζ=0 collar直接算，不必引用未形式化round-distance等号定理。在Σ0，以实际edot数据y·y=1、y·w=0、w·w=v²≤1描述normalized初始causal状态；可固定dt/ds=1/sqrt2使v=1参考null恰为现canonical尺度。原实际Γ各向同性，证明所有collar geodesic空间轨道是同一真实greatcircle并由ODE唯一性识别；cosmic角速度

`v/[a(t) sqrt(v²+(1−v²)a(t)²)]`。

a为偶函数，端点 `y±=cos D(v)y ± sin D(v) w/v`，D(v)=∫0^h此角速度，0≤D(v)≤D(1)<π/2，v<1严格小。v=0是radial支，端点相同；连续性可用实际有限flow，不能随便除v。

若实际两端恰等参考 `cos D(1)e0 ± sin D(1)e1`，相加得cos D(v)y=cos D(1)e0，实际edot范数给cos D(v)=cos D(1)，故D(v)=D(1)、v=1、y=e0；相减给w=e1。这是可证的精确singleton endpoint fiber。再用真实normalized初始状态紧性+实际finiteflow连续性，将足够小caps的逆像压入参考null的负矩阵邻域；不能先把whole-complete族已靠近null作为字段。

7. 同axis上的实际near-null timelike greatcircles给非空族：用E=(1−v²)/2、J=v/sqrt2的真实clock α(t)=sqrt(E+J²/a²)（0<v<1）。a在[1,sqrt2]给clock全线homeomorphism，actualΓ验证，且全部q=0轴方向的严格负Ric给Good成员。v→1时有限collar端点趋参考，故足够接近1通过双cap。这里是dt初始固定尺度；到P07Plus unit timelike族仍需真实positive-affine重参数、finite matrix/index符号相容，**不能把unit timelike曲线直接声称连续趋null**。G1 affine与TL三normal criterion仍OPEN。

8. 以上只准备全H、全N与nonempty。还需整个Σ0同最终Carrier实际嵌入图/切空间、全部maxcausal generic（由真实Good Ric≠0给原antisym定义的字典）、所有完整曲线触发N以及旧NewFixed⇒N/各几何入口预算。最后复用primary causalCore输出真实max G/D有限未取到端点；不用GH/非紧Cauchy，不把这些解析步骤标成Lean回执。

## G3可先采用的最小保守预算（仍需实际读类型/实现）

可以先只弱化WholeLineMix，surface/cone的BranchBudget原样保留旧NewFixed可推出的实际法向half-average条件，compactHyper预算为True。这样不必先创造全新的Robin-matrix预算才能输出三支：必须真实消费旧已验actualII/focal、原allcone/锥顶及primaryCore链，不能把焦点/退出/因果核心存进字段。若旧公开类型确需更强正常条件，就精确保留它而非口头视为由平均自动成立。此选择仍可被compactHyper分支的G2负null整线实例严格分离；是否成立以将来实际N定义/NewFixed蕴含/消费者类型为准。不得为了省工删掉WholeLineMix对所有complete TL/null的量词或原H。
