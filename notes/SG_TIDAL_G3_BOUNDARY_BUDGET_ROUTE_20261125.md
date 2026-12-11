# G3 分支曲率预算路线（NOT PROVED / N 仍 UNFROZEN）

2026-11-25 +08；root在Stage36首轮C²scalar/TL6embedding编译时记录。不是生产定理/验收回执。旧ABV COMPLETE，G1 mathcovered待combined finalV，G2/G3/finalV OPEN。

建议将WholeLineMix和几何入口预算分层。WholeLineMix只保证每条规定的完整线某处有共轭点，不能替代曲面/光锥的后发射焦点条件。

1. 可明确写一个纯实际曲率的scalar Robin trace预算：对每条实际完整未来null geodesic γ、每个a∈R、每个real θ0<0，存在b>a及事先给定smooth cutoff族中的f（f(a)=1,f(b)=0，actual f′），满足 ∫_a^b [2 f′²−S.ricA γ·f²]+θ0<0。f及有限积分可积性必须证明；不假设所有ρ L1。该输入不含Jacobi/focal/exit/core/incomplete/endpoint结论。
2. 原NewFixed的null两半平均覆盖每个起点和两个方向；实际C²桥之后，结合现HalfLineAverage/PlateauBudget的真实cutoff定理，拟推出上式，过去方向通过同metric的revC2及实际参数反射处理。当前只是待核数学任务，不能从负总Ric或某处六矩阵负性推出此预算。
3. 最小分支版本可令compact embedded spacelike hypersurface的boundary预算为True；未来closed trapped surface使用S的此预算，past trapped surface用revC2 S；past reconverging cone用revC2 S，future cone用S。完整N最终应显式依赖同一actual初始数据的分支，并保留共同H；定义/量词要待Lean消费者闭合后再冻结。
4. 曲面消费者必须从同actualC²嵌入/法向变分构造Jacobi矩阵A(a)=Id、P(a)=actual shapeχ；真实第二基本形式给χ对称/traceχ=θ0。Robin index为实际indexForm+〈χV(a),V(a)〉。若无detzero，actual Picone给它非负；对两条f e_i求和为上式，负性迫actual焦点。不可输入A/J/focal/provider替代曲面构造，不假定2维Riemann不变。
5. 得焦点后复用旧A的实际timelike connector和I+(Z)退出。每个normal方向有某个有限b；要统一compact传递，需使用真实I+(Z) openness、实际finite-time geodesic flow连续性与旧已证compact normalized normal totalspace做有限cover，不能把pointwise existence直接称uniform bound。旧A为了compact exponential image可能已有所需actual flow API，优先精确查而非重做/外供regularity。
6. 原cone入口先从原文所有相关生成线/顶点条件推已形式化actual area/Jacobi-expansion trigger；若先有focal可直接处理，否则找到θ<0后用同线post-emission预算。past用真实revC2方向，保留全部生成线量词。焦后I−(p) openness+unit null direction sphere compact+真实geodesic flow连续性给cone compact/覆盖。两个时间对偶分别给public theorem。
7. 所有D保持actual maximal domain。只有反设actual causal completeness内才把相关maxD证明成R并应用完整线预算；预算量词可测试完整γ的类型，不能在最终hyp为任意G/D预置D=R或结论。原p538因果核心/无紧因果隔断均已有真实定理可复用，禁止加外供global-core/GH/noncompactCauchy。

G2若选compact hypersurface入口，则实际connected final gated S只须证明WholeLineMix和H（含同S两完整族、actual负L1Ric/负M等额外实例数据）；boundary预算True是该几何分支的合法层分解，不是把旧scalar曲面条件偷偷删掉。其ALL complete线矩阵证书、gates/component连通仍OPEN。此页不宣布新N冻结或任一尚未Lean验证的几何结论。
