# D2 FG51-R：ambient M 与 D(S) 的量词边界补核

2026-11-26。保持23项冻结表FG51-R范围；本件不改原表，不凭更窄曲线类关闭它。只读本地原件 `sources/FewsterGalloway2011_tidal_20261124.pdf`，SHA `4fa86a3b3c22a8298896a547b0834d8cbbbd407ddbe83650ed4e9fe3672e5e01`。重新读 printed/PDF11–13，p13图像已目视：`logs/tidal_borde_d2_primary_pages_20261125/FG_page_13.png`。

1. **原定理5.1 p11**明确写 future-complete unit timelike γ:[0,∞)→M，出自S的正交初值，逐线存在c≥0满足(5.1)；结论是M future timelike incomplete。它的量词不是只检查先前构造的一条线。
2. **证明p12**先取M中future-inextendible normal γ:[0,a)→M，并证其为S-ray；S-ray指从S到每个γ(t)实现Lorentzian distance。若它future complete（a=∞），(5.1)+Raychaudhuri矛盾。因此证明使用的是该实际ray的未来完整性，而非假设所有normal先全部完整。
3. **备注2 p13**只声明可以放宽5.1的global-hyperbolicity假设：M有smooth compact acausal spacelike hypersurface S；可构造包含于D⁺(S)的S-ray，并利用S是D(S)的Cauchy面。原句没有另写一个γ:[0,∞)→D(S)的新(5.1)量词，也没有把最终结论改成“仅D(S)不完备”。
4. **备注3 p13**说从证明可见(5.1)只需在S-rays成立。按备注中延续的ambient-M对象，曲率条件从所有future-complete M-normal缩到future-complete M-S-rays；备注2所用的特定constructed ray又具D⁺(S)内性质。不能把“证明中选出的ray在D⁺”误读成原假设自动只量化一切D(S)-geodesics。

因此有两个必须分别记录的比较，不允许混用：

- **FG51-R 的原ambient-M条件**：若实际径向γ在M中完整、正交且已证是M-S-ray，它是备注3的合法曲率测试线；其标量触发失败足以否定该ambient前提，即使另外尚未证明其全程留D(S)。只证明normal而未证明ray仍然不够。
- **另行考虑的D(S)-restricted条件**：若只要求(5.1)对作为D(S)中曲线完整的normals/rays成立，M中的完整ray若在有限参数离开D(S)，便不是这个测试类的成员。不能用它自动反驳。须证明γ([0,∞))⊆D⁺(S)及适当ray字典；全程留域的M-ray自动是D(S)-ray，因为域内竞争曲线是M竞争曲线子集、而γ自身在域内，两个distance上下界相等。

域内complete geodesic给M中的同参数完整geodesic；反向不成立，M-completeness不能代替其全程留域。只推出D(S)不完备也不能未经延拓/域传递论证便宣称M不完备。

**保留OPEN**：本件未把仅由D(S)-restricted曲率条件推出ambient-M结论的额外正向蕴含当作原文已完整陈述/证明；未证明候选radial ray全程留D(S)、I的global acausality或ray字典。这些若影响拟作的更强比较，仍属FG51-R的未闭部分，不会由ambient-M反例偷偷消除。根程序应在新比较表同时保留上述域差别，而不是事后只验其中较易版本。

本件只核清原句的对象和逻辑界限；不是FG适用FAIL的完成证书，没有Lean/lake/validator或外部检索。
