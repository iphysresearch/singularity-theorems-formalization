# Stage19 scalar tube cutoff 草稿交付

2026-11-25 +08。**两份txt均NOT COMPILED / NOT IMPORTED**；只写新notes/logs，未运行Lean/lake/validator、未开子代理、未改production/root/audit/scripts/HEAD/旧回执。root是唯一validator。

- `SG_TIDAL_RADIAL_TUBE_SCALAR_20261125.lean.txt`：150行，SHA `832c7b0e940408b3d33f623e28fb5925d404b24c291051d7c6061c720099b6a8`。
- `SG_TIDAL_RADIAL_TUBE_BOUND_20261125.lean.txt`：135行，SHA `6e4c96a8164c24cf49e699e5da150ae3c507445032f7195bcd0bf0e98f1f052b`。其import预期root将前段转生产为RadialWarpTubeScalar；若命名不同仅调整生产import，历史txt不改。

第一段在RadialWarp.Tube命名空间给实际q²=(z2²+z3²)/R、Σ=sum8(Qij²+Lij²)、ρ²=1/[100(1+a(t)²)(1+Σ(t))]与χ=tidalBoundedStep(2−2q²/ρ²)。定义全为实际总函数。逐项证明Σ≥0、ρ²>0和ρ²≤1/100；0≤χ≤1；χ非零⇒q²<ρ²；在真实punctured domain内进一步⇒circleSquare>0。正则性只在domain，输入a和Q/L逐分量全线C∞；不需要额外a>0。使用的实际F API均在TidalBoundedCutoff：tidalBoundedStep_contDiff、_bounds、_zero_of_nonpos、_one_of_one_le。

轴附近plateau是实际germ，而不只是χ(P)=1：真实q²(P)=0，q²/ρ²在实际P邻域连续，拉回开区间(−∞,1/2)，得邻域χ恒1。此germ未来可保留tensor的真实中心jet，但本稿不自动声称metric gluing。

支撑命题**必须保留z∈domain**。总函数在原点R=0时q²=0、χ=F2=1，因此不能声称全E4 support⊆angularDomain。域外值与实际punctured时空无关，却必须在Lean命题量词中准确区分。

第二段优先给可逐项检查的宽界，不追求最优常数。对每个真实系数c，由平方非负得|c|≤1+c²；8项绝对值和≤8+Σ。finite2四种i/j逐项证明|z(i+2)z(j+2)|≤z2²+z3²，消费实际quadraticAmplitude四项表示和真实spatialCoefficient=a²/R，得

`|A+B|≤a² q²·absSum8`。

χ=0时直接零界；否则q²<ρ²，于是

`|χ(A+B)| ≤ a² ρ²(8+Σ) ≤ 2/25 < 1/10 < 2`。

最后数值界只需x=a²≥0、s=Σ≥0，因为x(8+s)≤8(1+x)(1+s)，多余差为8+8s+7xs≥0。故无Q/Lsym、无系数外供小振幅界、无需a/Q/L光滑性来证明点态绝对值界。输出公开候选含≤2/25、≤1/10与<2。

所有proof仍需真实elaboration/内核检查；可能要修正常数函数wrapper、finite calc metavariables或zero-branch的simp/norm_num。没有把未定义正则性、曲率、Lorentz或全局结论放入字段。未做coframe tensor跨W补集的光滑拼接，未构造global metric/Spacetime，未证明全S³/Good/gates/H/N/G2/finalV。现保存后返回Stage18最终独立复核，避免将新草稿借入旧912项回执。
