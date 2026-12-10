# G1 第六阶段：实际各向异性 Brinkmann 度规、连接和曲率

2026-11-24。**新 goal ACTIVE；G1 PARTIAL_PROVED，G2/G3/最终V OPEN。** 验证基线 `singularity-lab@e0070e01d7c04b8164604f9188763f2fb30390cc`。三个新增生产模块393行/51公共声明；累计十九模块2368行/237声明全部进入 `SingularityLab` 根。全部实际类型、完整假设和每条公理为 `logs/tidal_stage6_public_declarations_20261124.json`。本阶段已构造真实时空并计算所需曲率，尚未把完整轴线、实际parallel null frame和共轭点消费者接完，不将G1标为完成。

## 实际度规及假设

`Geometry/BrinkmannWaveMetric` 在固定实际 `Minkowski.E4=Fin4→ℝ` 全局图、坐标(u,v,x,y)上定义

`g_H=−Hdu²−2du dv+dx²+dy², τ_H=∂u+(1−H)∂v/2`。

`g_apply` 为其实际continuous bilinear form的展开；对**任意实H、任意点**，`isLorentzian_g` 证明Lorentz签名，`g_tau_tau`证明实际时间场长度−1。签名使用 `g_eq_reference` 的逐点纯代数比较：把同一标量H(z)送入旧isotropic公式在固定参考点(0,0,1,0)的值。**该surrogate不是当前度规的函数相等式，不使用其导数、连接或曲率**。实际函数 `g(H)` 的C∞性从真实H的C∞性证明。`metric H hH` 和 `spacetime H hH` 的唯一新实质输入为 `H:E4→ℝ` 及真实 `ContDiff ℝ ∞ H`，使用旧单全局图wrapper构造同一carrier、同一实际metric和实际time orientation；没有Ricci/geodesic/Jacobi/focal/core/endpoint字段。

对任意实2×2 profile K，定义真实quadratic高度

`height K=K00(u)x²+(K01(u)+K10(u))xy+K11(u)y²=xᵀK(u)x`。

`height_contDiff` 的全部输入为∀i,j实际分量 `u↦K(u)ij` 为C∞，不暗选矩阵范数。`anisotropicSpacetime K hK` 使用此真实高度；闭定义 `rotatingPulseSpacetime` 把上阶段已验L=200π的具体finite pulse Ktilde和真实分量C∞证明送入构造器。此时空存在是实际度规构造，不是抽象存在witness或物理解/Einstein方程声明。

## 实际 Levi-Civita 与 Riemann/Ricci

`Geometry/BrinkmannWaveConnection` 仍只假设K的各分量C∞，**不要求对称**。`anisotropicMetric` 是同一真实高度的metric，Hu/Hx/Hy/dH为具体实函数：Hx=2K00 x+(K01+K10)y、Hy=(K01+K10)x+2K11 y，Hu使用真实deriv(Kij)。从实际逐线求导得到 `height_hasDerivAt_line` 和真实 `fderiv_g_apply`；再以实际metric的Koszul定理 `g_Γ` 推出构造所得Γ的全部分量 `Γ_eq`：

`Γᵘ=0, Γᵛ(a,b)=[Hu aᵘbᵘ+Hx(aᵘbˣ+aˣbᵘ)+Hy(aᵘbʸ+aʸbᵘ)]/2`，

`Γˣ(a,b)=Hx aᵘbᵘ/2, Γʸ(a,b)=Hy aᵘbᵘ/2`。

`Γ_ev_one` 证明Γ(a,∂v)=0处处；`Γ_axis` 在真实x=y=0时证明整个Γ=0。它们是从度规计算出的结论，未作为构造参数。

`Geometry/BrinkmannWaveCurvature` 的唯一新输入仍为同一∀i,j分量C∞。真实dHx/dHy由实际Kij导数计算；`fderiv_Γ_coord_of_line` 通过实际Γ的可微性和实际line derivative识别其坐标导数。主定理中所有line derivatives均在内部算出，不外供任何Riemann/provider。其后从冻结的实际 `LorentzMetric.riem` 定义推导：

- `riem_zero_coord`：实际R(a,b)c的u分量0。
- `riem_two_coord`、`riem_three_coord`：实际x/y分量为 `(dHi(a)bᵘcᵘ−dHi(b)aᵘcᵘ)/2`，与既有Jacobi `J″+KJ=0` 的正潮汐符号相同。
- `riem_ev_one_left` 与 `riem_ev_one_right`：实际R(∂v,b)c=0及R(a,b)∂v=0，∀实际点和所有向量。
- **`ricci_eq`**：由实际Riemann operator的真实4维trace，在全域每点每V,W得 `Ric(V,W)=trK(u) VᵘWᵘ`。没有把trace Ric作为额外假设。
- `screenCurvature` 是真实 `g(e_i,R(e_j,∂u)∂u)` 收缩（e₀=∂x,e₁=∂y）；`screenCurvature_eq_symm` 对一般K得到 `(K+Kᵀ)/2`。**不能漏掉非对称K的Sym部分**。
- `screenCurvature_eq_of_symm` 只额外要求∀t K(t)ᵀ=K(t)，得到该实际收缩等于K(u)。对真实finite pulse的对称性已由上阶段定理证明。该收缩恒等式对任意点成立；其作为∂u的物理null screen只在轴上成立，并且实际沿线parallel frame仍待单独证明。

本阶段没有声称一般v分量Riemann的闭式公式，也无需由它代替已直接计算的screen/Ricci；更没有把R∂v=0单独冒作已证明整个时空nongeneric的公共定理。

## 最终运行、生产根和真实消费者

最终r2三个run的pre/post逐字相同、849项统一清单SHA256 `b1fee948851d95e99afcf325290d2ab4e806199d5dbb21a6ff74e832f8c9e43c`：

| run | 实际命令 | 真实结果 |
|---|---|---|
| tidal_stage6_root_r2 | lake build SingularityLab | 9314 jobs、rc0、完整性PASS |
| tidal_stage6_consumer_r2 | lake env lean -DautoImplicit=false audit/C2BrinkmannTidalCheck.lean | 237实际类型/公理和4消费者、rc0、完整性PASS |
| tidal_stage6_scan_r2 | python3 -I scripts/sg_abv_source_scan.py audit/C2BrinkmannTidalCheck.lean | 609文件、0 finding、rc0、完整性PASS |

根消费者只import SingularityLab，在**具体L=200π的同一pulse实际metric**上调用新Ricci、对称screen identification、实际R∂v=0，以及构造出的具体 `rotatingPulseSpacetime` 值。不是仅打印新名称。237条公理并集仍仅 `{propext,Classical.choice,Quot.sound}`。没有新axiom/sorry/admit、环境升级或其它项目写入。

增量成功metric_r3/build_r1、connection_r2/build_r1、curvature_r4均有真实日志。失败也原样保留：初轮dotProduct namespace/局部向量乘符号、Fin投影化简、scalar derivative父实例、trace Fin2展开、无进展dsimp等已用新tag修复；consumer_r1打印237types后在实际Type值example遗漏noncomputable而rc1，已明确noncomputable section后全部r2重验。r1 root/scan虽rc0，不混入r2统一源回执。style warnings如实保留。

阶段汇总及最终独立范围见 `logs/tidal_stage6_checkpoint/receipt.json`；初步 `logs/tidal_brinkmann_semantic_precheck_20261124.md` 当时curvature r1仍失败，保留其真实历史状态，不能代最终内核回执。新的stage5独立 `SUPPORTED_BOUNDED_STAGE5_MATRIX_ONLY` 已另存 `logs/tidal_g1_stage5_independent_review_20261124.md`，SHA e2cb9ca2738a67f85734a4d11839c90b278ba360aea90e4a7a9e808b3eace54c；845项snapshot SHA45decc8f47246e0cae4938a8fc1d55832693c290b3993e09b1828f199001b618。未回写旧stage5 receipt中当时PENDING的事实。

## 下一步精确证明链

1. 创建建议 `Geometry/BrinkmannWaveAxis.lean`（当前尚无该文件）。用Γ_axis给中心 `γ(s)=s∂u`、D=ℝ的实际affine geodesic；常l=∂v、e=∂x/∂y给真实parallel null frame，未来性g(τ,∂u)=−1/2。只为这个已证明完整例使用univ，不能在全局目标最终假设预置D=ℝ。沿γ实际tidal由本阶段screen识别为同一Ktilde，实际Ric由ricci_eq识别trKtilde，送入上阶段L¹/负积分/负六M和一般C²共轭点消费者。用已有 文件C2AlongBridge中的 `LorentzSpacetime.toC2_nullFrame_iff` / `LorentzSpacetime.toC2_ricA` 等保持同一S、同一γ，不新建独立控制carrier。
2. 对v-line `γ_v(s)=p+s∂v`，Γ_ev_one给全线affine，g(τ,∂v)=−1给非零未来null。H沿v不变，常 `l=∂u−H(p)∂v/2` 与e=∂x/∂y给相容frame；actual R∂v=0可经实际genTensor字典证明无generic点/¬CausalGeneric。只需该实际最大线，不必先证明所有plane-wave测地线完整。旧 `PlaneWaveControls` 中tidalForm_vK/genTensor_vK/not_causalGeneric是可复用证明模式，不可直接把旧isotropic时空代新S。
3. 完整quotient connection、任意parallel O(2) frame、仿射平移/缩放及时间反射仍OPEN。正缩放时dimensionless basis固定、index乘正尺度；反射需χ对称和1/cos/sin的固定3×3反射变换。必须证明实际物理对应，不能只凭坐标直觉。
4. G2模型 `notes/SG_TIDAL_G2_MODEL_20261124.md` 保持解析：同一穿孔R⁴/S³紧载体、真实Γ/Ric/affine、Good开域与same component、全部最大causal generic、全部双向complete测试筛选/非空、负L¹-null及负M/¬NewFixed均待Lean。当前plane wave有parallel-v障碍，不能作G2。
5. G3新的书面量词候选 `notes/SG_TIDAL_N_QUANTIFIERS_20261124.md`（SHA3e3b46efdffedca596b32cc6397bc1c4d2535220e965787ba9eeae35c903bce0）建议N(S,d)=WholeLineMix∧同一carrier的BranchBudget，compact支预算True；TL unit/null全线scalar OR actual finite6，surface保留真实II/Robin项，cone保留锥顶和原全部generators，normal budgets保留actual univ antecedent。**N尚未冻结，无新G3 Lean声明**；timelike二维正定子平面到真实三维法标架、旧NewFixed⇒N、三支/对偶及真实最大端点全部义务不删。
6. 新最终V仍OPEN：待全部G1/G2/G3闭合后才同一提交隔离干净build/full fresh/依赖值和公理审计。原ABV完成回执和此前root检查不能替代它。文献比较Borde原文、KR piecewise桥等原OPEN边界保留。

当前无运行Lean或未修编译失败；下一步actual axis/frame/conjugate。自动三份交接、当前HEAD/dirty和各SHA另存。固定Lean4.33.1/Mathlib0df444a360eaa60ab8c11dca51a86af692955474；只本项目，未知未跟踪内容原样保留。
