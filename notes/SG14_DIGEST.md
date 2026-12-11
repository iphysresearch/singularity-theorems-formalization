# SG14 digest（任务目录六文件、CLAUDE、最新 HANDOFF 各全文读一次后的复用摘要；此后只按行取片段）

时间口径 2026-11-02 Asia/Shanghai。任务目录 `/home/disk/lean-work/SingularityLab-SG13-Review-and-SG14-20261101/`。

## 一次性核对（不再重复）
- 分支 `singularity-lab`；HEAD `928ac4f93f227c8efebc244d5c650853b736190d`（SG-13 post-seal record，有效后继，保留不 reset），status clean。
- 已验收 D=`f1b91ecb2ecdf920cfddfe7e44f0f8f46a02274b`；SG13 V=`45489af`、N=`72981db`、run `sg13_run1`。
- 后继 928ac4f 内容：`history/autosave/20261101_234039/`（4 文件快照 + receipt.json，23:40:39 +08:00）、`logs/sg13_dev/autosave_sealed.json`、
  `notes/SG_HANDOFF.md` +9 行封存记录。该时刻 SG_HANDOFF=103627 bytes / `406040bd…2abd`（后继字节），**不同于** N 核心快照 101992 bytes / `f480cbdd…252a`；两者分列，不回填 D。
- Lean v4.33.1；Mathlib `0df444a…`（不改）。

## 合同要点（SG14_CONTRACT §0–§8）
- 唯一目标：任意 `a : ℝ → ℝ`，`ContDiff ℝ (⊤ : ℕ∞) a`（C∞；本库 `(⊤ : ℕ∞)` 记法，非 ω），`∀ t, 0 < a t`；
  E4 上 `g = −dt² + a(t)² d𝐱²`、timeField `e₀`；`S_a.TimelikePlateauAverage ↔ ∃ c, 0 < c ∧ ∀ t, a t = c`；推论 `¬(TPA ∧ CausalGeneric)`。
- 输入只许光滑+全 ℝ 正性。G_y(s)=(s,y)：全 ℝ 测地、TCone、gA=−1、univ 最大。实际 Γ 分量与 `ricA G_y = −3a″/a`。
- 路线 A：A=aI₃、P=a′I₃、K=−(a″/a)I₃ → `index_nonneg_regular` → `tidal_eq_zero_of_index_avg` → a″≡0 → 仿射+全 ℝ 正 ⇒ 常数。
  正则同质束数据，非点源 Jacobi tensor；不套 SG12。逆向：常 a ⇒ 实际 Ric=0 ⇒ 全部 timelike 测地平均（`plateauAverageNonneg_of_nonneg`）。
- 控制：a=1（与 Minkowski `eta` 逐项读数一致，非 rfl 冒认；G₀ 完整；New 真；¬CausalGeneric）；a=exp（ricA G₀=−3；Q_{−3}≤−6R 直接积分；¬PAN；¬TPA；另经主 iff）。
  范围：SG13 `Flrw.clock_neg`（库中**无** `clock_range`，本轮新文件证 range=Iio 0）、`no_complete_future_timelike_geodesic`；τ 非本轮 t。
- 禁：改 H/Old/New；NV 入 New；称 P-07+ 闭、所有 FLRW、新奇异性预测、C² 完成；子 agent。

## 源码锚点（已核，勿重查）
- `MatrixODE/IndexForm.lean:154 index_nonneg_regular`（变量 `{S} {A P K} {V V'} {a b}`；hA/hP 于 S，hKc/hB/hdet/hV/hV'c 于 Icc）。
- `MatrixODE/PlateauAverage.lean:56 PlateauAverageNonneg`、`:61 plateauAverageNonneg_of_nonneg`、`:190 tidal_eq_zero_of_index_avg`；`plateauQ` 定义 :51。
- `MatrixODE/Calculus.lean:22 HasMDerivAt`（逐项 HasDerivAt）；`Riccati.lean:30 expTensor = P * A⁻¹`；`IndexForm.lean:32 HasVDerivAt`。
- `MatrixODE/TidalVanish.lean:92 bumpAt`、`:112 bumpAt_eq_zero`、`:120 bumpAt_eq_one`、`:105 continuous_bumpAt`。
- `Geometry/AverageConvergence.lean:74 TimelikePlateauAverage`；`NullHalfAverage.lean:57 NullHalfLinePlateauAverage`、`NullRicciConvergence.nullHalfLinePlateauAverage`。
- `Geometry/ClassicalFocusing.lean:64 tidalForm`(=Rm x a T T b)、`genTensor`、`:73 IsGenericVec`、`:162 isGenericVec_iff`、`:286 IsGenericAt`、`:294 CausalGeneric`。
- `Curvature.lean:52 riem`（DΓ(u)(v,w) − DΓ(v)(u,w) + Γ(u,Γ(v,w)) − Γ(v,Γ(u,w))）、`:125 ricci`(trace u↦R(u,v)w)、`:128 Rm`。
- `Spacetime.lean:224 IsSpacetimeGeodesic`；`AlongODE.lean:387 IsMaximalSpacetimeGeodesic`（univ 时 `fun _ _ _ _ _ => subset_univ _`）；`Curve.lean:66 IsGeodesic`。
- `Along.lean:136 vel`、`:241 gA`、`:253 ricA`；`PlaneWaveGeodesic.lean:40 refl_mem_atlas`、`:49 chartAt_apply`、`:55 vel_eq`（PlaneWave ns）。
- `PlaneWaveMetric.lean:46 globalSpacetime`、`:71 cf`；`PlaneWaveCurvature.lean:66 hasDerivAt_affine`、`hasDerivAt_comp_affine`、`:76 fderiv_eq_of_line`。
- `PlaneWaveControls.lean:83` univ 最大模式、`:206–214` 无 generic 点 ⇒ ¬CausalGeneric 模式、`:277 not_plateauAverage_negOne`。
- `FlrwMetric/FlrwCurvature`（SG13，冻结）：`Flrw.sdot`、`sdot_self_nonneg`、`Flrw.sp`/`sp_apply`、`isSpacetimeGeodesic_iff` 模式（FlrwCausal:172）。
- `Minkowski.lean:36 eta`、`:40 eta_apply`、`:64 minkowski`、`:91 ev`。
- Mathlib：`ContDiff.iterate_deriv`、`contDiff_infty_iff_deriv`（Analysis/Calculus/ContDiff/Deriv.lean:130）。

## 已查 Mathlib/库名（勿重复查）
见上；新增查询追加于此。
