# 同一背景 null 的 actual Ricci / 非L¹：最小接续路线

2026-11-25 +08。**仅解析与未编译候选；未运行Lean/lake/validator，未改生产/root/audit/scripts/HEAD。** 本判退仅属于bare径向g0及其actual completeNullCircle，不传给最终Q/L扰动、Good或gated模型。G1 PARTIAL；G2/G3/最终V OPEN。Stage12 audit优先，以下不替Stage12回执。

## 最小公式候选

`notes/SG_TIDAL_RADIAL_NULL_RICCI_20261125.lean.txt` 43行，SHA **4c19e3b84027b66d686d826aefac713751230700859b104cbf48498adf4502d1**，NOT COMPILED / NOT IMPORTED。它消费同一actual metric的ricci_eq、同一实际curve的preferred velocity及u/q与cosmicTime字典，返回

`S.ricA (completeNullCircle a ha hlower) s = (A B+2(1+P²))β²−3(B/A)α²`，

其中τ=nullTime(s)、A=a(τ)、P=a′(τ)、B=a″(τ)、α=nullTimeSpeed(s)、β=nullAngleSpeed(s)。S就是spacetime a ha (nullWarpPositive hlower)，不是独立witness。只有真实a:C∞和∀t,a(t)≥1。

用已证α²=A²β²可化为`2(1+P²−AB)β²`；再代真实α=1/(sqrt2*A)、β=α/A，得`(1+P²−AB)/A⁴`。at0是−3，a=1静态尾部是+1，符号与空间S³曲率+1一致。不能把空间紧的静态尾部误当成平直尾部。

## 真tail germ与明确阈值

对每个t>1/2，取邻域{u|u>1/2}。其中u²≥1/4，已证collarWarp_flat给a(u)=1，故有真实germ `h : collarWarp =ᶠ[𝓝t] (fun _=>1)`。

- a(t)=1可由原flat定理；
- `h.deriv_eq`和常函数导数给a′(t)=0；
- `h.deriv.deriv_eq`给a″(t)=0，必须使用整个germ，不能从a(t)=1直接推导。

无需处理边界t=1/2的额外导数论证：取实际阈值 **S=nullAffineClock collarWarp ... 1**。候选已给τ严格递增（实际τ′=α>0），且actual homeomorphism恒等式τ(S)=1。故s≥S⇒τ(s)≥1>1/2，以上真jets全适用。

代入actualRicci公式，a=1、P=B=0、α²=β²=1/2，得到**对每个s≥S，actual S.ricA G s=1**。这是沿实际仿射s的尾部常值，不是仅对cosmicTime的尾部描述。

## ¬Integrable 的最短实际API

Mathlib `MeasureTheory/Integral/IntegrableOn.lean`：

- :164 `Integrable.integrableOn` 把全线L¹限制到Ici S；
- :156 `IntegrableOn.congr_fun h (EqOn f g (Ici S)) measurableSet_Ici` 沿真实逐点tail相等换成常函数1；
- :115 `[simp] integrableOn_const_iff` 精确返回`IntegrableOn (fun _=>C) s μ ↔ ‖C‖ₑ=0 ∨ μ s<∞`。

`MeasureTheory/Measure/Lebesgue/Basic.lean:193` 给 `[simp] Real.volume_Ici : volume(Ici S)=∞`。所以常函数1不可能在Ici S上L¹。

下面是未编译通用收尾候选，不含物理假设：

```lean
open Set MeasureTheory
have notL1 {f : ℝ → ℝ} {S : ℝ} (htail : ∀ s ∈ Ici S, f s = 1) :
    ¬ Integrable f volume := by
  intro hi
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ici S) volume :=
    hi.integrableOn.congr_fun htail measurableSet_Ici
  simpa [MeasureTheory.integrableOn_const_iff] using h1
```

实际失败谓词应写 **¬MeasureTheory.Integrable (collarSpacetime.ricA G) volume**。不要把非可积Bochner实积分直接写成+∞；Lean的实值总化积分在非可积时有默认行为，所需判退正是L¹失败。

## 接受边界

若此路线随后生产验证，只排除bareg0作为“同一完整null具有L¹负总Ricci”的候选。它不判退最终Q/L扰动/gated候选，也不自动推出¬NewFixed、¬H或¬N；这些谓词各自另有全部量词与平均权重。

当前公式/尾部/非L¹路线尚未编译。已有Clocks/Coordinates/Kinematics/Geodesic的增量PASS也不接受本新公式或tail定理。最终Stage12 root/types/scan应先独立有界审查，旧研究*.lean.txt保持真实历史状态。
