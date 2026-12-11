# SG-25 待办（未实现命题/路线；不写未定义假名进 Lean）

- [x] §3 aux 共同盒：3D tube（参数 (r,u)∈ℝ×ℝ，`IsCompact.eventually_forall_of_forall_eventually`）→ 每 u 的 `RadialBox`；SG-23 `radialFamilyProps`/`radialJacobiProps`/`energy_hasDerivAt` 逐 u 复用。
- [x] §3 (r,u,t) 联合：`LocRep.read` ∘ (r, radialZeta(u,t))；U/P 读数 = fderiv Θ₃ q (0,0,1)（仿 `radial_readings_continuousAt`）；gA/riem 3D 连续（仿 `continuousAt_gA_box`/`continuousAt_rep_riem`）。
- [x] §3 corrVar：(s,t) ↦ (s,s/2,t) 复合；t 速度读数 = U(s,s/2,t)。
- [x] §3 Peano：紧集一致连续 + MVT 两次（`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`）。
- [x] §4 q 连续（全 I）、h FTC、Z C1Along（局部版 fsmul）、g(D_tZ,γ′)=c−q、望远镜消去、未来 tube（`isFutureVecC2_iff_chart` + 连续 + 紧）。
- [x] §5 screen 正性点态 Lorentz 引理（null K、b(K,w)=0、w∉span K ⇒ b(w,w)>0）；切向 Jacobi (t−t₁)γ′。
- [x] 控制 §6.1/6.2/6.3/7.1/7.2。
- [x] sg25 派生工具 → V `10c9400` → `sg25_run1` PASS → N
- [x] 重放/review-only D `87c96f1` → core `8b525f9c…f211` → outer `b8f2432f…fc03`。
