-- Promoted D2 production candidate; actual validation is recorded in scoped receipts.
import SingularityLab.MatrixODE.ScalarPicone
import SingularityLab.MatrixODE.RotatingFinitePulse
import Mathlib.Topology.Order.IntermediateValue

/-! Production finite-segment comparison, 2026-11-26.
Module: SingularityLab.Analysis.KRHatFTC.
No index-sign provider is assumed.
A zero-length middle cell is legal: A+delta <= D-delta, including equality.
The actual field is continuous piecewise linear; only its three smooth extensions
are differentiated. Kinks are not asserted differentiable.
-/
set_option autoImplicit false
noncomputable section
namespace SingularityLab.Analysis.KRHat
open Set MeasureTheory intervalIntegral
open SingularityLab.MatrixODE

noncomputable def scalarIndex (k f v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (v t)^2-k t*(f t)^2

noncomputable def index3 (k : ℝ → ℝ) (f v : Fin 3 → ℝ → ℝ)
    (A B C D : ℝ) : ℝ :=
  scalarIndex k (f 0) (v 0) A B + scalarIndex k (f 1) (v 1) B C +
    scalarIndex k (f 2) (v 2) C D

noncomputable def weighted3 (r : ℝ → ℝ) (f : Fin 3 → ℝ → ℝ)
    (A B C D : ℝ) : ℝ :=
  (∫ t in A..B,r t*(f 0 t)^2)+(∫ t in B..C,r t*(f 1 t)^2)+
    ∫ t in C..D,r t*(f 2 t)^2

/-- Picone on one cell WITH its boundary flux. The cell test need not vanish. -/
theorem scalar_flux_le {u p q k f v : ℝ → ℝ}
    (hu : ∀ t,HasDerivAt u (p t) t) (hp : ∀ t,HasDerivAt p (q t) t)
    (hf : ∀ t,HasDerivAt f (v t) t) (hupos : ∀ t,0<u t)
    (hq : Continuous q) (hk : Continuous k) (hv : Continuous v)
    (hres : ∀ t,0 ≤ (-q t-k t*u t)/u t) {a b : ℝ} (hab : a ≤ b) :
    scalarPiconeFlux u p f b-scalarPiconeFlux u p f a  ≤  scalarIndex k f v a b := by
  have huc : Continuous u := continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)
  have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hp t).continuousAt)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hn : ∀t,u t≠0 := fun t => (hupos t).ne'
  have hfluxc : Continuous (scalarPiconeFluxPrime u p q f v) := by
    unfold scalarPiconeFluxPrime
    fun_prop (disch := aesop)
  have hIc : Continuous (fun t => (v t)^2-k t*(f t)^2) := by fun_prop
  have hFTC : (∫t in a..b,scalarPiconeFluxPrime u p q f v t)=
      scalarPiconeFlux u p f b-scalarPiconeFlux u p f a :=
    integral_eq_sub_of_hasDerivAt
      (fun t _ => scalarPiconeFlux_hasDerivAt (hu t) (hp t) (hf t) (hn t))
      (hfluxc.intervalIntegrable (μ:=volume) a b)
  have hpoint : ∀t∈Icc a b,scalarPiconeFluxPrime u p q f v t ≤ (v t)^2-k t*(f t)^2 := by
    intro t ht
    unfold scalarPiconeFluxPrime
    rw [scalarPicone_identity (u t) (p t) (q t) (f t) (v t) (k t) (hn t)]
    have hm:=mul_nonneg (hres t) (sq_nonneg (f t))
    nlinarith [sq_nonneg (v t-p t/u t*f t)]
  have hI:=integral_mono_on hab (hfluxc.intervalIntegrable (μ:=volume) a b)
    (hIc.intervalIntegrable (μ:=volume) a b) hpoint
  rw [hFTC] at hI
  simpa only [scalarIndex] using hI

/-- Three FTC bounds. Continuity of VALUES cancels flux at both interfaces.
There is no derivative-matching requirement and B=C is permitted. -/
theorem index3_nonneg_of_supersolution {u p q k : ℝ → ℝ}
    (hu : ∀t,HasDerivAt u (p t) t) (hp : ∀t,HasDerivAt p (q t) t)
    (hupos : ∀t,0<u t) (hq : Continuous q) (hk : Continuous k)
    (hres : ∀t,0 ≤ (-q t-k t*u t)/u t)
    {f v : Fin 3 → ℝ → ℝ} (hf : ∀i t,HasDerivAt (f i) (v i t) t)
    (hv : ∀i,Continuous (v i)) {A B C D : ℝ}
    (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D)
    (h0 : f 0 A=0) (h01 : f 0 B=f 1 B) (h12 : f 1 C=f 2 C) (h3 : f 2 D=0) :
    0 ≤ index3 k f v A B C D := by
  have hL:=scalar_flux_le hu hp (hf 0) hupos hq hk (hv 0) hres hAB
  have hM:=scalar_flux_le hu hp (hf 1) hupos hq hk (hv 1) hres hBC
  have hR:=scalar_flux_le hu hp (hf 2) hupos hq hk (hv 2) hres hCD
  have hc01 : scalarPiconeFlux u p (f 0) B=scalarPiconeFlux u p (f 1) B := by
    simp only [scalarPiconeFlux,h01]
  have hc12 : scalarPiconeFlux u p (f 1) C=scalarPiconeFlux u p (f 2) C := by
    simp only [scalarPiconeFlux,h12]
  have hz0 : scalarPiconeFlux u p (f 0) A=0 := by simp [scalarPiconeFlux,h0]
  have hz3 : scalarPiconeFlux u p (f 2) D=0 := by simp [scalarPiconeFlux,h3]
  dsimp only [index3]
  rw [hz0,hc01] at hL
  rw [hc12] at hM
  rw [hz3] at hR
  linarith

/-- Scalar IMS identity, proved algebraically from a²+b²=1 and aa'+bb'=0. -/
theorem ims_density (a b ap bp k f v : ℝ)
    (h0 : a^2+b^2=1) (h1 : a*ap+b*bp=0) :
    v^2-(a^2*k-(ap^2+bp^2))*f^2=
      ((ap*f+a*v)^2-k*(a*f)^2)+(bp*f+b*v)^2 := by
  have h0':=(congrArg (fun z : ℝ => z*v^2) h0)
  have h1':=(congrArg (fun z : ℝ => 2*f*v*z) h1)
  nlinarith

noncomputable def pulsePotential (a ap bp k : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a t)^2*k t-((ap t)^2+(bp t)^2)

/-- Nonnegativity of the pulse on three C¹ cells, derived from Picone, not assumed. -/
theorem pulse_index3_nonneg {u p q k a b ap bp : ℝ → ℝ}
    (hu : ∀t,HasDerivAt u (p t) t) (hp : ∀t,HasDerivAt p (q t) t)
    (hupos : ∀t,0<u t) (hq : Continuous q) (hk : Continuous k)
    (hres : ∀t,0 ≤ (-q t-k t*u t)/u t)
    (ha : ∀t,HasDerivAt a (ap t) t) (hb : ∀t,HasDerivAt b (bp t) t)
    (hap : Continuous ap) (hbp : Continuous bp)
    (hpart : ∀t,(a t)^2+(b t)^2=1) (hpart' : ∀t,a t*ap t+b t*bp t=0)
    {f v : Fin 3 → ℝ → ℝ} (hf : ∀i t,HasDerivAt (f i) (v i t) t)
    (hv : ∀i,Continuous (v i)) {A B C D : ℝ}
    (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D)
    (h0 : f 0 A=0) (h01 : f 0 B=f 1 B) (h12 : f 1 C=f 2 C) (h3 : f 2 D=0) :
    0 ≤ index3 (pulsePotential a ap bp k) f v A B C D := by
  have hac : Continuous a := continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt)
  have hbc : Continuous b := continuous_iff_continuousAt.mpr (fun t => (hb t).continuousAt)
  have hfc : ∀i,Continuous (f i) := fun i =>
    continuous_iff_continuousAt.mpr (fun t => (hf i t).continuousAt)
  let af : Fin 3 → ℝ → ℝ := fun i t => a t*f i t
  let av : Fin 3 → ℝ → ℝ := fun i t => ap t*f i t+a t*v i t
  let bf : Fin 3 → ℝ → ℝ := fun i t => b t*f i t
  let bv : Fin 3 → ℝ → ℝ := fun i t => bp t*f i t+b t*v i t
  have haf : ∀i t,HasDerivAt (af i) (av i t) t := fun i t => (ha t).mul (hf i t)
  have hav : ∀i,Continuous (av i) := fun i => (hap.mul (hfc i)).add (hac.mul (hv i))
  have hbv : ∀i,Continuous (bv i) := fun i => (hbp.mul (hfc i)).add (hbc.mul (hv i))
  have hAf := index3_nonneg_of_supersolution hu hp hupos hq hk hres haf hav hAB hBC hCD
    (by simp [af,h0]) (by simp only [af,h01]) (by simp only [af,h12]) (by simp [af,h3])
  have hBf : 0 ≤ index3 (fun _=>0) bf bv A B C D := by
    dsimp only [index3,scalarIndex]
    have h1:=integral_nonneg (μ:=volume) hAB (fun t _ => sq_nonneg (bv 0 t))
    have h2:=integral_nonneg (μ:=volume) hBC (fun t _ => sq_nonneg (bv 1 t))
    have h3:=integral_nonneg (μ:=volume) hCD (fun t _ => sq_nonneg (bv 2 t))
    simp only [zero_mul,sub_zero]
    linarith
  have hcell (i : Fin 3) (x y : ℝ) :
      scalarIndex (pulsePotential a ap bp k) (f i) (v i) x y =
        scalarIndex k (af i) (av i) x y+scalarIndex (fun _=>0) (bf i) (bv i) x y := by
    have hIA : IntervalIntegrable (fun t => (av i t)^2-k t*(af i t)^2) volume x y :=
      (((hav i).pow 2).sub (hk.mul ((hac.mul (hfc i)).pow 2))).intervalIntegrable (μ:=volume) x y
    have hIB : IntervalIntegrable (fun t => (bv i t)^2) volume x y :=
      ((hbv i).pow 2).intervalIntegrable (μ:=volume) x y
    unfold scalarIndex
    calc
      _ = ∫t in x..y,((av i t)^2-k t*(af i t)^2)+(bv i t)^2 := by
        apply integral_congr
        intro t ht
        exact ims_density _ _ _ _ _ _ _ (hpart t) (hpart' t)
      _ = _ := by rw [integral_add hIA hIB]; simp
  have heq : index3 (pulsePotential a ap bp k) f v A B C D=
      index3 k af av A B C D+index3 (fun _=>0) bf bv A B C D := by
    unfold index3
    rw [hcell,hcell,hcell]
    ring
  rw [heq]
  exact add_nonneg hAf hBf

/-- Continuous global hat. On the three cells it equals hatBranches below.
Outside [A,D] it is zero. No smoothness is falsely asserted at the four knots. -/
noncomputable def hat (A D δ t : ℝ) : ℝ := max 0 (min 1 (min ((t-A)/δ) ((D-t)/δ)))
noncomputable def hatBranches (A D δ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun t=>(t-A)/δ,fun _=>1,fun t=>(D-t)/δ]
noncomputable def hatJets (δ : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _=>δ⁻¹,fun _=>0,fun _=> -δ⁻¹]
noncomputable def hatIndex (k : ℝ → ℝ) (A D δ : ℝ) : ℝ :=
  index3 k (hatBranches A D δ) (hatJets δ) A (A+δ) (D-δ) D

theorem hat_continuous (A D δ : ℝ) : Continuous (hat A D δ) := by
  unfold hat
  fun_prop

theorem hat_branches_jet (A D δ : ℝ) :
    ∀i t,HasDerivAt (hatBranches A D δ i) (hatJets δ i t) t := by
  intro i t
  fin_cases i
  · simpa [hatBranches,hatJets] using ((hasDerivAt_id t).sub_const A).div_const δ
  · simpa [hatBranches,hatJets] using hasDerivAt_const t (1:ℝ)
  · simpa [hatBranches,hatJets,div_eq_mul_inv] using ((hasDerivAt_const t D).sub (hasDerivAt_id t)).div_const δ

theorem hat_jet_continuous (δ : ℝ) : ∀i,Continuous (hatJets δ i) := by
  intro i
  fin_cases i <;> simp [hatJets] <;> fun_prop

/-- Strict positive actual subtraction, on the genuine three-cell hat. -/
theorem actual_hat_positive_of_supersolution {u p q k a b ap bp r : ℝ → ℝ}
    (hu : ∀t,HasDerivAt u (p t) t) (hp : ∀t,HasDerivAt p (q t) t)
    (hupos : ∀t,0<u t) (hq : Continuous q) (hk : Continuous k)
    (hres : ∀t,0 ≤ (-q t-k t*u t)/u t)
    (ha : ∀t,HasDerivAt a (ap t) t) (hb : ∀t,HasDerivAt b (bp t) t)
    (hap : Continuous ap) (hbp : Continuous bp)
    (hpart : ∀t,(a t)^2+(b t)^2=1) (hpart' : ∀t,a t*ap t+b t*bp t=0)
    (hr : Continuous r) (hrpos : ∀t,0<r t)
    {A D δ : ℝ} (hδ : 0<δ) (hgap : A+δ ≤ D-δ) :
    0<hatIndex (fun t=>pulsePotential a ap bp k t-r t) A D δ := by
  let f:=hatBranches A D δ
  let v:=hatJets δ
  have hAB : A ≤ A+δ := by linarith
  have hCD : D-δ ≤ D := by linarith
  have hn : δ≠0:=hδ.ne'
  have hpulse:=pulse_index3_nonneg hu hp hupos hq hk hres ha hb hap hbp hpart hpart'
    (hat_branches_jet A D δ) (hat_jet_continuous δ) hAB hgap hCD
    (by simp [hatBranches]) (by simp [hatBranches,hn])
    (by simp [hatBranches,hn]) (by simp [hatBranches])
  have hfc : ∀i,Continuous (f i) := by intro i;fin_cases i <;> dsimp [f,hatBranches] <;> fun_prop
  have hrL : 0<∫t in A..A+δ,r t*(f 0 t)^2 := by
    apply intervalIntegral_pos_of_pos_on ((hr.mul ((hfc 0).pow 2)).intervalIntegrable _ _)
    · intro t ht
      have hfpos : 0<f 0 t := by dsimp [f,hatBranches];exact div_pos (sub_pos.mpr ht.1) hδ
      exact mul_pos (hrpos t) (sq_pos_of_pos hfpos)
    · linarith
  have hrM : 0 ≤ ∫t in A+δ..D-δ,r t*(f 1 t)^2 :=
    integral_nonneg (μ:=volume) hgap (fun t _ => mul_nonneg (hrpos t).le (sq_nonneg _))
  have hrR : 0 ≤ ∫t in D-δ..D,r t*(f 2 t)^2 :=
    integral_nonneg (μ:=volume) hCD (fun t _ => mul_nonneg (hrpos t).le (sq_nonneg _))
  have hac : Continuous a:=continuous_iff_continuousAt.mpr (fun t=>(ha t).continuousAt)
  have hkp : Continuous (pulsePotential a ap bp k) := by unfold pulsePotential;fun_prop
  have hvc : ∀i,Continuous (v i):=hat_jet_continuous δ
  have hcell (i : Fin 3) (x y : ℝ) :
      scalarIndex (fun t=>pulsePotential a ap bp k t-r t) (f i) (v i) x y =
        scalarIndex (pulsePotential a ap bp k) (f i) (v i) x y+
          ∫t in x..y,r t*(f i t)^2 := by
    have hI:=(((hvc i).pow 2).sub (hkp.mul ((hfc i).pow 2))).intervalIntegrable (μ:=volume) x y
    have hR:=(hr.mul ((hfc i).pow 2)).intervalIntegrable (μ:=volume) x y
    unfold scalarIndex
    calc
      _ =∫t in x..y,((v i t)^2-pulsePotential a ap bp k t*(f i t)^2)+r t*(f i t)^2 := by
        apply integral_congr;intro t ht;ring
      _ =_:=integral_add hI hR
  unfold hatIndex index3
  change _<scalarIndex _ (f 0) (v 0) A (A+δ)+scalarIndex _ (f 1) (v 1) (A+δ) (D-δ)+scalarIndex _ (f 2) (v 2) (D-δ) D
  rw [hcell,hcell,hcell]
  change 0 ≤ scalarIndex _ (f 0) (v 0) A (A+δ)+scalarIndex _ (f 1) (v 1) (A+δ) (D-δ)+scalarIndex _ (f 2) (v 2) (D-δ) D at hpulse
  linarith

/-- Canonical shifted pulse, before the actual-curvature dictionary. -/
noncomputable def pulseScalar (L φ : ℝ) (r : ℝ → ℝ) (s : ℝ) : ℝ :=
  (rotatingPulseA L (s-10))^2*rotatingFixedPotential φ (s-10)-
    ((deriv (rotatingPulseA L) (s-10))^2+(deriv (rotatingPulseB L) (s-10))^2)-r s

theorem pulseScalar_hat_positive (L φ : ℝ) {r : ℝ → ℝ}
    (hr : Continuous r) (hrpos : ∀s,0<r s) {A D δ : ℝ}
    (hδ : 0<δ) (hgap : A+δ ≤ D-δ) : 0<hatIndex (pulseScalar L φ r) A D δ := by
  let u : ℝ→ℝ:=fun t=>rotatingSupersolution (t-10-φ)
  let p : ℝ→ℝ:=fun t=>rotatingSupersolutionPrime (t-10-φ)
  let q : ℝ→ℝ:=fun t=>rotatingSupersolutionSecond (t-10-φ)
  let k : ℝ→ℝ:=fun t=>rotatingFixedPotential φ (t-10)
  have hu : ∀t,HasDerivAt u (p t) t:=fun t=>by
    simpa [u,p,Function.comp_def] using (rotatingSupersolution_hasDerivAt (t-10-φ)).comp t
      (((hasDerivAt_id t).sub_const 10).sub_const φ)
  have hp : ∀t,HasDerivAt p (q t) t:=fun t=>by
    simpa [p,q,Function.comp_def] using (rotatingSupersolutionPrime_hasDerivAt (t-10-φ)).comp t
      (((hasDerivAt_id t).sub_const 10).sub_const φ)
  have hupos : ∀t,0<u t:=fun t=>rotatingSupersolution_pos _
  have hq : Continuous q:=by unfold q rotatingSupersolutionSecond;fun_prop
  have hk : Continuous k:=by unfold k rotatingFixedPotential;fun_prop
  have hres : ∀t,0 ≤ (-q t-k t*u t)/u t:=by
    intro t
    have hid : -q t-k t*u t=rotatingResidual (t-10-φ) := by
      unfold q k u rotatingFixedPotential rotatingResidual;ring
    rw [hid]
    exact (by norm_num : (0:ℝ) ≤ 2/161).trans (rotatingResidual_ratio_lower _)
  let a : ℝ→ℝ:=fun t=>rotatingPulseA L (t-10)
  let b : ℝ→ℝ:=fun t=>rotatingPulseB L (t-10)
  let ap : ℝ→ℝ:=fun t=>deriv (rotatingPulseA L) (t-10)
  let bp : ℝ→ℝ:=fun t=>deriv (rotatingPulseB L) (t-10)
  have hA1 : ContDiff ℝ 1 (rotatingPulseA L):=(rotatingPulseA_contDiff L).of_le (by simp)
  have hB1 : ContDiff ℝ 1 (rotatingPulseB L):=(rotatingPulseB_contDiff L).of_le (by simp)
  have ha : ∀t,HasDerivAt a (ap t) t:=fun t=>by
    simpa [a,ap,Function.comp_def] using ((hA1.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
      ((hasDerivAt_id t).sub_const 10)
  have hb : ∀t,HasDerivAt b (bp t) t:=fun t=>by
    simpa [b,bp,Function.comp_def] using ((hB1.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
      ((hasDerivAt_id t).sub_const 10)
  have hap : Continuous ap:=hA1.continuous_deriv_one.comp (continuous_id.sub continuous_const)
  have hbp : Continuous bp:=hB1.continuous_deriv_one.comp (continuous_id.sub continuous_const)
  exact actual_hat_positive_of_supersolution hu hp hupos hq hk hres ha hb hap hbp
    (fun t=>rotatingPulse_partition L (t-10))
    (fun t=>rotatingPulse_partition_deriv L (t-10)) hr hrpos hδ hgap

end SingularityLab.Analysis.KRHat
