import OMAStatements.S_mo_490333

/-! A fixed-phase counterexample to MathOverflow 490333. Credit: @pmaster. -/

noncomputable section
open Filter Set
open scoped Topology
namespace SchurBoundary

def coeff : ℝ := -(Real.sqrt 2)/2
def a : ℂ := ↑coeff
def step (z w : ℂ) : ℂ := (a + z*w)/(1+a*(z*w))
def approximant : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n+1, z => step z (approximant n z)

theorem coeff_sq : coeff^2 = 1/2 := by
  unfold coeff
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

theorem norm_a_lt : ‖a‖ < 1 := by
  rw [a, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> nlinarith [coeff_sq]

theorem step_denom {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    1 + a*(z*w) ≠ 0 := by
  have hm : ‖a*(z*w)‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (mul_le_one₀ hz (norm_nonneg _) hw)) norm_a_lt
  intro h
  have he : a*(z*w) = -1 := by linear_combination h
  simp [he] at hm

theorem norm_gap (u : ℂ) :
    ‖1+a*u‖^2-‖a+u‖^2 = (1-coeff^2)*(1-‖u‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, a,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_step_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖step z w‖ ≤ 1 := by
  have hu : ‖z*w‖ ≤ 1 := by simpa using mul_le_one₀ hz (norm_nonneg _) hw
  have h := norm_gap (z*w)
  rw [step, norm_div, div_le_one (norm_pos_iff.mpr (step_denom hz hw))]
  nlinarith [coeff_sq, norm_nonneg (1+a*(z*w)), norm_nonneg (a+z*w),
    sq_nonneg (1-‖z*w‖), norm_nonneg (z*w)]

theorem norm_step_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖step z w‖ = 1 := by
  have h := norm_gap (z*w)
  rw [norm_mul z w,hz,hw] at h
  rw [step, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (step_denom hz.le hw.le))]
  nlinarith [norm_nonneg (1+a*(z*w)), norm_nonneg (a+z*w)]

theorem approximant_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖approximant n z‖ ≤ 1 := by
  induction n with
  | zero => simp [approximant]
  | succ n ih => exact norm_step_le hz ih

theorem approximant_boundary (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖approximant n z‖ = 1 := by
  induction n with
  | zero => simp [approximant]
  | succ n ih => exact norm_step_eq hz ih

theorem approximant_one (n : ℕ) : approximant n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step 1 (approximant n 1) = 1
    have h := step_denom (z:=1) (w:=1) (by simp) (by simp)
    simpa [ih,step,add_comm a 1] using div_self (show 1+a ≠ 0 by simpa using h)

theorem approximant_analytic (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (approximant n) z := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    change AnalyticAt ℂ (fun v => (a+v*approximant n v)/(1+a*(v*approximant n v))) z
    exact (analyticAt_const.add (analyticAt_id.mul ih)).div
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul ih)))
      (step_denom hz (approximant_le _ hz))

end SchurBoundary

noncomputable section
open Polynomial
namespace SchurBoundary

private theorem polynomial_pair (n : ℕ) :
    ∃ P Q : Polynomial ℂ, P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
      ∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0 ∧ approximant n z = P.eval z / Q.eval z := by
  induction n with
  | zero => exact ⟨1,1,by simp,by simp,by simp [approximant]⟩
  | succ n ih =>
    obtain ⟨P,Q,hP,hQ,hrep⟩ := ih
    have hX : (X*P).natDegree ≤ n+1 := by
      refine (natDegree_mul_le (p:=X) (q:=P)).trans ?_
      simpa [Nat.add_comm] using Nat.add_le_add (le_refl 1) hP
    refine ⟨C a * Q + X * P, Q + C a * (X*P), ?_, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le a Q).trans (Nat.le_succ_of_le hQ)) hX
    · exact natDegree_add_le_of_degree_le (Nat.le_succ_of_le hQ) ((natDegree_C_mul_le a (X*P)).trans hX)
    · intro z hz
      obtain ⟨hq, he⟩ := hrep z hz
      have hden := step_denom hz (approximant_le n hz)
      have hpoly : Q.eval z + a*(z*P.eval z) ≠ 0 := by
        intro hh
        apply hden
        rw [he]
        field_simp
        linear_combination hh
      simp only [eval_add, eval_mul, eval_C, eval_X]
      refine ⟨hpoly, ?_⟩
      change (a+z*approximant n z)/(1+a*(z*approximant n z)) = _
      rw [he]
      rw [he] at hden
      field_simp

theorem approximant_blaschke (n : ℕ) :
    OMA.S_mo_490333.IsBlaschkeAtMost n (approximant n) := by
  obtain ⟨P,Q,hP,hQ,hrep⟩ := polynomial_pair n
  exact ⟨P,Q,hP,hQ,hrep,fun z hz => approximant_boundary n hz⟩

end SchurBoundary

noncomputable section
open Set Filter
open scoped Topology
namespace SchurBoundary

def radical (z : ℂ) := (1+z^2).sqrt
def den (z : ℂ) := 1-z+radical z
def schur (z : ℂ) := 2*a/den z

theorem radical_sq (z : ℂ) : radical z ^ 2 = 1+z^2 := by
  unfold radical Complex.sqrt
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem den_ne (z : ℂ) : den z ≠ 0 := by
  intro h
  have hs : radical z = z-1 := by unfold den at h; linear_combination h
  have ht := radical_sq z
  rw [hs] at ht
  have hz : z = 0 := by linear_combination -ht / 2
  subst z
  norm_num [radical] at hs

theorem schur_zero : schur 0 = a := by
  simp [schur, den, radical]
  ring

theorem schur_one : schur 1 = -1 := by
  have ht : (2:ℂ).sqrt = (Real.sqrt 2 : ℝ) := by
    have he : (((Real.sqrt 2 : ℝ):ℂ))^2 = 2 := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    exact (congrArg (fun w : ℂ => w ^ (2⁻¹:ℂ)) he.symm).trans
      (Complex.sq_cpow_two_inv (by simp))
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ))).ne'
  simp [schur,den,radical,show (1:ℂ)+1=2 by norm_num,ht,a,coeff]
  field_simp

theorem disk_slit {z : ℂ} (hz : ‖z‖ < 1) : 1+z^2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by decide)

theorem schur_analytic {z : ℂ} (hz : 1+z^2 ∈ Complex.slitPlane) : AnalyticAt ℂ schur z := by
  have hs := Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hz
  have hp : AnalyticAt ℂ (fun w : ℂ => 1+w^2) z := analyticAt_const.add (analyticAt_id.pow 2)
  have hr := hs.comp (f:=fun w : ℂ => 1+w^2) hp
  exact analyticAt_const.div ((analyticAt_const.sub analyticAt_id).add hr) (den_ne z)

theorem schur_relation (z : ℂ) : schur z-a = z*schur z*(1-a*schur z) := by
  have ha : a^2=(1/2:ℂ) := by
    simpa [a] using congrArg Complex.ofReal coeff_sq
  have hd : den z ^ 2 - 2*(1-z)*den z = 2*z := by
    unfold den
    linear_combination radical_sq z
  unfold schur
  field_simp [den_ne]
  linear_combination -a*hd + (4*a*z)*ha

theorem schur_ne_unit {z : ℂ} (hz : ‖z‖ < 1) : ‖schur z‖ ≠ 1 := by
  intro hu
  have hnorm := norm_gap (-(schur z))
  simp only [norm_neg,hu] at hnorm
  have hgap : ‖schur z-a‖ = ‖1-a*schur z‖ := by
    rw [show a+ -schur z = a-schur z by ring, norm_sub_rev a,
      show 1+a* -schur z = 1-a*schur z by ring] at hnorm
    nlinarith [norm_nonneg (schur z-a),norm_nonneg (1-a*schur z)]
  have hne : 1-a*schur z ≠ 0 := by
    simpa [sub_eq_add_neg] using step_denom (z:=(-1)) (w:=schur z) (by simp) hu.le
  have h := congrArg norm (schur_relation z)
  rw [norm_mul, norm_mul, hu, mul_one, hgap] at h
  nlinarith [norm_pos_iff.mpr hne, mul_pos (sub_pos.mpr hz) (norm_pos_iff.mpr hne)]

theorem schur_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖schur z‖ < 1 := by
  by_contra! h
  have hc : ContinuousOn (fun w => ‖schur w‖) (Metric.ball (0:ℂ) 1) := by
    intro w hw
    exact (schur_analytic (disk_slit (by simpa using hw))).continuousAt.norm.continuousWithinAt
  have hv := (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.intermediate_value
    (Metric.mem_ball_self (by norm_num)) (show z ∈ Metric.ball 0 1 by simpa using hz) hc
  obtain ⟨w,hw,he⟩ := hv (show (1:ℝ) ∈ Icc ‖schur 0‖ ‖schur z‖ from
    ⟨by simpa [schur_zero] using norm_a_lt.le,h⟩)
  exact schur_ne_unit (by simpa using hw) he

def factor (w : ℂ) := coeff^2*(1+‖w‖^2)-2*coeff*w.re

theorem circle_factor (w : ℂ) :
    ‖w-a‖^2 - ‖w‖^2*‖1-a*w‖^2 = (1-‖w‖^2)*factor w := by
  unfold factor
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, a,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem arc_exists : ∃ V : Set ℂ, IsOpen V ∧ (1:ℂ) ∈ V ∧ ∀ z ∈ V, ‖z‖ = 1 →
    ContinuousWithinAt schur (Metric.closedBall 0 1) z ∧ ‖schur z‖ = 1 := by
  have ho : IsOpen {z : ℂ | 1+z^2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.add (continuous_id.pow _))
  have hone : 1+(1:ℂ)^2 ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hf : Continuous factor := by unfold factor; fun_prop
  have hne : factor (schur 1) ≠ 0 := by
    rw [schur_one, factor, coeff_sq]
    simp
    unfold coeff
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  have hn := (hf.continuousAt.comp (schur_analytic hone).continuousAt).eventually_ne hne
  obtain ⟨V,hV,hoV,h1V⟩ := mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds hone) hn)
  refine ⟨V,hoV,h1V,?_⟩
  intro z hz hu
  obtain ⟨hs,hfne⟩ := hV hz
  refine ⟨(schur_analytic hs).continuousAt.continuousWithinAt,?_⟩
  have he := congrArg norm (schur_relation z)
  rw [norm_mul,norm_mul,hu,one_mul] at he
  have h := circle_factor (schur z)
  rw [he,mul_pow,sub_self] at h
  have hsq := (mul_eq_zero.mp h.symm).resolve_right hfne
  nlinarith [norm_nonneg (schur z)]

end SchurBoundary

noncomputable section
open Filter Set
open scoped Topology
namespace SchurBoundary

private theorem schur_fixed {z : ℂ} (hz : ‖z‖ < 1) : schur z = step z (schur z) := by
  rw [step,eq_div_iff (step_denom hz.le (schur_lt hz).le)]
  linear_combination schur_relation z

private theorem step_difference {z u v : ℂ}
    (hu : 1+a*(z*u) ≠ 0) (hv : 1+a*(z*v) ≠ 0) :
    step z u - step z v = z*((1-a^2)*(u-v))/((1+a*(z*u))*(1+a*(z*v))) := by
  unfold step
  rw [div_sub_div _ _ hu hv]
  congr 1
  ring

private theorem germ_factor (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), approximant n z-schur z = z^n*g z := by
  have hf : AnalyticAt ℂ schur 0 := schur_analytic (disk_slit (by simp))
  induction n with
  | zero =>
    exact ⟨fun z => 1-schur z,analyticAt_const.sub hf,by simp [approximant]⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    let g' := fun z => (1-a^2)*g z / ((1+a*(z*approximant n z))*(1+a*(z*schur z)))
    refine ⟨g',?_,?_⟩
    · have hb := approximant_analytic n (z:=0) (by simp)
      exact (analyticAt_const.mul hg).div
        ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul hb))).mul
        (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul hf)))) (by simp)
    · filter_upwards [he, Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hh hz
      have hlt : ‖z‖ < 1 := by simpa using hz
      change step z (approximant n z)-schur z = _
      calc
        _ = step z (approximant n z)-step z (schur z) := by rw [← schur_fixed hlt]
        _ = _ := by
          rw [step_difference (step_denom hlt.le (approximant_le n hlt.le))
            (step_denom hlt.le (schur_lt hlt).le),hh,pow_succ]
          unfold g'
          ring

theorem approximant_jets (n j : ℕ) (hj : j < n) :
    iteratedDeriv j (approximant n) 0 = iteratedDeriv j schur 0 := by
  have hb := approximant_analytic n (z:=0) (by simp)
  have hf : AnalyticAt ℂ schur 0 := schur_analytic (disk_slit (by simp))
  have hd : AnalyticAt ℂ (approximant n-schur) 0 := hb.sub hf
  have ho : (n:ℕ∞) ≤ analyticOrderAt (approximant n-schur) 0 := by
    apply (natCast_le_analyticOrderAt hd).2
    obtain ⟨g,hg,he⟩ := germ_factor n
    exact ⟨g,hg,by simpa using he⟩
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd).1 ho j hj
  rwa [iteratedDeriv_sub hb.contDiffAt hf.contDiffAt,sub_eq_zero] at hz

end SchurBoundary

open Filter Set
open scoped Topology
open SchurBoundary

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490333.main) := by
  intro h
  obtain ⟨V,ho,h1,hbd⟩ := arc_exists
  have hu := h schur V approximant ho (fun z hz => ⟨schur_analytic (disk_slit hz),(schur_lt hz).le⟩)
    hbd approximant_blaschke approximant_jets {1} isCompact_singleton
    (by simp) (by simpa using h1)
  have hp := hu.tendsto_at (Set.mem_singleton (1:ℂ))
  simp only [approximant_one,schur_one] at hp
  have he : (1:ℂ) = -1 := tendsto_nhds_unique tendsto_const_nhds hp
  norm_num at he
