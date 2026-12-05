import OMAStatements.S_mo_36215

/-! An exponential-moment proof of the subcritical branching-process tail bound.
Louigi Addario-Berry gave an affirmative answer and a stopping-time sketch in the
original MathOverflow discussion. Aryan-Poonacha registered the statement in #116818.
This proof uses a one-generation drift estimate, the conditional history identity,
and Markov's inequality for increasing partial sums. -/

noncomputable section
namespace Branching36215

theorem pointwise_majorant {y q : ℝ} (hy : 0 ≤ y) (hq : 0 < q) :
    Real.exp ((y + Real.sqrt y)/10) ≤ Real.exp (y/10) +
      (3/20) * (y / (2*q) + q/2 * Real.exp (2*y/5)) := by
  have h := Real.add_one_le_exp (-(Real.sqrt y/10))
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (Real.sqrt y/10)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  have hs := Real.sq_sqrt hy
  have hs0 := Real.sqrt_nonneg y
  have ht : Real.sqrt y/10 ≤ 1/40+y/10 := by nlinarith [sq_nonneg (Real.sqrt y-1/2)]
  have hcoeff : Real.exp (1/40) ≤ 3/2 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/40)
      (by norm_num)).trans (by norm_num)
  have hexp : Real.exp (y/10) * Real.exp (Real.sqrt y/10) ≤ (3/2)*Real.exp (y/5) := by
    rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (1/40+y/5) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hexpsq : (Real.exp (y/5))^2 = Real.exp (2*y/5) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hyoung : Real.sqrt y * Real.exp (y/5) ≤ y/(2*q)+q/2*Real.exp (2*y/5) := by
    rw [← hexpsq]
    field_simp [hq.ne']
    nlinarith [sq_nonneg (Real.sqrt y-q*Real.exp (y/5))]
  rw [show (y+Real.sqrt y)/10 = y/10+Real.sqrt y/10 by ring, Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_left hexp hs0,
    mul_nonneg (Real.exp_pos (y/10)).le (sub_nonneg.mpr hh)]

theorem integrate_majorant {s mean moment₁ moment₂ : ℝ} (hs : 0 < s)
    (hmean : mean ≤ s/10) (h₁ : moment₁ ≤ Real.exp (s/50))
    (h₂ : moment₂ ≤ Real.exp (2*s/25)) :
    let q := Real.sqrt s/3
    moment₁+(3/20)*(mean/(2*q)+q/2*moment₂) ≤ Real.exp (s/10 + Real.sqrt s/20) := by
  dsimp only
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  have hA : mean/(2*(Real.sqrt s/3)) ≤ Real.sqrt s/6 := by
    apply (div_le_iff₀ (by positivity)).mpr; nlinarith
  have hB := mul_le_mul_of_nonneg_left (h₂.trans (Real.exp_le_exp.mpr (show 2*s/25 ≤ s/10 by linarith)))
    (show 0 ≤ (Real.sqrt s/3)/2 by positivity)
  have hC := h₁.trans (Real.exp_le_exp.mpr (show s/50 ≤ s/10 by linarith))
  have hD : 1 ≤ Real.exp (s/10) := Real.one_le_exp (by positivity)
  have hE := mul_le_mul_of_nonneg_left hD hq.le
  have hF := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.sqrt s/20)) (Real.exp_pos (s/10)).le
  rw [Real.exp_add]
  nlinarith

end Branching36215

/-! Poisson offspring moments for Louigi Addario-Berry's branching problem,
in the catalogue formalization by Aryan-Poonacha. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_36215

namespace Branching36215

private lemma poisson_mean (r : ℝ≥0) :
    (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r) = r := by
  have h : HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial)) (r:ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    convert! (hasSum_one_poissonMeasure r).mul_left (r:ℝ) using 1
    · ext n
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp

    · simp
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal ((n:ℝ) * (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial)) := by
      congr 1; ext n
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq]; simp

private lemma poisson_exp (r : ℝ≥0) (u : ℝ) :
    (∫⁻ n : ℕ, ENNReal.ofReal (Real.exp (u * n)) ∂poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r:ℝ) * (Real.exp u - 1))) := by
  have h : HasSum (fun n : ℕ => Real.exp (u*n) * (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial))
      (Real.exp ((r:ℝ)*(Real.exp u-1))) := by
    convert! (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*Real.exp u)).mul_left (Real.exp (-(r:ℝ))) using 1
    · ext n
      rw [mul_pow, mul_comm u, Real.exp_nat_mul]
      ring
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq]

theorem mean_offspring (m : ℕ → ℝ≥0) (s : ℝ≥0)
    (hsum : Summable (fun i => (m i:ℝ)^2)) :
    (∫⁻ v, offspring m v ∂counts m s) = ENNReal.ofReal ((s:ℝ)*(∑' i, (m i:ℝ)^2)) := by
  have hcast (i : ℕ) : Measurable (fun v : ℕ → ℕ => (v i : ℝ≥0∞)) :=
    (Measurable.of_discrete : Measurable (fun v : ℕ => (v : ℝ≥0∞))).comp (measurable_pi_apply i)
  have each (i : ℕ) : (∫⁻ v : ℕ → ℕ, (v i : ℝ≥0∞) ∂counts m s) = ↑(s*m i) :=
    ((measurePreserving_eval_infinitePi (fun i => poissonMeasure (s*m i)) i).lintegral_comp
      (f := fun n : ℕ => (n:ℝ≥0∞)) .of_discrete).trans (poisson_mean _)
  unfold offspring
  rw [lintegral_tsum (f := fun i (v : ℕ → ℕ) => (m i : ℝ≥0∞) * (v i : ℝ≥0∞)) (fun i => (measurable_const.mul (hcast i)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (hcast _), each]
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (hsum.mul_left (s:ℝ))]
  congr 1; ext i
  simp [pow_two, ENNReal.ofReal_mul, mul_left_comm]

theorem measurable_offspring (m : ℕ → ℝ≥0) : Measurable (offspring m) :=
  Measurable.tsum fun i => measurable_const.mul
    ((Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ≥0∞))).comp (measurable_pi_apply i))

theorem offspring_ne_top_ae (m : ℕ → ℝ≥0) (s : ℝ≥0) (hsum : Summable (fun i => (m i:ℝ)^2)) :
    ∀ᵐ v ∂counts m s, offspring m v ≠ ⊤ :=
  (ae_lt_top (measurable_offspring m) (by rw [mean_offspring m s hsum]; exact ENNReal.ofReal_ne_top)).mono fun _ h => h.ne

private lemma finite_exp_le (m : ℕ → ℝ≥0) (s : ℝ≥0) (hsum : Summable (fun i => (m i:ℝ)^2))
    (hk : (∑' i, (m i:ℝ)^2) < 1/10) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (I : Finset ℕ) :
    (∫⁻ v : ℕ → ℕ, ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, (m i:ℝ) * (v i : ℝ))) ∂counts m s) ≤
    ENNReal.ofReal (Real.exp (2*t*(1/10)*(s:ℝ))) := by
  let X (i n : ℕ) := ENNReal.ofReal (Real.exp ((t*(m i:ℝ)) * n))
  have point (v : ℕ → ℕ) : ENNReal.ofReal (Real.exp (t * ∑ i ∈ I, (m i:ℝ) * (v i:ℝ))) =
      ∏ i ∈ I, X i (v i) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    simp only [X, mul_assoc]
  have marg (i : ℕ) : (∫⁻ v : ℕ → ℕ, X i (v i) ∂counts m s) =
      ENNReal.ofReal (Real.exp (((s*m i : ℝ≥0):ℝ) * (Real.exp (t*(m i:ℝ))-1))) :=
    ((measurePreserving_eval_infinitePi (fun i => poissonMeasure (s*m i)) i).lintegral_comp
      (f := X i) .of_discrete).trans (poisson_exp _ _)
  simp_rw [point]
  have hInd : iIndepFun (fun i (v : ℕ → ℕ) => X i (v i)) (counts m s) :=
    iIndepFun_infinitePi (P := fun i => poissonMeasure (s*m i)) (X := X) (fun _ => .of_discrete)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun I _ hInd
    (fun i => (Measurable.of_discrete : Measurable (X i)).comp (measurable_pi_apply i))]
  simp_rw [marg]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc
    ∑ i ∈ I, ((s*m i : ℝ≥0):ℝ) * (Real.exp (t*(m i:ℝ))-1) ≤
        ∑ i ∈ I, (2*t*(s:ℝ))*(m i:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hsqi : (m i:ℝ)^2 ≤ ∑' j, (m j:ℝ)^2 := hsum.le_tsum i (fun _ _ => sq_nonneg _)
      have hi : (m i:ℝ) ≤ 1 := by nlinarith [sq_nonneg ((m i:ℝ)-1)]
      have hmi := (m i).coe_nonneg
      have htm : 0 ≤ t*(m i:ℝ) := mul_nonneg ht hmi
      have he := Real.abs_exp_sub_one_le (x := t*(m i:ℝ)) (by rw [abs_of_nonneg htm]; exact mul_le_one₀ ht1 hmi hi)
      rw [abs_of_nonneg htm] at he
      have hh := (le_abs_self _).trans he
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg s.coe_nonneg hmi)]
    _ = (2*t*(s:ℝ))* ∑ i ∈ I, (m i:ℝ)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hi := (hsum.sum_le_tsum I (fun i _ => sq_nonneg _)).trans hk.le
      nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*t*(s:ℝ) by positivity)]

theorem exp_offspring_le (m : ℕ → ℝ≥0) (s : ℝ≥0) (hsum : Summable (fun i => (m i:ℝ)^2))
    (hk : (∑' i, (m i:ℝ)^2) < 1/10) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (t*(offspring m v).toReal)) ∂counts m s) ≤
      ENNReal.ofReal (Real.exp (2*t*(1/10)*(s:ℝ))) := by
  let F (n : ℕ) (v : ℕ → ℕ) :=
    ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range n, (m i:ℝ) * (v i:ℝ)))
  have mF (n : ℕ) : Measurable (F n) := by
    apply ENNReal.measurable_ofReal.comp
    apply Real.continuous_exp.measurable.comp
    apply measurable_const.mul
    exact (Finset.range n).measurable_sum fun i _ => measurable_const.mul
      ((Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply i))
  have lim (v : ℕ → ℕ) (hv : offspring m v ≠ ⊤) :
      Tendsto (fun n => F n v) atTop (𝓝 (ENNReal.ofReal (Real.exp (t*(offspring m v).toReal)))) := by
    have hh := (ENNReal.tendsto_toReal hv).comp (ENNReal.tendsto_nat_tsum
      (fun i => (m i:ℝ≥0∞) * (v i:ℝ≥0∞)))
    have hsum' : Tendsto (fun n => ∑ i ∈ Finset.range n, (m i:ℝ) * (v i:ℝ))
        atTop (𝓝 (offspring m v).toReal) := by
      convert! hh using 1
      ext n
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_sum (s := Finset.range n) (f := fun i => (m i : ℝ≥0∞) * (v i : ℝ≥0∞))
        (fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp))]
      simp [ENNReal.toReal_mul]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp
      ((Real.continuous_exp.continuousAt.tendsto).comp (tendsto_const_nhds.mul hsum'))
  calc
    _ = ∫⁻ v, liminf (fun n => F n v) atTop ∂counts m s :=
      lintegral_congr_ae <| (offspring_ne_top_ae m s hsum).mono fun v hv => (lim v hv).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ v, F n v ∂counts m s) atTop := lintegral_liminf_le mF
    _ ≤ _ := liminf_le_of_frequently_le <| (Eventually.of_forall fun n =>
      finite_exp_le m s hsum hk t ht ht1 (Finset.range n)).frequently

end Branching36215

open MeasureTheory Filter
open scoped ENNReal
namespace Branching36215

theorem drift_of_moments {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {s : ℝ} (hs : 0 ≤ s) (Y : α → ℝ) (hY : Measurable Y) (hy : ∀ a, 0 ≤ Y a)
    (hm : ∫⁻ a, ENNReal.ofReal (Y a) ∂P ≤ ENNReal.ofReal (s/10))
    (hA : ∫⁻ a, ENNReal.ofReal (Real.exp ((Y a)/10)) ∂P ≤ ENNReal.ofReal (Real.exp (s/50)))
    (hB : ∫⁻ a, ENNReal.ofReal (Real.exp (2*(Y a)/5)) ∂P ≤ ENNReal.ofReal (Real.exp (2*s/25))) :
    ∫⁻ a, ENNReal.ofReal (Real.exp ((Y a + Real.sqrt (Y a))/10)) ∂P ≤
      ENNReal.ofReal (Real.exp (s/10 + Real.sqrt s/20)) := by
  rcases eq_or_lt_of_le hs with hzero | hs
  · subst s
    have hz : (fun a => ENNReal.ofReal (Y a)) =ᵐ[P] 0 := by
      apply (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hY)).mp
      simpa using hm
    have h : (fun a => ENNReal.ofReal (Real.exp ((Y a + Real.sqrt (Y a))/10))) =ᵐ[P] fun _ => 1 := by
      filter_upwards [hz] with a ha
      have hya : Y a = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp ha) (hy a)
      simp [hya]
    rw [lintegral_congr_ae h]
    simp
  let q := Real.sqrt s/3
  have hv : 0 < q := by dsimp [q]; positivity
  let A := fun a => ENNReal.ofReal (Real.exp (Y a/10))
  let B := fun a => ENNReal.ofReal (Real.exp (2*Y a/5))
  let Z := fun a => ENNReal.ofReal (Y a)
  have ma : Measurable A := by dsimp [A]; fun_prop
  have mb : Measurable B := by dsimp [B]; fun_prop
  have mz : Measurable Z := ENNReal.measurable_ofReal.comp hY
  let c := ENNReal.ofReal (3/20)
  let d := ENNReal.ofReal (1/(2*q))
  let e := ENNReal.ofReal (q/2)
  calc
    _ ≤ ∫⁻ a, A a+c*(d*Z a+e*B a) ∂P := by
      apply lintegral_mono
      intro a
      have h := ENNReal.ofReal_le_ofReal (pointwise_majorant (hy a) hv)
      dsimp [A,B,c,d,e,Z]
      have hya := hy a
      convert h using 1
      rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/20),
        ENNReal.ofReal_add (div_nonneg (hy _) (by positivity)) (by positivity),
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ q/2)]
      rw [show Y a/(2*q) = (1/(2*q))*Y a by ring, ENNReal.ofReal_mul (by positivity)]
    _ = (∫⁻ a, A a ∂P) + c*(d*(∫⁻ a, Z a ∂P)+e*(∫⁻ a, B a ∂P)) := by
      rw [lintegral_add_left ma, lintegral_const_mul' c _ (by simp [c]),
        lintegral_add_left (show Measurable (fun a => d*Z a) from measurable_const.mul mz),lintegral_const_mul d mz,lintegral_const_mul e mb]
    _ ≤ ENNReal.ofReal (Real.exp (s/50)) + c*(d*ENNReal.ofReal (s/10)+e*ENNReal.ofReal (Real.exp (2*s/25))) := by
      gcongr
    _ ≤ _ := by
      have h := integrate_majorant hs (le_refl (s/10)) (le_refl (Real.exp (s/50))) (le_refl (Real.exp (2*s/25)))
      change Real.exp (s/50) + 3/20*(s/10/(2*q)+q/2*Real.exp (2*s/25)) ≤ _ at h
      apply le_trans _ (ENNReal.ofReal_le_ofReal h)
      dsimp [c,d,e]
      rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/20),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ q/2)]
      rw [show s/10/(2*q) = (1/(2*q))*(s/10) by ring, ENNReal.ofReal_mul (by positivity)]

end Branching36215

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open OMA.S_mo_36215
namespace Branching36215

theorem drift (m : ℕ → ℝ≥0) (hsum : Summable (fun i => (m i : ℝ)^2))
    (hk : (∑' i, (m i:ℝ)^2) < 1/10) (s : ℝ≥0) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (((offspring m v).toReal + Real.sqrt (offspring m v).toReal)/10))
      ∂counts m s ≤ ENNReal.ofReal (Real.exp ((s:ℝ)/10 + Real.sqrt (s:ℝ)/20)) := by
  let : IsProbabilityMeasure (counts m s) := by unfold counts; infer_instance
  apply drift_of_moments (s := (s:ℝ)) (counts m s) s.coe_nonneg _ (ENNReal.measurable_toReal.comp (measurable_offspring m))
    (fun _ => ENNReal.toReal_nonneg)
  · calc
      _ ≤ ∫⁻ v, offspring m v ∂counts m s := lintegral_mono fun _ => ENNReal.ofReal_toReal_le
      _ ≤ _ := by
        rw [mean_offspring m s hsum]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left hk.le s.coe_nonneg).trans_eq (by ring)
  · have h := exp_offspring_le m s hsum hk (1/10) (by norm_num) (by norm_num)
    simpa only [Function.comp_apply, show ∀ x : ℝ, (1/10)*x = x/10 by intro; ring,
      show ∀ x : ℝ, 2*(1/10)*(1/10)*x = x/50 by intro; ring] using h
  · have h := exp_offspring_le m s hsum hk (2/5) (by norm_num) (by norm_num)
    simpa only [Function.comp_apply, show ∀ x : ℝ, (2/5)*x = 2*x/5 by intro; ring,
      show ∀ x : ℝ, 2*(2/5)*(1/10)*x = 2*x/25 by intro; ring] using h

end Branching36215

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open OMA.S_mo_36215
namespace Branching36215

private def ee (a : ℝ) := ENNReal.ofReal (Real.exp a)
private theorem ee_add (a b : ℝ) : ee (a+b)=ee a * ee b := by
  simp [ee,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
private theorem ee_mono {a b : ℝ} (h : a ≤ b) : ee a ≤ ee b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
private def costSum (n : ℕ) (z : ℕ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, Real.sqrt (z i : ℝ)
private def potential (n : ℕ) (z : ℕ → ℝ≥0) :=
  ee (costSum n z / 20) * ee (((z n : ℝ)+Real.sqrt (z n : ℝ))/10)

theorem tail_of_drift (m : ℕ → ℝ≥0)
    (drift : ∀ s : ℝ≥0, (∫⁻ v, ENNReal.ofReal (Real.exp
      (((offspring m v).toReal+Real.sqrt (offspring m v).toReal)/10)) ∂counts m s) ≤
        ENNReal.ofReal (Real.exp ((s:ℝ)/10+Real.sqrt (s:ℝ)/20)))
    (x : ℝ≥0) (P : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure P]
    (initial : ∀ᵐ z ∂P, z 0=x)
    (law : ∀ n (F : (Fin (n+1) → ℝ≥0) → ℝ≥0∞ → ℝ≥0∞),
      Measurable (Function.uncurry F) →
      (∫⁻ z, F (fun j => z j.val) (z (n+1)) ∂P) =
      ∫⁻ z, (∫⁻ v, F (fun j => z j.val) (offspring m v) ∂counts m (z n)) ∂P) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ t : ℝ, 0 ≤ t →
      P {z | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} ≤
        ENNReal.ofReal (C*Real.exp (-(c*t))) := by
  classical
  let start := ((x:ℝ)+Real.sqrt (x:ℝ))/10
  have step (n : ℕ) : (∫⁻ z, potential (n+1) z ∂P) ≤ ∫⁻ z, potential n z ∂P := by
    let F := fun (h : Fin (n+1) → ℝ≥0) (v : ℝ≥0∞) =>
      ee ((∑ j : Fin (n+1), Real.sqrt (h j:ℝ))/20) *
        ee ((v.toReal+Real.sqrt v.toReal)/10)
    have meas : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F ee
      fun_prop
    have sumInc (z : ℕ → ℝ≥0) : (∑ j : Fin (n+1), Real.sqrt (z j.val:ℝ)) = costSum (n+1) z :=
      Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (z i:ℝ)) _
    have eq := law n F meas
    dsimp only [F] at eq
    simp only [ENNReal.coe_toReal,sumInc] at eq
    change (∫⁻ z, potential (n+1) z ∂P) = _ at eq
    rw [eq]
    apply lintegral_mono
    intro z
    dsimp only
    rw [lintegral_const_mul' (ee (costSum (n+1) z/20)) _ (show ee _ ≠ ∞ from ENNReal.ofReal_ne_top)]
    have h := mul_le_mul_right (drift (z n)) (ee (costSum (n+1) z/20))
    refine h.trans_eq ?_
    change ee _*ee _ = ee _*ee _
    rw [←ee_add,←ee_add]
    congr 1
    simp [costSum,Finset.sum_range_succ]
    ring
  have moment (n : ℕ) : (∫⁻ z, potential n z ∂P) ≤ ee start := by
    induction n with
    | zero =>
      have ae : potential 0 =ᵐ[P] fun _ => ee start := by
        filter_upwards [initial] with z hz
        simp [potential,costSum,ee,hz,start]
      simp [lintegral_congr_ae ae]
    | succ n ih => exact (step n).trans ih
  refine ⟨Real.exp start,1/20,Real.exp_pos _,by norm_num,?_⟩
  intro t ht
  let event := fun n => {z : ℕ → ℝ≥0 | t < costSum n z}
  have em (n : ℕ) : MeasurableSet (event n) := by
    apply measurableSet_lt measurable_const
    unfold costSum; fun_prop
  have inc : Monotone event := by
    intro n k hn z hz
    exact lt_of_lt_of_le hz (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => Real.sqrt_nonneg (z i:ℝ)))
  have bound (n : ℕ) : P (event n) ≤ ee (-t/20)*ee start := by
    rw [← lintegral_indicator_one (em n)]
    calc
      _ ≤ ∫⁻ z, ee (-t/20)*potential n z ∂P := by
        apply lintegral_mono
        intro z
        by_cases hz : z∈event n
        · rw [Set.indicator_of_mem hz]
          change t < costSum n z at hz
          change 1 ≤ ee _ * (ee _ * ee _)
          rw [←ee_add,←ee_add]
          have hnon : 0 ≤ (z n:ℝ) := (z n).coe_nonneg
          have h := ee_mono (show 0 ≤ -t/20 + (costSum n z/20 +
              ((z n:ℝ)+Real.sqrt (z n:ℝ))/10) by linarith [Real.sqrt_nonneg (z n:ℝ)])
          simpa [ee] using h
        · rw [Set.indicator_of_notMem hz];exact bot_le
      _ = ee (-t/20)*(∫⁻ z, potential n z ∂P) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_right (moment n) _
  have unionEq : {z : ℕ → ℝ≥0 | ENNReal.ofReal t < ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))} =
      ⋃ n, event n := by
    ext z
    simp only [Set.mem_ofPred_eq,ENNReal.tsum_eq_iSup_nat,lt_iSup_iff,Set.mem_iUnion]
    apply exists_congr
    intro n
    change (ENNReal.ofReal t < ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.sqrt (z i:ℝ))) ↔ _
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.sqrt_nonneg (z i:ℝ))]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  rw [unionEq,inc.measure_iUnion]
  apply iSup_le
  intro n
  refine (bound n).trans_eq ?_
  rw [mul_comm,ee,ee, ←ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 3
  ring

end Branching36215

theorem OMA.solution : type_of% @OMA.S_mo_36215.main := by
  intro m _ hsum hk x _ P hP initial law
  exact Branching36215.tail_of_drift m (Branching36215.drift m hsum hk) x P initial law
