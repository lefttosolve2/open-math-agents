import OMAStatements.S_mo_149604

namespace OMA.X_mo_149604

open OMA.S_mo_149604

noncomputable def E (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)

theorem E_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (E k) (-(Real.exp (-x) * x ^ k / (k.factorial : ℝ))) x := by
  induction k with
  | zero =>
    unfold E
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
    exact (hasDerivAt_neg x).exp.congr_deriv (by ring)
  | succ k ih =>
    have e : E (k + 1) = fun y => E k y + Real.exp (-y) * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      funext y; unfold E; rw [Finset.sum_range_succ, mul_add]
    rw [e]
    have h1 := (hasDerivAt_neg x).exp
    have h2 := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
    have h3 := ih.add (h1.mul h2)
    refine h3.congr_deriv ?_
    have hf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [hf]
    field_simp
    push_cast
    ring

theorem P_formula (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero => simp [P]
  | succ k =>
    simp only [P]
    have hint : ∫ x in (0 : ℝ)..t, Real.exp (-x) * x ^ k =
        (k.factorial : ℝ) * (E k 0 - E k t) := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun y => -(k.factorial : ℝ) * E k y) (Real.exp (-x) * x ^ k) x := by
        intro x _
        have := (E_deriv k x).const_mul (-(k.factorial : ℝ))
        refine this.congr_deriv ?_
        have hk : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [neg_mul_neg, mul_div_assoc', mul_div_cancel_left₀ _ hk]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · ring
      · apply Continuous.intervalIntegrable; fun_prop
    rw [hint, Real.Gamma_nat_eq_factorial]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have e0 : E k 0 = 1 := by
      unfold E
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · simp
    rw [e0, mul_div_cancel_left₀ _ hk]
    unfold E
    ring


theorem exp_hasSum (t : ℝ) : HasSum (fun j : ℕ => t ^ j / (j.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t

theorem tail_le (k : ℕ) (t s : ℝ) (ht : 0 < t) (hs : 1 ≤ s) :
    Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤ Real.exp (t * s) / s ^ k := by
  have hs0 : 0 < s := by linarith
  have h1 := exp_hasSum t
  have h2 : HasSum (fun j : ℕ => if j ∈ Finset.range k then t ^ j / (j.factorial : ℝ) else 0)
      (∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
    have h2' : HasSum (fun j : ℕ => if j ∈ Finset.range k then t ^ j / (j.factorial : ℝ) else 0)
        (∑ j ∈ Finset.range k, if j ∈ Finset.range k then t ^ j / (j.factorial : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero (by intro b hb; simp [hb])
    have e : (∑ j ∈ Finset.range k, if j ∈ Finset.range k then t ^ j / (j.factorial : ℝ) else 0)
        = ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
      Finset.sum_congr rfl (fun j hj => by simp [hj])
    rw [e] at h2'
    exact h2'
  have h3 := h1.sub h2
  have h4 := (exp_hasSum (t * s)).div_const (s ^ k)
  refine hasSum_le ?_ h3 h4
  intro j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  by_cases hj : j ∈ Finset.range k
  · simp only [hj, if_true, sub_self]; positivity
  · simp only [hj, if_false, sub_zero]
    have hjk : k ≤ j := by simpa using hj
    rw [mul_pow, div_div, div_le_div_iff₀ hf (by positivity)]
    have : s ^ k ≤ s ^ j := pow_le_pow_right₀ hs hjk
    have htj : 0 < t ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos htj hf))]

theorem head_le (m k : ℕ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hk : k ≤ m) :
    ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤ Real.exp (t * r) / r ^ m := by
  calc ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ) / r ^ m := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j ≤ m := by simp at hj; omega
        have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
        rw [mul_pow, div_div, div_le_div_iff₀ hf (by positivity)]
        have : r ^ m ≤ r ^ j := pow_le_pow_of_le_one hr.le hr1 hjm
        have htj : 0 < t ^ j := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos htj hf))]
    _ = (∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ)) / r ^ m := by
        rw [Finset.sum_div]
    _ ≤ Real.exp (t * r) / r ^ m := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.sum_le_exp_of_nonneg (by positivity) k

theorem P_nonneg (k : ℕ) (t : ℝ) (ht : 0 < t) : 0 ≤ P k t := by
  rw [P_formula]
  have := Real.sum_le_exp_of_nonneg ht.le k
  have he := Real.exp_pos (-t)
  have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith

theorem P_upper (k m : ℕ) (t s : ℝ) (ht : 0 < t) (hs : 1 ≤ s) (hk : m + 1 ≤ k) :
    P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  rw [P_formula]
  have h := tail_le k t s ht hs
  have he := Real.exp_pos (-t)
  have hs0 : 0 < s := by linarith
  have e1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (t * (s - 1)) = Real.exp (-t) * Real.exp (t * s) := by
    rw [← Real.exp_add]; ring_nf
  have hsk : s ^ (m + 1) ≤ s ^ k := pow_le_pow_right₀ hs hk
  calc 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      = Real.exp (-t) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
        rw [mul_sub, e1]
    _ ≤ Real.exp (-t) * (Real.exp (t * s) / s ^ k) := mul_le_mul_of_nonneg_left h he.le
    _ = Real.exp (t * (s - 1)) / s ^ k := by rw [e2, mul_div_assoc]
    _ ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsk

theorem P_lower (k m : ℕ) (t r : ℝ) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) (hk : k ≤ m) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ P k t := by
  rw [P_formula]
  have h := head_le m k t r ht hr hr1 hk
  have he := Real.exp_pos (-t)
  have e2 : Real.exp (t * (r - 1)) = Real.exp (-t) * Real.exp (t * r) := by
    rw [← Real.exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_left h he.le
  rw [e2, mul_div_assoc]
  linarith

theorem P_le_one (k : ℕ) (t : ℝ) (ht : 0 < t) : P k t ≤ 1 := by
  rw [P_formula]
  have : 0 ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have he := Real.exp_pos (-t)
  nlinarith


theorem part2 : S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  have hc : binomCut 2 1 1 = 3 ∧ binomCut 2 1 10 = 21 := by
    unfold binomCut
    rw [Finset.sum_filter, Finset.sum_filter]
    simp [Finset.sum_range_succ]
    norm_num
  have hS : ∀ a : ℝ, S 2 a 1 = 1 + 2 * a * (1 - Real.exp (-1)) + a ^ 2 * (1 - 2 * Real.exp (-1)) := by
    intro a
    unfold S
    simp only [P_formula, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring_nf
    try simp
  rw [hc.1, hc.2, hS, hS]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-1)
  constructor <;> nlinarith

theorem part3 (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)
    (fun k => (n.choose k : ℝ) * a ^ k * P k t)
  have hbin := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ m)
    (fun k => (n.choose k : ℝ) * a ^ k)
  have hpow : (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun k _ => by rw [one_pow, mul_one, mul_comm])
  have hcoef : ∀ k, 0 ≤ (n.choose k : ℝ) * a ^ k := fun k => by positivity
  unfold S binomCut
  constructor
  · rw [← hsplit, Finset.mul_sum]
    have hB : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
        (n.choose k : ℝ) * a ^ k * P k t :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hcoef k) (P_nonneg k t ht))
    have hA : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
        (1 - Real.exp (t * (r - 1)) / r ^ m) * ((n.choose k : ℝ) * a ^ k) ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
        (n.choose k : ℝ) * a ^ k * P k t := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := (Finset.mem_filter.1 hk).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (P_lower k m t r ht hr hr1 hkm) (hcoef k)
    linarith
  · rw [← hsplit, hpow, ← hbin, add_sub_cancel_left, Finset.mul_sum]
    have hA : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m),
        (n.choose k : ℝ) * a ^ k * P k t ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k := by
      apply Finset.sum_le_sum
      intro k _
      calc (n.choose k : ℝ) * a ^ k * P k t ≤ (n.choose k : ℝ) * a ^ k * 1 :=
            mul_le_mul_of_nonneg_left (P_le_one k t ht) (hcoef k)
        _ = _ := mul_one _
    have hB : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
        (n.choose k : ℝ) * a ^ k * P k t ≤
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m),
        Real.exp (t * (s - 1)) / s ^ (m + 1) * ((n.choose k : ℝ) * a ^ k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : m + 1 ≤ k := by have := (Finset.mem_filter.1 hk).2; omega
      calc (n.choose k : ℝ) * a ^ k * P k t
          ≤ (n.choose k : ℝ) * a ^ k * (Real.exp (t * (s - 1)) / s ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (P_upper k m t s ht hs hkm) (hcoef k)
        _ = _ := mul_comm _ _
    linarith

theorem X_main : (∀ (n : ℕ) (a t : ℝ), 0 < t →
      S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ))) ∧
    (S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1) ∧
    (∀ (n m : ℕ) (a t r s : ℝ), 0 ≤ a → 0 < t → 0 < r → r ≤ 1 → 1 ≤ s →
      (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a)) := by
  refine ⟨?_, part2, fun n m a t r s ha ht hr hr1 hs => part3 n m a t r s ha ht hr hr1 hs⟩
  intro n a t _
  unfold S
  simp only [P_formula]

end OMA.X_mo_149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := OMA.X_mo_149604.X_main
