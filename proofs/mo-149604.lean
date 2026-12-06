import OMAStatements.S_mo_149604

/-!
# Proof of Binomial-Gamma Sum Bounds (`mo-149604`)

We prove all three parts of `OMA.S_mo_149604.main`:
1. Exact finite formula for `S n a t` using `P k t = 1 - exp (-t) * ∑_{j < k} t^j / j!`,
   verified by differentiating `-exp (-x) * ∑_{j ≤ k} x^j / j!` and applying the
   fundamental theorem of calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
2. Counterexamples to both cutoffs `t = 1, c = 1/2, n = 2` via `Real.exp_one_lt_d9`
   and `Real.exp_one_gt_d9`.
3. General Chernoff-style upper and lower bounds at every cutoff `m` via exponential power
   series comparison with parameters `r ∈ (0, 1]` and `s ∈ [1, ∞)`.
-/

namespace OMA.Proof_mo_149604

open scoped Interval
open OMA.S_mo_149604

private theorem P_eq (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := by
  cases k with
  | zero =>
    simp [P]
  | succ k =>
    let S₁ : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), x ^ j / (j.factorial : ℝ)
    let S₁' : ℝ → ℝ := fun x => ∑ j ∈ Finset.range k, x ^ j / (j.factorial : ℝ)
    let termD : ℕ → ℝ → ℝ := fun j x => if j = 0 then 0 else x ^ (j - 1) / ((j - 1).factorial : ℝ)
    have htermD : ∀ (j : ℕ) (x : ℝ),
        HasDerivAt (fun y : ℝ => y ^ j / (j.factorial : ℝ)) (termD j x) x := by
      intro j x
      cases j with
      | zero =>
        simpa [termD] using hasDerivAt_const x (1 : ℝ)
      | succ m =>
        have hd := (hasDerivAt_pow (m + 1) x).div_const (((m + 1).factorial : ℕ) : ℝ)
        refine hd.congr_deriv ?_
        dsimp only [termD]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    have hS₁ : ∀ x : ℝ, HasDerivAt S₁ (S₁' x) x := by
      intro x
      have hs := HasDerivAt.sum (u := Finset.range (k + 1))
        (A := fun j y => y ^ j / (j.factorial : ℝ))
        (A' := fun j => termD j x) (x := x) fun j _ => htermD j x
      have hsum : (∑ j ∈ Finset.range (k + 1), termD j x) = S₁' x := by
        rw [Finset.sum_range_succ']
        simp [termD, S₁']
      have hs2 : HasDerivAt S₁ (∑ j ∈ Finset.range (k + 1), termD j x) x :=
        hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [S₁])
      rwa [hsum] at hs2
    have hF : ∀ x : ℝ,
        HasDerivAt (fun y => -(Real.exp (-y) * S₁ y))
          (Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) x := by
      intro x
      have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have h1 := (hexp.mul (hS₁ x)).neg
      have h2 : HasDerivAt (fun y : ℝ => -(Real.exp (-y) * S₁ y))
          (-(-Real.exp (-x) * S₁ x + Real.exp (-x) * S₁' x)) x :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)
      refine h2.congr_deriv ?_
      have hdiff : S₁ x - S₁' x = x ^ k / (k.factorial : ℝ) := by
        simp [S₁, S₁', Finset.sum_range_succ]
      calc -(-Real.exp (-x) * S₁ x + Real.exp (-x) * S₁' x)
          = Real.exp (-x) * (S₁ x - S₁' x) := by ring
        _ = Real.exp (-x) * (x ^ k / (k.factorial : ℝ)) := by rw [hdiff]
    have hint : IntervalIntegrable
        (fun x : ℝ => Real.exp (-x) * (x ^ k / (k.factorial : ℝ)))
        MeasureTheory.volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact (Real.continuous_exp.comp continuous_neg).mul
        ((continuous_pow k).div_const _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) hint
    have hS₁0 : S₁ 0 = 1 := by
      simp [S₁, Finset.sum_range_succ']
    have hcalc : (∫ x in 0..t, Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) =
        1 - Real.exp (-t) * S₁ t := by
      rw [hftc, hS₁0]
      simp
      ring
    have hdiv : (∫ x in 0..t, Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) =
        (∫ x in 0..t, Real.exp (-x) * x ^ k) / (k.factorial : ℝ) := by
      simp_rw [← mul_div_assoc]
      exact intervalIntegral.integral_div (k.factorial : ℝ)
        (fun x => Real.exp (-x) * x ^ k)
    rw [P, Real.Gamma_nat_eq_factorial, ← hdiv, hcalc]

private theorem P_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P k t := by
  cases k with
  | zero =>
    simp [P]
  | succ k =>
    rw [P, Real.Gamma_nat_eq_factorial]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    refine intervalIntegral.integral_nonneg ht fun x hx => ?_
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 k)

private theorem P_le_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : P k t ≤ 1 := by
  rw [P_eq]
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
    Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg ht j) (Nat.cast_nonneg _)
  linarith [mul_nonneg (Real.exp_pos (-t)).le hsum]

private theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at hs
  refine hs.congr_fun fun n => ?_
  rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]

private theorem pow_le_pow_of_le_one_left {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {j m : ℕ} (hjm : j ≤ m) : r ^ m ≤ r ^ j := by
  calc r ^ m = r ^ (j + (m - j)) := by rw [Nat.add_sub_of_le hjm]
    _ = r ^ j * r ^ (m - j) := pow_add r j (m - j)
    _ ≤ r ^ j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 j)
    _ = r ^ j := mul_one _

private theorem pow_le_pow_of_one_le_left {s : ℝ} (hs1 : 1 ≤ s)
    {m k : ℕ} (hmk : m ≤ k) : s ^ m ≤ s ^ k := by
  have hs0 : 0 ≤ s := le_trans zero_le_one hs1
  calc s ^ m = s ^ m * 1 := (mul_one _).symm
    _ ≤ s ^ m * s ^ (k - m) := mul_le_mul_of_nonneg_left (one_le_pow₀ hs1) (pow_nonneg hs0 m)
    _ = s ^ (m + (k - m)) := (pow_add s m (k - m)).symm
    _ = s ^ k := by rw [Nat.add_sub_of_le hmk]

private theorem P_lower_bound {k m : ℕ} (hkm : k ≤ m) {t r : ℝ}
    (ht : 0 < t) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ P k t := by
  rw [P_eq]
  have hrm_pos : 0 < r ^ m := pow_pos hr0 m
  have hsum : ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (r * t) / r ^ m := by
    calc ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
        = ∑ j ∈ Finset.range k, (r ^ j / r ^ j) * (t ^ j / (j.factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [div_self (pow_ne_zero j hr0.ne'), one_mul]
      _ ≤ ∑ j ∈ Finset.range k, (r ^ j / r ^ m) * (t ^ j / (j.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := (Finset.mem_range.mp hj).le.trans hkm
          have hpow : r ^ m ≤ r ^ j := pow_le_pow_of_le_one_left hr0.le hr1 hjm
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg ht.le j) (Nat.cast_nonneg _))
          exact div_le_div_of_nonneg_left (pow_nonneg hr0.le j) hrm_pos hpow
      _ = (∑ j ∈ Finset.range k, (r * t) ^ j / (j.factorial : ℝ)) / r ^ m := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow]
          ring
      _ ≤ Real.exp (r * t) / r ^ m := by
          refine div_le_div_of_nonneg_right ?_ hrm_pos.le
          exact Real.sum_le_exp_of_nonneg (mul_nonneg hr0.le ht.le) k
  have hexp : Real.exp (t * (r - 1)) = Real.exp (-t) * Real.exp (r * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul : Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) ≤
      Real.exp (t * (r - 1)) / r ^ m := by
    rw [hexp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-t)).le
  linarith

private theorem P_upper_bound {k m : ℕ} (hmk : m + 1 ≤ k) {t s : ℝ}
    (ht : 0 < t) (hs1 : 1 ≤ s) :
    P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  rw [P_eq]
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsm_pos : 0 < s ^ (m + 1) := pow_pos hs0 (m + 1)
  have hsum_t := hasSum_pow_div_factorial t
  have hsum_st := hasSum_pow_div_factorial (s * t)
  have htail : Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) =
      ∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ) := by
    have hsplit := hsum_t.summable.sum_add_tsum_nat_add k
    rw [hsum_t.tsum_eq] at hsplit
    linarith
  have htail_st : Real.exp (s * t) =
      ∑ j ∈ Finset.range k, (s * t) ^ j / (j.factorial : ℝ) +
        ∑' j : ℕ, (s * t) ^ (j + k) / ((j + k).factorial : ℝ) := by
    simpa [hsum_st.tsum_eq] using (hsum_st.summable.sum_add_tsum_nat_add k).symm
  have hsumm_t : Summable (fun j : ℕ => t ^ (j + k) / ((j + k).factorial : ℝ)) :=
    (summable_nat_add_iff k).mpr hsum_t.summable
  have hsumm_st : Summable (fun j : ℕ => ((s * t) ^ (j + k) / ((j + k).factorial : ℝ)) / s ^ (m + 1)) :=
    ((summable_nat_add_iff k).mpr hsum_st.summable).div_const _
  have hle_tail : ∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ) ≤
      Real.exp (s * t) / s ^ (m + 1) := by
    calc ∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ)
        ≤ ∑' j : ℕ, ((s * t) ^ (j + k) / ((j + k).factorial : ℝ)) / s ^ (m + 1) := by
          refine hsumm_t.tsum_le_tsum (fun j => ?_) hsumm_st
          have hpow : s ^ (m + 1) ≤ s ^ (j + k) := pow_le_pow_of_one_le_left hs1 (by omega)
          have hnonneg : 0 ≤ t ^ (j + k) / ((j + k).factorial : ℝ) :=
            div_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg _)
          calc t ^ (j + k) / ((j + k).factorial : ℝ)
              = (s ^ (m + 1) / s ^ (m + 1)) * (t ^ (j + k) / ((j + k).factorial : ℝ)) := by
                rw [div_self hsm_pos.ne', one_mul]
            _ ≤ (s ^ (j + k) / s ^ (m + 1)) * (t ^ (j + k) / ((j + k).factorial : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ hnonneg
                exact div_le_div_of_nonneg_right hpow hsm_pos.le
            _ = ((s * t) ^ (j + k) / ((j + k).factorial : ℝ)) / s ^ (m + 1) := by
                rw [mul_pow]
                ring
      _ = (∑' j : ℕ, (s * t) ^ (j + k) / ((j + k).factorial : ℝ)) / s ^ (m + 1) := tsum_div_const
      _ ≤ Real.exp (s * t) / s ^ (m + 1) := by
          refine div_le_div_of_nonneg_right ?_ hsm_pos.le
          have hpre : 0 ≤ ∑ j ∈ Finset.range k, (s * t) ^ j / (j.factorial : ℝ) :=
            Finset.sum_nonneg fun j _ =>
              div_nonneg (pow_nonneg (mul_nonneg hs0.le ht.le) j) (Nat.cast_nonneg _)
          linarith
  have hexp : Real.exp (t * (s - 1)) = Real.exp (-t) * Real.exp (s * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc 1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)
      = Real.exp (-t) * (Real.exp t - ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ = Real.exp (-t) * ∑' j : ℕ, t ^ (j + k) / ((j + k).factorial : ℝ) := by rw [htail]
    _ ≤ Real.exp (-t) * (Real.exp (s * t) / s ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hle_tail (Real.exp_pos (-t)).le
    _ = Real.exp (t * (s - 1)) / s ^ (m + 1) := by rw [hexp, mul_div_assoc]

end OMA.Proof_mo_149604

open OMA.S_mo_149604 OMA.Proof_mo_149604 in
/-- Exact finite formula, counterexamples to naive cutoffs, and uniform tail bounds for `S`. -/
theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a t _
    simp only [S]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [P_eq]
  · have he1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hinv_hi : Real.exp (-1 : ℝ) < 1 / 2.7182818283 := by
      rw [he1, one_div]
      exact inv_strictAnti₀ (by norm_num) hgt
    have hinv_lo : 1 / 2.7182818286 < Real.exp (-1 : ℝ) := by
      rw [he1, one_div]
      exact inv_strictAnti₀ hpos hlt
    have hS2 : ∀ a : ℝ, S 2 a 1 =
        1 + 2 * a * (1 - Real.exp (-1)) + a ^ 2 * (1 - 2 * Real.exp (-1)) := by
      intro a
      have hc0 : (2 : ℕ).choose 0 = 1 := rfl
      have hc1 : (2 : ℕ).choose 1 = 2 := rfl
      have hc2 : (2 : ℕ).choose 2 = 1 := rfl
      have hf0 : (0 : ℕ).factorial = 1 := rfl
      have hf1 : (1 : ℕ).factorial = 1 := rfl
      simp only [S, P_eq, Finset.sum_range_succ, Finset.sum_range_zero,
        hc0, hc1, hc2, hf0, hf1]
      push_cast
      ring
    have hB2 : ∀ a : ℝ, binomCut 2 1 a = 1 + 2 * a := by
      intro a
      simp [binomCut, Finset.sum_filter, Finset.sum_range_succ]
    constructor
    · rw [hS2 1, hB2 1]
      linarith
    · rw [hS2 10, hB2 10]
      linarith
  · intro n m a t r s ha ht hr0 hr1 hs1
    let g : ℕ → ℝ := fun k => (n.choose k : ℝ) * a ^ k
    have hg : ∀ k : ℕ, 0 ≤ g k := fun k =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha k)
    have hsplit : S n a t =
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), g k * P k t) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), g k * P k t) := by
      simp only [S, g]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
        (fun k => k ≤ m) (fun k => g k * P k t)).symm
    have hsplit_g : (1 + a) ^ n = binomCut n m a +
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), g k := by
      have hpow : (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), g k := by
        rw [add_comm 1 a, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [g]
        ring
      rw [hpow, binomCut]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
        (fun k => k ≤ m) g).symm
    constructor
    · have htail_nn : 0 ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), g k * P k t :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hg k) (P_nonneg k ht.le)
      have hmain_lo : (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), g k * P k t := by
        rw [binomCut, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := (Finset.mem_filter.mp hk).2
        rw [mul_comm (1 - Real.exp (t * (r - 1)) / r ^ m) (g k)]
        exact mul_le_mul_of_nonneg_left (P_lower_bound hkm ht hr0 hr1) (hg k)
      linarith
    · have hhead_hi : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), g k * P k t ≤
          binomCut n m a := by
        rw [binomCut]
        refine Finset.sum_le_sum fun k _ => ?_
        calc g k * P k t ≤ g k * 1 := mul_le_mul_of_nonneg_left (P_le_one k ht.le) (hg k)
          _ = g k := mul_one _
      have htail_hi : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), g k * P k t ≤
          Real.exp (t * (s - 1)) / s ^ (m + 1) * ((1 + a) ^ n - binomCut n m a) := by
        have hdiff : (1 + a) ^ n - binomCut n m a =
            ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m), g k := by linarith
        rw [hdiff, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
        rw [mul_comm (Real.exp (t * (s - 1)) / s ^ (m + 1)) (g k)]
        exact mul_le_mul_of_nonneg_left (P_upper_bound hmk ht hs1) (hg k)
      linarith
