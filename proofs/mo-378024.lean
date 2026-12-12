import OMAStatements.S_mo_378024
import Mathlib

-- Problem: mo-378024
-- Upstream: https://mathoverflow.net/questions/378024
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_378024

open OMA.S_mo_378024
open scoped BigOperators

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [binom, Nat.choose_succ_succ, ih]

private theorem fact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natFact, Nat.factorial_succ, ih]

private theorem prod_range (n : ℕ) (f : ℕ → ℕ) :
    natProd n f = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natProd]
  | succ n ih => rw [Finset.prod_range_succ, ← ih]; rfl

private theorem prod_asc (n a : ℕ) :
    natProd n (fun i => a + i + 1) = (a + 1).ascFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natProd, ih, Nat.ascFactorial_succ, Nat.mul_comm, add_right_comm]

private theorem weyl_symm (r s d : ℕ) : weylNum r s d = weylNum s r d := by
  simp only [weylNum, prod_range]
  rw [Finset.prod_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [add_right_comm d]

private theorem weyl_zero (r s : ℕ) : weylNum r s 0 = hookProd r s := by
  simp only [weylNum, hookProd, Nat.zero_add]

private theorem hook_pos (r s : ℕ) : 0 < hookProd r s := by
  simp only [hookProd, prod_range]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.succ_pos (i+j)

private theorem hook_symm (r s : ℕ) : hookProd r s = hookProd s r := by
  rw [← weyl_zero, ← weyl_zero]
  exact weyl_symm r s 0

private theorem dimension_symm (r s d : ℕ) : grassmannH0 r s d = grassmannH0 s r d := by
  unfold grassmannH0
  rw [weyl_symm, hook_symm]

private theorem dimension_zero (r s : ℕ) : grassmannH0 r s 0 = 1 := by
  unfold grassmannH0
  rw [weyl_zero, div_self (by exact_mod_cast (hook_pos r s).ne')]

private theorem weyl_shift (r s d : ℕ) :
    weylNum r s (d + 1) * (d + 1).ascFactorial r =
      weylNum r s d * (d + s + 1).ascFactorial r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [weylNum, prod_asc] at ih
    simp only [weylNum, natProd, prod_asc, Nat.ascFactorial_succ]
    have h := Nat.succ_ascFactorial (d + r + 1) s
    rw [show d + 1 + r = d + r + 1 by omega,
      show d + s + 1 + r = d + r + 1 + s by omega]
    calc
      _ = (natProd r (fun i => (d + 1 + i + 1).ascFactorial s) *
          (d + 1).ascFactorial r) *
          ((d + r + 1) * (d + r + 1).succ.ascFactorial s) := by simp only [Nat.succ_eq_add_one]; ac_rfl
      _ = (natProd r (fun i => (d + i + 1).ascFactorial s) *
          (d + s + 1).ascFactorial r) *
          ((d + r + 1 + s) * (d + r + 1).ascFactorial s) := by rw [ih, h]
      _ = _ := by ac_rfl

private def ratio (r s d : ℕ) : ℚ :=
  ((d + r + s).choose r : ℚ) / ((d + r).choose r : ℚ)

private theorem choose_pos_rat (d r : ℕ) : (0 : ℚ) < ((d + r).choose r : ℚ) := by
  exact_mod_cast Nat.choose_pos (show r ≤ d + r by omega)

private theorem ratio_zero (r s : ℕ) : ratio r s 0 = ((r + s).choose r : ℚ) := by
  simp [ratio]

private theorem dimension_step (r s d : ℕ) :
    grassmannH0 r s (d + 1) = grassmannH0 r s d * ratio r s d := by
  have h := weyl_shift r s d
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    add_right_comm d s r] at h
  have hc : (weylNum r s (d + 1) : ℚ) * ((d + r).choose r : ℚ) =
      (weylNum r s d : ℚ) * ((d + r + s).choose r : ℚ) := by
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) (by
      simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h) :
      weylNum r s (d + 1) * (d + r).choose r = weylNum r s d * (d + r + s).choose r)
  have hp : (hookProd r s : ℚ) ≠ 0 := by exact_mod_cast (hook_pos r s).ne'
  unfold grassmannH0 ratio
  field_simp [(choose_pos_rat d r).ne', hp]
  exact hc

private theorem dimension_one (r s : ℕ) :
    grassmannH0 r s 1 = (binom (r + s) r : ℚ) := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, dimension_step, dimension_zero, one_mul, ratio_zero, binom_eq]

private theorem hook_row (s : ℕ) : hookProd 1 s = s.factorial := by
  change 1 * natProd s (fun j => 0 + j + 1) = s.factorial
  rw [one_mul, prod_asc, Nat.zero_add, Nat.one_ascFactorial]

private theorem dimension_row (s d : ℕ) :
    grassmannH0 1 s d = (binom (s + d) d : ℚ) := by
  have hw : weylNum 1 s d = s.factorial * (d + s).choose s := by
    simp [weylNum, natProd, prod_asc, Nat.ascFactorial_eq_factorial_mul_choose]
  rw [grassmannH0, hook_row, hw, Nat.cast_mul, binom_eq, add_comm s d, ← Nat.choose_symm_add]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero s)

-- Vandermonde expands the degree-to-degree ratio by the number chosen from s.
private theorem ratio_sum (r s d : ℕ) :
    ratio r s d = 1 + ∑ j ∈ Finset.range r,
      (s.choose (j + 1) : ℚ) * (r.choose (j + 1) : ℚ) /
        ((d + (j + 1)).choose (j + 1) : ℚ) := by
  unfold ratio
  rw [add_comm (d + r) s, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
    div_self (choose_pos_rat d r).ne']
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j + 1 ≤ r := Finset.mem_range.mp hj
  have hn := Nat.choose_mul (n := d + r) (Nat.sub_le r (j + 1))
  rw [show d + r - (r - (j + 1)) = d + (j + 1) by omega,
    show r - (r - (j + 1)) = j + 1 by omega] at hn
  have he : ((d + r).choose r : ℚ) * (r.choose (r - (j + 1)) : ℚ) =
      ((d + r).choose (r - (j + 1)) : ℚ) * ((d + (j + 1)).choose (j + 1) : ℚ) :=
    by exact_mod_cast hn
  rw [Nat.choose_symm hjr] at he
  field_simp [(choose_pos_rat d r).ne', (choose_pos_rat d (j + 1)).ne']
  linear_combination ((s.choose (j + 1) : ℚ)) * he.symm

-- Each positive index contributes a denominator of at least d + 1.
private theorem ratio_le (r s d : ℕ) :
    ratio r s d ≤ 1 + (((r + s).choose r : ℚ) - 1) / ((d : ℚ) + 1) := by
  have h0 := ratio_sum r s 0
  rw [ratio_zero] at h0
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, div_one] at h0
  have hh : (((r + s).choose r : ℚ) - 1) =
      ∑ j ∈ Finset.range r, (s.choose (j + 1) : ℚ) * (r.choose (j + 1) : ℚ) := by
    linarith only [h0]
  rw [ratio_sum, hh, Finset.sum_div]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hc : d + 1 ≤ (d + (j+1)).choose (j+1) := by
    rw [← Nat.choose_symm_add]
    simpa only [Nat.choose_succ_self_right] using
      (Nat.choose_le_choose d (show d + 1 ≤ d + (j+1) by omega))
  exact_mod_cast hc

private theorem sharp_bound (r s d : ℕ) :
    grassmannH0 r s d ≤ (binom (binom (r + s) r + d - 1) d : ℚ) := by
  simp only [binom_eq]
  let M := (r + s).choose r
  change grassmannH0 r s d ≤ ((M + d - 1).choose d : ℚ)
  have hM : 0 < M := Nat.choose_pos (Nat.le_add_right r s)
  induction d with
  | zero => simp [dimension_zero]
  | succ d ih =>
    rw [dimension_step]
    have h := ratio_le r s d
    change ratio r s d ≤ 1 + ((M : ℚ) - 1) / ((d : ℚ) + 1) at h
    calc
      _ ≤ ((M + d - 1).choose d : ℚ) * (1 + ((M : ℚ) - 1) / ((d : ℚ) + 1)) :=
        mul_le_mul ih h (by unfold ratio; positivity) (by positivity)
      _ = _ := by
        have hn := Nat.add_one_mul_choose_eq (M + d - 1) d
        rw [show M + d - 1 + 1 = M + d by omega] at hn
        have hh : ((M : ℚ) + d) * ((M + d - 1).choose d : ℚ) =
            ((M + d).choose (d + 1) : ℚ) * ((d : ℚ) + 1) := by exact_mod_cast hn
        rw [show M + (d + 1) - 1 = M + d by omega]
        field_simp
        linarith only [hh]

private theorem catanese_one (n k : ℕ) :
    cataneseLambda n k 1 = binom (n + 1) (k + 1) - 1 := by
  simp [cataneseLambda, binom_eq]

private theorem choose_complement (n k : ℕ) (hk : k < n) :
    (n + 1).choose (k + 1) = (n + 1).choose (n - k) := by
  rw [← Nat.choose_symm (show k + 1 ≤ n + 1 by omega)]
  congr 1
  omega

private theorem plucker_bound (n k d : ℕ) (hk : k < n) :
    grassmannH0 (k + 1) (n - k) d ≤ (pluckerLambda n k d + 1 : ℚ) := by
  have he : k + 1 + (n - k) = n + 1 := by omega
  have h := sharp_bound (k + 1) (n - k) d
  rw [he, binom_eq, binom_eq, choose_complement n k hk] at h
  let M := (n + 1).choose (n - k)
  change grassmannH0 (k + 1) (n - k) d ≤ ((M + d - 1).choose d : ℚ) at h
  have hp : 0 < (M + d).choose d := Nat.choose_pos (by omega)
  have hl : pluckerLambda n k d + 1 = (M + d).choose d := by
    simp only [pluckerLambda, binom_eq]
    exact Nat.sub_add_cancel hp
  have hc : (pluckerLambda n k d : ℚ) + 1 = ((M + d).choose d : ℚ) := by
    exact_mod_cast hl
  rw [hc]
  exact h.trans (by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le (M + d) 1))

private theorem sharp_coincidence (n k : ℕ) (hk : k < n) :
    cataneseLambda n k 1 = sharpPluckerLambda n k 1 := by
  rw [catanese_one, sharpPluckerLambda]
  simp only [binom_eq, Nat.add_sub_cancel, Nat.choose_one_right, choose_complement n k hk]

private theorem degree_symm (r s : ℕ) : grassmannDeg r s = grassmannDeg s r := by
  unfold grassmannDeg
  rw [Nat.mul_comm, hook_symm]

private theorem degree_row (s : ℕ) : grassmannDeg 1 s = 1 := by
  rw [grassmannDeg, hook_row, Nat.one_mul, fact_eq,
    div_self (by exact_mod_cast Nat.factorial_ne_zero s)]

private theorem degree_two (s : ℕ) :
    grassmannDeg 2 s * (s + 1 : ℚ) = (binom (2 * s) s : ℚ) := by
  have hh : hookProd 2 s = s.factorial * ((s + 1) * s.factorial) := by
    change hookProd 1 s * natProd s (fun j => 1 + j + 1) = _
    rw [hook_row, prod_asc]
    congr 1
    have h := Nat.factorial_mul_ascFactorial 1 s
    simpa [add_comm 1 s, Nat.factorial_succ] using h
  have hn := Nat.add_choose_mul_factorial_mul_factorial s s
  rw [← two_mul] at hn
  have h : ((2 * s).choose s : ℚ) * (s.factorial : ℚ) * (s.factorial : ℚ) =
      ((2 * s).factorial : ℚ) := by exact_mod_cast hn
  rw [grassmannDeg, fact_eq, hh, binom_eq]
  push_cast
  field_simp [show (s.factorial : ℚ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero s]
  linear_combination h.symm

private theorem degree_two_le (s : ℕ) : grassmannDeg 2 s ≤ (4 ^ s : ℚ) := by
  have h : (binom (2 * s) s : ℚ) ≤ (4 ^ s : ℚ) := by
    rw [binom_eq]
    exact_mod_cast Nat.centralBinom_le_four_pow s
  rw [← degree_two] at h
  have hd : 0 ≤ grassmannDeg 2 s := by unfold grassmannDeg; positivity
  have hm : grassmannDeg 2 s * 1 ≤ grassmannDeg 2 s * ((s : ℚ) + 1) := by
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℚ) s]) hd
  simpa only [mul_one] using hm.trans h

private theorem degree_fact_le (r s : ℕ) : grassmannDeg r s ≤ (natFact (r * s) : ℚ) := by
  unfold grassmannDeg
  apply div_le_self (by positivity)
  exact_mod_cast (hook_pos r s : 1 ≤ hookProd r s)

private theorem fact_power_le (r s : ℕ) :
    (natFact (r * s) : ℚ) ≤ ((r * s) ^ (r * s) : ℚ) := by
  rw [fact_eq]
  exact_mod_cast Nat.factorial_le_pow (r * s)

private theorem central_lower (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  change 2 ^ m ≤ m.centralBinom
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ']
    apply (Nat.le_of_mul_le_mul_left · (Nat.succ_pos m))
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      _ ≤ (m + 1) * (2 * m.centralBinom) := by gcongr
      _ = (2 * (m + 1)) * m.centralBinom := by ring
      _ ≤ _ := by gcongr; omega

private theorem middle_lambda (m : ℕ) (hm : 1 ≤ m) :
    cataneseLambda (2 * m - 1) (m - 1) 1 = (2 * m).choose m - 1 := by
  rw [catanese_one, binom_eq, show 2 * m - 1 + 1 = 2 * m by omega, Nat.sub_add_cancel hm]

private theorem middle_exponent (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m - 1 ≤ cataneseLambda (2 * m - 1) (m - 1) 1 := by
  rw [middle_lambda m hm]
  exact Nat.sub_le_sub_right (central_lower m) 1

private theorem square_exponential (m : ℕ) : m ^ 2 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m <;> decide
    · rw [pow_succ' 3]
      have h := Nat.pow_le_pow_left (show 2 * (m + 1) ≤ 3 * m by omega) 2
      simp only [mul_pow] at h
      norm_num at h
      calc
        (m + 1) ^ 2 ≤ 3 * m ^ 2 := by omega
        _ ≤ _ := by gcongr

private theorem cube_exponential (m : ℕ) (hm : 10 ≤ m) : m ^ 3 + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := Nat.pow_le_pow_left (show 4 * (m + 1) ≤ 5 * m by omega) 3
    simp only [mul_pow] at h
    norm_num at h
    rw [pow_succ' 2]
    calc
      (m + 1) ^ 3 + 2 ≤ 2 * (m ^ 3 + 2) := by omega
      _ ≤ _ := by gcongr

private theorem separation (m : ℕ) (hm : 10 ≤ m) :
    grassmannDeg m m < (3 ^ cataneseLambda (2 * m - 1) (m - 1) 1 : ℚ) := by
  have hs : (m * m : ℚ) ≤ (3 : ℚ) ^ m := by
    exact_mod_cast (by simpa [pow_two] using square_exponential m : m * m ≤ 3 ^ m)
  have hc : m ^ 3 < 2 ^ m - 1 := by
    have := cube_exponential m hm
    omega
  calc
    grassmannDeg m m ≤ (natFact (m * m) : ℚ) := degree_fact_le m m
    _ ≤ ((m * m) ^ (m * m) : ℚ) := fact_power_le m m
    _ ≤ ((3 : ℚ) ^ m) ^ (m * m) := by gcongr
    _ = (3 : ℚ) ^ (m ^ 3) := by rw [← pow_mul]; ring_nf
    _ < (3 : ℚ) ^ (2 ^ m - 1) := pow_lt_pow_right₀ (by norm_num) hc
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (middle_exponent m (by omega))

end OMA.Aux_mo_378024

open OMA.Aux_mo_378024 in
theorem OMA.solution : type_of% @OMA.S_mo_378024.main := by
  refine ⟨⟨dimension_symm, dimension_zero, dimension_one, dimension_row, ?_, ?_⟩,
    ⟨fun r s d _ _ => sharp_bound r s d, plucker_bound,
      fun n k hk => ⟨catanese_one n k, sharp_coincidence n k hk⟩⟩,
    ⟨degree_symm, degree_row, ?_, degree_two, ?_⟩,
    ⟨degree_two_le, degree_fact_le, fact_power_le⟩,
    ⟨?_, ?_, separation⟩⟩
  · intro r d
    rw [dimension_symm, dimension_row]
  · norm_num [OMA.S_mo_378024.grassmannH0, OMA.S_mo_378024.weylNum,
      OMA.S_mo_378024.hookProd, OMA.S_mo_378024.natProd]
  · intro r
    rw [degree_symm, degree_row]
  · norm_num [OMA.S_mo_378024.grassmannDeg, OMA.S_mo_378024.hookProd,
      OMA.S_mo_378024.natProd, OMA.S_mo_378024.natFact]
  · intro m _
    simpa only [binom_eq] using central_lower m
  · intro m hm
    exact pow_le_pow_right₀ (by decide) (middle_exponent m hm)
