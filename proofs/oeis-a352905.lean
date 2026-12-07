import OMAStatements.S_oeis_a352905
import Mathlib

-- Credit: @ivillar
open Finset Complex OMA.S_oeis_a352905

private theorem power_expansion (m k : ℕ) :
    k ^ m = ∑ j ∈ range (m + 1), Nat.stirlingSecond m j * k.descFactorial j := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := Nat.stirlingSecond m
    let D := k.descFactorial
    have step j : D j * k = D (j+1) + j * D j := by
      dsimp [D]
      rw [← Nat.add_mul]
      by_cases h : k < j
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      · rw [Nat.sub_add_cancel (by omega)]
        ac_rfl
    have shift : ∑ j ∈ range (m+1), j * S j * D j =
        ∑ j ∈ range (m+1), (j+1) * S (j+1) * D (j+1) := by
      rw [sum_range_succ', sum_range_succ (fun j => (j+1) * S (j+1) * D (j+1))]
      simp [S, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_add_one m)]
    rw [pow_succ, ih, sum_mul, sum_range_succ' (fun j => Nat.stirlingSecond (m+1) j * D j)]
    change ∑ j ∈ range (m+1), S j * D j * k = _
    simp_rw [mul_assoc, step, mul_add]
    rw [sum_add_distrib]
    simp_rw [show ∀ j, S j * (j * D j) = j * S j * D j by intro j; ac_rfl]
    rw [shift, ← sum_add_distrib]
    simp [Nat.stirlingSecond_succ_succ, S, D, add_mul, add_comm]

-- Each falling factorial has the same exponential moment at 1.
private theorem desc_sum (j : ℕ) :
    HasSum (fun k : ℕ => (k.descFactorial j : ℂ) / k.factorial) (exp 1) := by
  have hz : ∑ k ∈ range j, (k.descFactorial j : ℂ) / k.factorial = 0 :=
    sum_eq_zero fun k hk => by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hk)]
  rw [← add_zero (exp 1), ← hz, ← hasSum_nat_add_iff]
  have ht (k : ℕ) : ((k+j).descFactorial j : ℂ) / (k+j).factorial = 1 / k.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left j k)
    rw [Nat.add_sub_cancel] at h
    apply (div_eq_div_iff (by exact_mod_cast (k+j).factorial_ne_zero)
      (by exact_mod_cast k.factorial_ne_zero)).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast h
  simpa [ht, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℂ)

private theorem bell_sum (m : ℕ) :
    HasSum (fun k : ℕ => (k : ℂ)^m / k.factorial) ((bell m : ℂ) * exp 1) := by
  unfold bell
  push_cast
  rw [sum_mul]
  apply (hasSum_sum (s := range (m+1)) (fun j _ =>
    (desc_sum j).mul_left (Nat.stirlingSecond m j : ℂ))).congr_fun
  intro k
  have h : (k : ℂ)^m = ∑ j ∈ range (m+1), (Nat.stirlingSecond m j : ℂ) * (k.descFactorial j : ℂ) := by exact_mod_cast power_expansion m k
  rw [h, sum_div]
  simp [mul_div_assoc]

private noncomputable def w (m : ℕ) : ℂ := I * ((-I)^m - I^m) / 2

private theorem w_even (t : ℕ) : w (2*t) = 0 := by simp [w, pow_mul]
private theorem w_odd (t : ℕ) : w (2*t+1) = (-1)^t := by
  unfold w
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, I_sq]
  linear_combination (-(-1 : ℂ)^t) * I_mul_I

private theorem odd_sum (F : ℕ → ℂ) (hF : ∀ t, F (2*t) = 0) (N : ℕ) :
    ∑ r ∈ range (2*N), F r = ∑ t ∈ range N, F (2*t+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, hF, add_zero, sum_range_succ]

private theorem weighted (n : ℕ) :
    ∑ r ∈ range (n+1), w r * (n.choose r : ℂ) * (bell (n-r) : ℂ) = (a n : ℂ) := by
  let N := (n-1)/2+1
  let F r := w r * (n.choose r : ℂ) * (bell (n-r) : ℂ)
  have hz {r} (hr : n < r) : F r = 0 := by simp [F, Nat.choose_eq_zero_of_lt hr]
  change ∑ r ∈ range (n+1), F r = _
  rw [sum_subset (s₂ := range (2*(N+1))) (range_mono (by dsimp [N]; omega))
    (fun r _ hr => hz (by simpa using hr)),
    odd_sum F (fun t => by simp [F, w_even]), sum_range_succ, hz (by dsimp [N]; omega), add_zero]
  simp [F, N, w_odd, a, Nat.sub_sub]

private theorem binomial_sum (n : ℕ) :
    HasSum (fun k : ℕ => (((k : ℂ)-I)^n - ((k : ℂ)+I)^n) / k.factorial)
      (∑ m ∈ range (n+1), ((-I)^m - I^m) * (n.choose m : ℂ) * ((bell (n-m) : ℂ) * exp 1)) := by
  apply (hasSum_sum (s := range (n+1)) (fun m _ =>
    (bell_sum (n-m)).mul_left (((-I)^m - I^m) * (n.choose m : ℂ)))).congr_fun
  intro k
  rw [sub_eq_neg_add (k : ℂ) I, add_comm (k : ℂ) I, add_pow, add_pow, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro m _
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a352905.main := by
  intro n
  rw [(binomial_sum n).tsum_eq, ← weighted, mul_sum, ofReal_exp, ofReal_one]
  apply sum_congr rfl
  intro m _
  unfold w
  field_simp
