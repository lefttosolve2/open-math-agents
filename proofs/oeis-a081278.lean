import OMAStatements.S_oeis_a081278

open Finset OMA.S_oeis_a081278

private def zerothMoment (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * 2 ^ k

private def firstMoment (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * 2 ^ k * k

private def secondMoment (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * 2 ^ k * k * (k - 1)

private theorem zerothMoment_eq (n : ℕ) : zerothMoment n = 3 ^ n := by
  simpa [zerothMoment, mul_comm] using (add_pow (2 : ℕ) 1 n).symm

private theorem weighted_sum_succ (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ range (n + 2), (n + 1).choose k * 2 ^ k * k * f k) =
      2 * (n + 1) * ∑ k ∈ range (n + 1), n.choose k * 2 ^ k * f (k + 1) := by
  rw [sum_range_succ']
  simp only [mul_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  calc
    (n + 1).choose (k + 1) * 2 ^ (k + 1) * (k + 1) * f (k + 1) =
        ((n + 1).choose (k + 1) * (k + 1)) * (2 ^ k * 2) * f (k + 1) := by
          rw [pow_succ]
          ring
    _ = 2 * (n + 1) * (n.choose k * 2 ^ k * f (k + 1)) := by
          rw [← Nat.add_one_mul_choose_eq]
          ring

private theorem firstMoment_succ (n : ℕ) :
    firstMoment (n + 1) = 2 * (n + 1) * 3 ^ n := by
  have h : firstMoment (n + 1) = 2 * (n + 1) * zerothMoment n := by
    simpa only [firstMoment, zerothMoment, mul_one] using weighted_sum_succ n (fun _ => 1)
  rw [h, zerothMoment_eq]

private theorem secondMoment_succ (n : ℕ) :
    secondMoment (n + 1) = 2 * (n + 1) * firstMoment n := by
  simpa only [secondMoment, firstMoment, Nat.add_sub_cancel] using
    weighted_sum_succ n (fun k => k - 1)

private theorem four_dvd_numerator (k : ℕ) : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
  match k with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    refine ⟨2 ^ k * (k + 2 + 1) * (k + 2 + 4), ?_⟩
    rw [pow_add]
    ring

private theorem four_mul_a (n : ℕ) :
    4 * a n = secondMoment n + 6 * firstMoment n + 4 * zerothMoment n := by
  unfold a secondMoment firstMoment zerothMoment
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  calc
    4 * (n.choose k * (2 ^ k * (k + 1) * (k + 4) / 4)) =
        n.choose k * ((2 ^ k * (k + 1) * (k + 4) / 4) * 4) := by ring
    _ = _ := by
      rw [Nat.div_mul_cancel (four_dvd_numerator k)]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one]
        ring

theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  match n with
  | 0 => decide
  | 1 => decide
  | n + 2 =>
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * (9 * a (n + 2)) = 9 * (4 * a (n + 2)) := by ring
      _ = _ := by
        rw [four_mul_a, secondMoment_succ, firstMoment_succ, firstMoment_succ, zerothMoment_eq]
        rw [pow_add 3 n 2, pow_succ 3 n]
        ring
