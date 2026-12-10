import OMAReductions.R_oeis_a329478_R1_H3_R1_H2_R1

-- Step oeis-a329478.R1.H3.R1.H2.R1.H4: hypothesis H4 of reduction oeis-a329478.R1.H3.R1.H2.R1
-- Credit: @para1lel

open scoped BigOperators

namespace AperyRecurrence

private def term (n k : ℕ) : ℚ := (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)

private theorem term_zero {n k : ℕ} (h : n < k) : term n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

private theorem choose_row (n k : ℕ) :
    (n + 1 : ℚ) * (n.choose k : ℚ) = ((n : ℚ) + 1 - k) * ((n + 1).choose k : ℚ) := by
  by_cases h : k ≤ n + 1
  · have hc := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at hc
    simpa [mul_comm] using hc
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < k by omega)]

private theorem term_row (n k : ℕ) :
    term n k = ((n : ℚ) + 1 - k) ^ 2 / (((n : ℚ) + 1) * ((n : ℚ) + k + 1)) *
      term (n + 1) k := by
  have h₁ := choose_row n k
  have h₂ := choose_row (n + k) k
  push_cast at h₂
  rw [show n + k + 1 = n + 1 + k by omega] at h₂
  have h₂' : ((n : ℚ) + k + 1) * ((n + k).choose k : ℚ) =
      ((n : ℚ) + 1) * ((n + 1 + k).choose k : ℚ) := by
    convert h₂ using 1
    ring
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hnk : (n : ℚ) + k + 1 ≠ 0 := by positivity
  have h₁' : (n.choose k : ℚ) = (((n : ℚ) + 1 - k) * ((n + 1).choose k : ℚ)) /
      ((n : ℚ) + 1) := (eq_div_iff hn).2 (by simpa [mul_comm] using h₁)
  have h₂'' : ((n + k).choose k : ℚ) = ((n : ℚ) + 1) * ((n + 1 + k).choose k : ℚ) /
      ((n : ℚ) + k + 1) := (eq_div_iff hnk).2 (by simpa [mul_comm] using h₂')
  unfold term
  rw [h₁', h₂'']
  field_simp

private theorem term_column (n k : ℕ) (hk : k ≤ n) :
    ((k : ℚ) + 1) ^ 3 * term n (k + 1) = ((n : ℚ) - k) ^ 2 * ((n : ℚ) + k + 1) * term n k := by
  have h₁ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  have h₂ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_one_mul_choose_eq (n + k) k)
  push_cast [Nat.cast_sub hk] at h₁ h₂
  unfold term
  rw [show n + (k + 1) = n + k + 1 by omega]
  calc
    _ = ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) ^ 2 *
        (((n + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by ring
    _ = _ := by rw [h₁, ← h₂]; ring

private def polynomial (n k : ℚ) : ℚ := k ^ 2 + (6 * n - 5) * k - 11 * n ^ 2 + 7 * n

private def coefficient (n : ℚ) : ℚ := 11 * n ^ 2 - 11 * n + 3

-- This certificate turns each summand of the recurrence into a consecutive difference.
private def certificate (n k : ℕ) : ℚ :=
  polynomial n k * ((k : ℚ) ^ 3 * term n k) / ((n : ℚ) * (n + k) * (n + k - 1))

private theorem telescopes (n k : ℕ) (hk : k ≤ n + 2) :
    ((n : ℚ) + 2) ^ 2 * term (n + 2) k - coefficient ((n : ℚ) + 2) * term (n + 1) k -
      ((n : ℚ) + 1) ^ 2 * term n k = certificate (n + 2) (k + 1) - certificate (n + 2) k := by
  have hcol := term_column (n + 2) k hk
  push_cast at hcol
  unfold certificate coefficient
  push_cast
  rw [hcol, term_row n k, term_row (n + 1) k]
  push_cast
  rw [show ((n : ℚ) + 2 + ((k : ℚ) + 1) - 1) = n + 2 + k by ring,
      show ((n : ℚ) + 2 + ((k : ℚ) + 1)) = n + 2 + k + 1 by ring,
      show ((n : ℚ) + 2 + k - 1) = n + k + 1 by ring]
  unfold polynomial
  field_simp
  ring

private theorem sum_differences (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem cast_beta (n : ℕ) :
    (OMA.S_oeis_a329478.beta n : ℚ) = ∑ k ∈ Finset.range (n + 1), term n k := by
  simp only [OMA.S_oeis_a329478.beta, Int.cast_sum, Nat.cast_mul, Nat.cast_pow, term]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

private theorem recurrence (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * (OMA.S_oeis_a329478.beta (n + 2) : ℚ) =
      (11 * (n : ℚ) ^ 2 + 33 * n + 25) * (OMA.S_oeis_a329478.beta (n + 1) : ℚ) +
        ((n : ℚ) + 1) ^ 2 * (OMA.S_oeis_a329478.beta n : ℚ) := by
  have h := Finset.sum_congr rfl (fun k hk => telescopes n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  rw [sum_differences] at h
  simp only [certificate, term_zero (show n + 2 < n + 2 + 1 by omega), mul_zero, zero_div,
    Nat.cast_zero, zero_pow (show (3 : ℕ) ≠ 0 by decide), zero_mul, sub_zero, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  have h₁ : (∑ k ∈ Finset.range (n + 2 + 1), term (n + 1) k) =
      ∑ k ∈ Finset.range (n + 1 + 1), term (n + 1) k := by
    rw [Finset.sum_range_succ, term_zero (show n + 1 < n + 2 by omega), add_zero]
  have h₂ : (∑ k ∈ Finset.range (n + 2 + 1), term n k) =
      ∑ k ∈ Finset.range (n + 1), term n k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, term_zero (show n < n + 2 by omega),
      term_zero (show n < n + 1 by omega), add_zero, add_zero]
  rw [h₁, h₂] at h
  simp only [← cast_beta] at h
  unfold coefficient at h
  linear_combination h

end AperyRecurrence

theorem OMA.solution : OMA.R_oeis_a329478_R1_H3_R1_H2_R1.H4 := by
  intro n
  exact_mod_cast AperyRecurrence.recurrence n
