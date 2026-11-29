import OMAStatements.S_mo_266957

/-!
# Expected number of diagonal crossings of a lattice path: closed form

We prove the closed form for the expected number of diagonal crossings of a uniformly random
lattice path from `(0, 0)` to `(n, n)` (MathOverflow 266957).

## Proof overview

1. For `n = 1` and `n = 2`, the sum is empty and both sides vanish.
2. For `n ≥ 3`, multiplying by `n * C(2n, n) / 2` and re-indexing `k = n - 2 - r` reduces the
   identity to evaluating `∑ k ∈ Finset.range n, (n - k) * (n - k - 1) * C(2n, k)` minus the
   `k = 0` term `n * (n - 1)`.
3. Expanding `(n - k) * (n - k - 1) = n * (n - 1) - 2 * (n - 1) * k + k * (k - 1)` and using
   standard half-row binomial sums by symmetry of Pascal's triangle yields the closed form.
-/

namespace OMA.S_mo_266957_Proof

private lemma sum_choose_even_half (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (2 * m).choose k + (2 * m).choose m = 2 ^ (2 * m) := by
  have h := Nat.sum_range_choose (2 * m)
  rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ] at h
  have hsym : ∑ k ∈ Finset.range m, (2 * m).choose (m + 1 + k) =
      ∑ k ∈ Finset.range m, (2 * m).choose k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m := Finset.mem_range.mp hk
    rw [show m + 1 + (m - 1 - k) = 2 * m - k by omega, Nat.choose_symm (by omega)]
  linarith

private lemma sum_choose_odd_half (m : ℕ) :
    2 * ∑ k ∈ Finset.range (m + 1), (2 * m + 1).choose k = 2 ^ (2 * m + 1) := by
  have h := Nat.sum_range_choose (2 * m + 1)
  rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add] at h
  have hsym : ∑ k ∈ Finset.range (m + 1), (2 * m + 1).choose (m + 1 + k) =
      ∑ k ∈ Finset.range (m + 1), (2 * m + 1).choose k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < m + 1 := Finset.mem_range.mp hk
    rw [show m + 1 + (m + 1 - 1 - k) = 2 * m + 1 - k by omega, Nat.choose_symm (by omega)]
  linarith

private lemma choose_two_mul_eq (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ]
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, hsym]
  omega

private lemma sum_choose_weighted_zero (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, ((2 * n).choose k : ℚ)) =
      2 * (4 : ℚ) ^ (n - 1) - ((2 * n - 1).choose (n - 1) : ℚ) := by
  have h1 := sum_choose_even_half n
  have h2 := choose_two_mul_eq n hn
  have hpow : (2 : ℚ) ^ (2 * n) = 4 * (4 : ℚ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have h1q : (2 : ℚ) * ∑ k ∈ Finset.range n, ((2 * n).choose k : ℚ) + ((2 * n).choose n : ℚ) =
      (2 : ℚ) ^ (2 * n) := by
    exact_mod_cast h1
  have h2q : ((2 * n).choose n : ℚ) = 2 * ((2 * n - 1).choose (n - 1) : ℚ) := by
    exact_mod_cast h2
  linarith

private lemma sum_choose_weighted_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, (k : ℚ) * ((2 * n).choose k : ℚ)) =
      2 * (n : ℚ) * ((4 : ℚ) ^ (n - 1) - ((2 * n - 1).choose (n - 1) : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  have hstep : ∀ k ∈ Finset.range m,
      ((k + 1 : ℕ) : ℚ) * ((2 * (m + 1)).choose (k + 1) : ℚ) =
        2 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 1).choose k : ℚ) := by
    intro k _
    have hnat : (2 * m + 1 + 1) * (2 * m + 1).choose k =
        (2 * m + 1 + 1).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (2 * m + 1) k
    have hnat' : (k + 1) * (2 * (m + 1)).choose (k + 1) =
        2 * (m + 1) * (2 * m + 1).choose k := by
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [this]; linarith
    exact_mod_cast hnat'
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hodd := sum_choose_odd_half m
  rw [Finset.sum_range_succ] at hodd
  have hpow : (2 : ℚ) ^ (2 * m + 1) = 2 * (4 : ℚ) ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have hoddq : (2 : ℚ) * ((∑ k ∈ Finset.range m, ((2 * m + 1).choose k : ℚ)) +
      ((2 * m + 1).choose m : ℚ)) = (2 : ℚ) ^ (2 * m + 1) := by
    exact_mod_cast hodd
  have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2m]
  have hsum : ∑ k ∈ Finset.range m, ((2 * m + 1).choose k : ℚ) =
      (4 : ℚ) ^ m - ((2 * m + 1).choose m : ℚ) := by linarith
  rw [hsum]

private lemma sum_choose_weighted_two (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range n, (k : ℚ) * ((k : ℚ) - 1) * ((2 * n).choose k : ℚ)) =
      (n : ℚ) * (2 * (n : ℚ) - 1) * (4 : ℚ) ^ (n - 1) -
        (n : ℚ) * (3 * (n : ℚ) - 2) * ((2 * n - 1).choose (n - 1) : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, zero_mul, sub_self, mul_zero, add_zero]
  have hstep : ∀ k ∈ Finset.range m,
      ((k + 1 + 1 : ℕ) : ℚ) * (((k + 1 + 1 : ℕ) : ℚ) - 1) *
          ((2 * (m + 2)).choose (k + 1 + 1) : ℚ) =
        2 * ((m + 2 : ℕ) : ℚ) * (2 * ((m + 2 : ℕ) : ℚ) - 1) *
          ((2 * (m + 1)).choose k : ℚ) := by
    intro k _
    have h1 := Nat.add_one_mul_choose_eq (2 * m + 3) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq (2 * m + 2) k
    have hnat : (k + 2) * (k + 1) * (2 * (m + 2)).choose (k + 2) =
        2 * (m + 2) * (2 * m + 3) * (2 * (m + 1)).choose k := by
      have heq1 : 2 * (m + 2) = 2 * m + 3 + 1 := by omega
      have heq2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq1, heq2]
      calc (k + 2) * (k + 1) * (2 * m + 3 + 1).choose (k + 2)
          = (k + 1) * ((2 * m + 3 + 1).choose (k + 1 + 1) * (k + 1 + 1)) := by ring
        _ = (k + 1) * ((2 * m + 3 + 1) * (2 * m + 3).choose (k + 1)) := by rw [← h1]
        _ = (2 * m + 3 + 1) * ((2 * m + 2 + 1).choose (k + 1) * (k + 1)) := by ring
        _ = (2 * m + 3 + 1) * ((2 * m + 2 + 1) * (2 * m + 2).choose k) := by rw [← h2]
        _ = (2 * m + 3 + 1) * (2 * m + 3) * (2 * m + 2).choose k := by ring
    have hq : ((k + 2 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) * ((2 * (m + 2)).choose (k + 2) : ℚ) =
        2 * ((m + 2 : ℕ) : ℚ) * ((2 * m + 3 : ℕ) : ℚ) * ((2 * (m + 1)).choose k : ℚ) := by
      exact_mod_cast hnat
    have hcast1 : ((k + 1 + 1 : ℕ) : ℚ) - 1 = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    have hcast2 : 2 * ((m + 2 : ℕ) : ℚ) - 1 = ((2 * m + 3 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast1, hcast2]
    exact hq
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have heven := sum_choose_even_half (m + 1)
  rw [Finset.sum_range_succ] at heven
  have hpow : (2 : ℚ) ^ (2 * (m + 1)) = (4 : ℚ) ^ (m + 1) := by
    rw [pow_mul]; norm_num
  have hevenq : (2 : ℚ) * ((∑ k ∈ Finset.range m, ((2 * (m + 1)).choose k : ℚ)) +
      ((2 * (m + 1)).choose m : ℚ)) + ((2 * (m + 1)).choose (m + 1) : ℚ) =
      (4 : ℚ) ^ (m + 1) := by
    rw [← hpow]; exact_mod_cast heven
  have hc1 : (2 * m + 3) * (2 * (m + 1)).choose m = (m + 1) * (2 * m + 3).choose (m + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * m + 2) m
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this]; linarith
  have hc2 : (2 * m + 3) * (2 * (m + 1)).choose (m + 1) =
      (m + 2) * (2 * m + 3).choose (m + 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
    have hsym : (2 * m + 3).choose (m + 2) = (2 * m + 3).choose (m + 1) := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 3)]
      congr 1; omega
    have : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [this, ← hsym]; linarith
  have hc1q : ((2 * m + 3 : ℕ) : ℚ) * ((2 * (m + 1)).choose m : ℚ) =
      ((m + 1 : ℕ) : ℚ) * ((2 * m + 3).choose (m + 1) : ℚ) := by exact_mod_cast hc1
  have hc2q : ((2 * m + 3 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) =
      ((m + 2 : ℕ) : ℚ) * ((2 * m + 3).choose (m + 1) : ℚ) := by exact_mod_cast hc2
  rw [show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) - 1 = 2 * m + 3 by omega]
  have h2m3 : ((2 * m + 3 : ℕ) : ℚ) = 2 * ((m + 2 : ℕ) : ℚ) - 1 := by push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) - 1 := by push_cast; ring
  rw [h2m3] at hc1q hc2q
  rw [hm1] at hc1q
  have hcomb : (2 * ((m + 2 : ℕ) : ℚ) - 1) * (2 * ∑ k ∈ Finset.range m, ((2 * (m + 1)).choose k : ℚ)) =
      (2 * ((m + 2 : ℕ) : ℚ) - 1) * (4 : ℚ) ^ (m + 1) -
        (3 * ((m + 2 : ℕ) : ℚ) - 2) * ((2 * m + 3).choose (m + 1) : ℚ) := by
    linear_combination (2 * ((m + 2 : ℕ) : ℚ) - 1) * hevenq - 2 * hc1q - hc2q
  linear_combination ((m + 2 : ℕ) : ℚ) * hcomb

private lemma sum_weighted_binomial (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range n, ((n : ℚ) - k) * ((n : ℚ) - k - 1) * ((2 * n).choose k : ℚ)) =
      (n : ℚ) * ((4 : ℚ) ^ (n - 1) - ((2 * n - 1).choose (n - 1) : ℚ)) := by
  have hexp : ∀ k ∈ Finset.range n,
      ((n : ℚ) - k) * ((n : ℚ) - k - 1) * ((2 * n).choose k : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) * ((2 * n).choose k : ℚ) -
          2 * ((n : ℚ) - 1) * ((k : ℚ) * ((2 * n).choose k : ℚ)) +
            (k : ℚ) * ((k : ℚ) - 1) * ((2 * n).choose k : ℚ) := by
    intro k _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_choose_weighted_zero n (by omega), sum_choose_weighted_one n (by omega),
    sum_choose_weighted_two n hn]
  ring

private lemma factorial_ratio_eq_choose (n r : ℕ) (hr : r < n - 2) :
    (n : ℚ) * ((2 * n).choose n : ℚ) *
      ((n.factorial : ℚ) * ((n - 1).factorial : ℚ) /
        (((n + r + 2).factorial : ℚ) * ((n - r - 2).factorial : ℚ))) =
      ((2 * n).choose (n - r - 2) : ℚ) := by
  have h1 : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [show 2 * n - n = n by omega] using Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  have h2 : (2 * n).choose (n - r - 2) * (n - r - 2).factorial * (n + r + 2).factorial =
      (2 * n).factorial := by
    simpa [show 2 * n - (n - r - 2) = n + r + 2 by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : n - r - 2 ≤ 2 * n)
  have h3 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hpos1 : ((n + r + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos2 : ((n - r - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_div_assoc', div_eq_iff (mul_ne_zero hpos1 hpos2)]
  have hnat : n * (2 * n).choose n * (n.factorial * (n - 1).factorial) =
      (2 * n).choose (n - r - 2) * ((n + r + 2).factorial * (n - r - 2).factorial) := by
    calc n * (2 * n).choose n * (n.factorial * (n - 1).factorial)
        = (2 * n).choose n * n.factorial * (n * (n - 1).factorial) := by ring
      _ = (2 * n).choose n * n.factorial * n.factorial := by rw [h3]
      _ = (2 * n).factorial := h1
      _ = (2 * n).choose (n - r - 2) * (n - r - 2).factorial * (n + r + 2).factorial := h2.symm
      _ = (2 * n).choose (n - r - 2) * ((n + r + 2).factorial * (n - r - 2).factorial) := by ring
  exact_mod_cast hnat

end OMA.S_mo_266957_Proof

open OMA.S_mo_266957_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_266957.main := by
  intro n hn
  by_cases h3 : n ≤ 2
  · interval_cases n <;> norm_num
  · have h3' : 3 ≤ n := by omega
    have hcpos : ((2 * n).choose n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hnpos : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hcpos]
    apply mul_left_cancel₀ hnpos
    have hlhs : (n : ℚ) *
        (2 * (n.factorial : ℚ) * ((n - 1).factorial : ℚ) *
          (∑ r ∈ Finset.range (n - 2),
            ((r : ℚ) + 2) * ((r : ℚ) + 1) /
              (((n + r + 2).factorial : ℚ) * ((n - r - 2).factorial : ℚ))) *
          ((2 * n).choose n : ℚ)) =
        2 * ∑ r ∈ Finset.range (n - 2),
          ((r : ℚ) + 2) * ((r : ℚ) + 1) * ((2 * n).choose (n - r - 2) : ℚ) := by
      have hpull : (n : ℚ) *
          (2 * (n.factorial : ℚ) * ((n - 1).factorial : ℚ) *
            (∑ r ∈ Finset.range (n - 2),
              ((r : ℚ) + 2) * ((r : ℚ) + 1) /
                (((n + r + 2).factorial : ℚ) * ((n - r - 2).factorial : ℚ))) *
            ((2 * n).choose n : ℚ)) =
          2 * ((n : ℚ) * ((2 * n).choose n : ℚ) * (n.factorial : ℚ) * ((n - 1).factorial : ℚ) *
            ∑ r ∈ Finset.range (n - 2),
              ((r : ℚ) + 2) * ((r : ℚ) + 1) /
                (((n + r + 2).factorial : ℚ) * ((n - r - 2).factorial : ℚ))) := by
        ring
      rw [hpull, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← factorial_ratio_eq_choose n r (Finset.mem_range.mp hr)]
      ring
    rw [hlhs]
    have hreindex :
        (∑ r ∈ Finset.range (n - 2),
          ((r : ℚ) + 2) * ((r : ℚ) + 1) * ((2 * n).choose (n - r - 2) : ℚ)) =
        (∑ k ∈ Finset.range n, ((n : ℚ) - k) * ((n : ℚ) - k - 1) * ((2 * n).choose k : ℚ)) -
          (n : ℚ) * ((n : ℚ) - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      rw [show m + 2 - 2 = m by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hlast : (((m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ)) *
          (((m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) - 1) *
          ((2 * (m + 2)).choose (m + 1) : ℚ) = 0 := by
        push_cast; ring
      rw [hlast, add_zero, add_sub_cancel_right]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < m := Finset.mem_range.mp hk
      have hidx : m + 2 - (m - 1 - k) - 2 = k + 1 := by omega
      rw [hidx]
      have hcast : ((m - 1 - k : ℕ) : ℚ) = (m : ℚ) - 1 - (k : ℚ) := by
        have h1 : m - 1 - k + (k + 1) = m := by omega
        have h1q : ((m - 1 - k : ℕ) : ℚ) + ((k + 1 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast h1
        push_cast at h1q ⊢; linarith
      rw [hcast]
      push_cast
      ring
    rw [hreindex, sum_weighted_binomial n (by omega)]
    ring
