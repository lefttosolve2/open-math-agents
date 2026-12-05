import OMAStatements.S_mo_343200
import Mathlib

open OMA.S_mo_343200

theorem OMA.solution : type_of% @OMA.S_mo_343200.main := by
  intro A _ _ d r c u integral h hr hc hu hS
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℚ, a = fun j => integral (u * c ^ j) / j.factorial := ⟨_, rfl⟩
  have hS' : ∀ n : ℕ, (∑ k ∈ Finset.range (d+1), (-1 : ℚ)^k * h n k) =
      ∑ j ∈ Finset.range (d+1), (n : ℚ)^j * a j := by
    intro n
    rw [hS n, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ha]; ring
  have had : 0 < a d := by
    rw [ha]
    simp only [hu]
    have : (0:ℚ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    have : (0:ℚ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨B, hB⟩ : ∃ B : ℚ, B = ∑ j ∈ Finset.range d, |a j| := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B / a d)
  refine ⟨max N0 1, fun n hn => ?_⟩
  rw [hS']
  apply ne_of_gt
  have hn1 : (1:ℚ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hnN : (B / a d) < n := lt_of_lt_of_le hN0 (by exact_mod_cast le_of_max_le_left hn)
  rw [Finset.sum_range_succ]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simpa using had
  · have hlow : -(B * (n:ℚ)^(d-1)) ≤ ∑ j ∈ Finset.range d, (n:ℚ)^j * a j := by
      rw [hB, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ d - 1 := by simp at hj; omega
      have h1 : (n:ℚ)^j ≤ (n:ℚ)^(d-1) := pow_le_pow_right₀ hn1 hj'
      have h2 : -( |a j|) ≤ a j := neg_abs_le _
      have h3 : 0 ≤ (n:ℚ)^j := by positivity
      nlinarith [abs_nonneg (a j)]
    have hpow : (n:ℚ)^d = n * n^(d-1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 0 < (n:ℚ)^(d-1) := by positivity
    have hBn : B < n * a d := by rw [div_lt_iff₀ had] at hnN; linarith
    rw [hpow]
    nlinarith [mul_lt_mul_of_pos_left hBn hpos]
