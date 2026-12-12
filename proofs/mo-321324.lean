import OMAStatements.S_mo_321324
import Mathlib

namespace OMA.Proof_mo_321324

/-- `x * x^(k) = x^(k+1) + k * x^(k)` for falling factorials, also when `x < k`. -/
theorem mul_descFactorial (x k : ℕ) :
    x * x.descFactorial k = x.descFactorial (k + 1) + k * x.descFactorial k := by
  rw [Nat.descFactorial_succ]
  rcases Nat.lt_or_ge x k with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]
    simp
  · rw [← Nat.add_mul, Nat.sub_add_cancel h]

/-- The expansion of powers in falling factorials: `x^m = ∑ S(m,k) x^(k)`. -/
theorem pow_eq_sum (x : ℕ) : ∀ m : ℕ,
    ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k * x.descFactorial k = x ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := pow_eq_sum x m
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
    simp only [Nat.stirlingSecond_succ_succ]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        (k + 1) * Nat.stirlingSecond m (k + 1) * x.descFactorial (k + 1) =
        ∑ k ∈ Finset.range (m + 1), k * Nat.stirlingSecond m k * x.descFactorial k := by
      have h := Finset.sum_range_succ' (fun k => k * Nat.stirlingSecond m k * x.descFactorial k) (m + 1)
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)] at h
      simp only [mul_zero, zero_mul, add_zero] at h
      rw [← h]
    have h2 : ∑ k ∈ Finset.range (m + 1),
        ((k + 1) * Nat.stirlingSecond m (k + 1) + Nat.stirlingSecond m k) * x.descFactorial (k + 1) =
        ∑ k ∈ Finset.range (m + 1), (k + 1) * Nat.stirlingSecond m (k + 1) * x.descFactorial (k + 1) +
        ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k * x.descFactorial (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1, pow_succ, ← ih, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show Nat.stirlingSecond m k * x.descFactorial k * x =
        Nat.stirlingSecond m k * (x * x.descFactorial k) by ring, mul_descFactorial]
    ring

end OMA.Proof_mo_321324

open OMA.Proof_mo_321324 in
theorem OMA.solution : type_of% @OMA.S_mo_321324.main := by
  intro n hn
  rw [← pow_eq_sum n n]
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  have h0 : ∑ k ∈ Finset.Icc 1 n, n.choose k * (k.factorial * Nat.stirlingSecond n k) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (k.factorial * Nat.stirlingSecond n k) := by
    refine Finset.sum_subset hsub fun k hk hk' => ?_
    have hk0 : k = 0 := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hk'
      omega
    subst hk0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp
  rw [h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  ring
