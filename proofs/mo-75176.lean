import OMAStatements.S_mo_75176
import Mathlib

open OMA.S_mo_75176

lemma OMA.s3_75176 (m : ℕ) : ∑ k ∈ Finset.range (m+1), Nat.choose m k * 2^k = 3^m := by
  have := (add_pow (2:ℕ) 1 m).symm
  simpa [mul_comm] using this

theorem OMA.solution : type_of% @OMA.S_mo_75176.main := by
  intro m n _ _
  unfold hyper3F2
  calc (Finset.range (min m n + 1)).sum
        (fun k => Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k)
      ≤ ∑ k ∈ Finset.range (min m n + 1), (Nat.choose m k * 2^k) * (Nat.choose n k * 2^k) := by
        apply Finset.sum_le_sum; intro k _
        have h := Nat.centralBinom_le_four_pow k
        rw [Nat.centralBinom_eq_two_mul_choose] at h
        have : (4:ℕ)^k = 2^k*2^k := by rw [← mul_pow]; norm_num
        calc Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k
            ≤ Nat.choose m k * Nat.choose n k * (2^k*2^k) := by gcongr; omega
          _ = _ := by ring
    _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n+1), (Nat.choose m k * 2^k) * (Nat.choose n j * 2^j) := by
        calc _ ≤ ∑ k ∈ Finset.range (m + 1), (Nat.choose m k * 2^k) * (Nat.choose n k * 2^k) :=
              Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
          _ ≤ _ := by
              apply Finset.sum_le_sum; intro k hk
              by_cases hkn : k ≤ n
              · exact Finset.single_le_sum (f := fun j => (Nat.choose m k * 2^k) * (Nat.choose n j * 2^j))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
              · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    _ = 3^(m+n) := by rw [← Finset.sum_mul_sum, OMA.s3_75176, OMA.s3_75176, pow_add]
