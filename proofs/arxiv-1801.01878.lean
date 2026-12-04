import OMAStatements.S_arxiv_1801_01878

open PowerSeries

namespace OMA.X_arxiv_1801_01878

theorem Ipow_mod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod m 4]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_pow_four]
  rw [this, one_zpow, one_mul]

theorem filt (m : ℤ) :
    (∑ k ∈ Finset.range 4, (Complex.I ^ m) ^ k) / 4 = if m % 4 = 0 then 1 else 0 := by
  rw [Ipow_mod]
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;>
    simp [Finset.sum_range_succ, pow_succ, Complex.I_mul_I]

theorem term (α : ℤ) (n k : ℕ) :
    Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n = (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
  rw [zpow_mul, zpow_natCast, ← pow_mul, mul_comm k n, pow_mul, ← zpow_natCast Complex.I n,
    div_mul_eq_mul_div, ← mul_pow, ← zpow_add₀ Complex.I_ne_zero]
  ring_nf

end OMA.X_arxiv_1801_01878

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range 4, algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
      (algebraMap ℂ R (Complex.I ^ k)) ^ n) =
      algebraMap ℂ R ((∑ k ∈ Finset.range 4, (Complex.I ^ ((n : ℤ) - α)) ^ k) / 4) := by
    rw [Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_mul, OMA.X_arxiv_1801_01878.term]
  rw [hsum, OMA.X_arxiv_1801_01878.filt]
  have hiff : ((n : ℤ) - α) % 4 = 0 ↔ (n : ℤ) ≡ α [ZMOD 4] := by
    rw [Int.ModEq]; omega
  by_cases h : (n : ℤ) ≡ α [ZMOD 4]
  · rw [if_pos (hiff.2 h), if_pos h, map_one, one_mul]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, map_zero, zero_mul]
