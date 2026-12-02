import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R4
import Mathlib

/-! Every prime power `p ^ e ≡ 4 (mod 5)` gives `5 ∣ 1 + p ^ e`, so its term of the sum is at
least 1; and `2 ^ v ≡ 4 (mod 5)` when `v ≡ 2 (mod 4)`, so the `2`-part term is at least 1 then.
Summing these lower bounds and using the assumed conservation identity gives the count bound;
`1 ≤ v₅(n)` holds because `5 ∣ n` and `n > 0`. -/

namespace E1052R10H1

theorem five_le (m : ℕ) (h : m % 5 = 4) : 1 ≤ (1 + m).factorization 5 :=
  (Nat.prime_five.dvd_iff_one_le_factorization (by omega)).1 (by omega)

theorem two_pow_mod (v : ℕ) (hv : v % 4 = 2) : 2 ^ v % 5 = 4 := by
  rw [← Nat.div_add_mod v 4, hv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

end E1052R10H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H1 := by
  intro n hn _ h5 hcons
  have hpos : 0 < n := hn.2
  refine ⟨(Nat.prime_five.dvd_iff_one_le_factorization (by omega)).1 h5, ?_⟩
  rw [hcons]
  have hA : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with h
    · exact E1052R10H1.five_le _ (E1052R10H1.two_pow_mod _ h)
    · exact Nat.zero_le _
  have hB : (((n.primeFactors.erase 2).erase 5).filter
        (fun p => p ^ n.factorization p % 5 = 4)).card ≤
      ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro p _
    split_ifs with h
    · exact E1052R10H1.five_le _ h
    · exact Nat.zero_le _
  omega
