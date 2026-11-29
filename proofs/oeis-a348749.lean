import OMAStatements.S_oeis_a348749
import Mathlib

namespace OMA.S_oeis_a348749

theorem shift_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : shift (a * b) = shift a * shift b := by
  unfold shift
  rw [((Nat.perm_primeFactorsList_mul ha hb).map _).prod_eq, List.map_append, List.prod_append]

theorem sigma_ne_zero (k : ℕ) (hk : k ≠ 0) : ArithmeticFunction.sigma 1 k ≠ 0 := by
  rw [ArithmeticFunction.sigma_one_apply]
  have : k ∈ k.divisors := Nat.mem_divisors_self k hk
  have h : k ≤ ∑ d ∈ k.divisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) this
  omega

end OMA.S_oeis_a348749

open OMA.S_oeis_a348749 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348749.main := by
  constructor
  · rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    refine ⟨by rw [Nat.mul_mod, ha1, hb1], ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab,
      shift_mul a b ha0 hb0, shift_mul _ _ (sigma_ne_zero a ha0) (sigma_ne_zero b hb0)]
    exact Nat.mul_lt_mul'' ha2 hb2
  · intro hL p hp hp2 hq
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨by rw [pow_two, Nat.mul_mod, hodd], ?_⟩
    have hs : ArithmeticFunction.sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      simp [Finset.sum_range_succ]
      ring
    have h1 : shift (p ^ 2) = prevPrime p ^ 2 := by
      unfold shift
      rw [hp.primeFactorsList_pow 2]
      simp [List.replicate, if_neg (show p ≠ 2 by omega)]
      ring
    have h2 : shift (p ^ 2 + p + 1) = prevPrime (p ^ 2 + p + 1) := by
      unfold shift
      rw [Nat.primeFactorsList_prime hq]
      have : p ^ 2 + p + 1 ≠ 2 := by nlinarith
      simp [this]
    rw [hs, h1, h2]
    obtain ⟨r, hr, hr1, hr2⟩ := hL (p - 1) (by omega)
    have hle : prevPrime p ≤ p - 1 := Nat.findGreatest_le _
    have e : p - 1 + 1 = p := by omega
    rw [e] at hr2
    have hge : r ≤ prevPrime (p ^ 2 + p + 1) := Nat.le_findGreatest (by omega) hr
    calc prevPrime p ^ 2 ≤ (p - 1) ^ 2 := Nat.pow_le_pow_left hle 2
      _ < r := hr1
      _ ≤ _ := hge
