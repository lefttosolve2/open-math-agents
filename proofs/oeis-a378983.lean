import OMAStatements.S_oeis_a378983
import Mathlib

/-!
Disproof of the conjecture in OEIS A378983 ("A202274 gives all terms of A028982 that occur
in this sequence") at k = 970225 = 985^2 = 5^2 * 197^2, which is a(8022) in the entry's
b-file.

* 970225 is a square, so it is in A028982.
* A003961(970225) = 7^2 * 199^2 = 1940449 = 2 * 970225 - 1, so the divisor
  A003961(k) - 2k is -1 and k is in A378983 (as for k = 25 in the entry's example).
* sigma(970225) = sigma(25) * sigma(38809) = 31 * 39007 = 1209217, and 1209217 + 1 lies
  strictly between 2^20 and 2^21, so 970225 is not in A202274.
-/

namespace OMA.A378983Disproof

open OMA.S_oeis_a378983 ArithmeticFunction

theorem nextPrime_eq {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (hmin : ∀ r, p < r → r < q → ¬ r.Prime) : nextPrime p = q := by
  unfold nextPrime
  apply le_antisymm (Nat.sInf_le (show q ∈ {q : ℕ | p < q ∧ q.Prime} from ⟨hpq, hq⟩))
  apply le_csInf ⟨q, show q ∈ {q : ℕ | p < q ∧ q.Prime} from ⟨hpq, hq⟩⟩
  rintro r ⟨h1, h2⟩
  by_contra h
  exact hmin r h1 (by omega) h2

theorem np5 : nextPrime 5 = 7 :=
  nextPrime_eq (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r; norm_num)

theorem np197 : nextPrime 197 = 199 :=
  nextPrime_eq (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r; norm_num)

theorem hA : A003961 970225 = 1940449 := by
  have hp : Nat.primeFactorsList 970225 = [5, 5, 197, 197] := by decide +kernel
  simp only [A003961, hp, List.map, np5, np197, List.prod_cons, List.prod_nil]
  norm_num

theorem in028982 : InA028982 970225 := ⟨by norm_num, Or.inl ⟨985, by norm_num⟩⟩

theorem in378983 : InA378983 970225 := by
  refine ⟨by norm_num, ?_⟩
  rw [hA, show ((1940449 : ℕ) : ℤ) - 2 * ((970225 : ℕ) : ℤ) = -1 by norm_num]
  exact neg_dvd.2 (one_dvd _)

theorem hsigma : sigma 1 970225 = 1209217 := by
  have h1 := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    (show Nat.Coprime 25 38809 by decide +kernel)
  rw [show (25 : ℕ) * 38809 = 970225 by norm_num] at h1
  have h2 : sigma 1 25 = 31 := by decide +kernel
  have h3 : sigma 1 38809 = 39007 := by
    rw [show (38809 : ℕ) = 197 ^ 2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]
    simp [Finset.sum_range_succ]
  rw [h1, h2, h3]
  norm_num

theorem not202274 : ¬ InA202274 970225 := by
  rintro ⟨-, m, hm⟩
  rw [hsigma] at hm
  rcases Nat.lt_or_ge m 21 with h | h
  · have : 2 ^ m ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ 21 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
    omega

end OMA.A378983Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378983.main) := by
  intro h
  exact OMA.A378983Disproof.not202274
    ((h 970225).1 ⟨OMA.A378983Disproof.in028982, OMA.A378983Disproof.in378983⟩)
