import OMAStatements.S_oeis_a214305
import Mathlib

/-!
Disproof of the conjunction of the three conjectures of OEIS A214305, by refuting the second
one (the representation conjecture), with the counterexample given in the entry by
Eiver Rodriguez (Sep 22 2026): p1 = 23377 = 97 * 241 and p2 = 34945 = 5 * 29 * 241 are both
Poulet numbers, p1 has two prime factors, its biggest prime factor d = 241 divides p2, but
(p2 - d) / (p1 - d) = 34704 / 23136 = 3/2 is not an integer.
-/

namespace OMA.A214305Disproof

open OMA.S_oeis_a214305

theorem poulet1 : IsPoulet 23377 := by
  refine ⟨by norm_num, ?_, by decide +kernel⟩
  rw [show (23377 : ℕ) = 97 * 241 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem poulet2 : IsPoulet 34945 := by
  refine ⟨by norm_num, ?_, by decide +kernel⟩
  rw [show (34945 : ℕ) = 5 * 6989 by norm_num]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

theorem omega1 : bigOmega 23377 = 2 := by
  unfold bigOmega
  rw [show (23377 : ℕ) = 97 * 241 by norm_num,
    (Nat.perm_primeFactorsList_mul (by norm_num) (by norm_num)).length_eq,
    Nat.primeFactorsList_prime (by norm_num), Nat.primeFactorsList_prime (by norm_num)]
  rfl

theorem gpf1 : gpf 23377 = 241 := by
  unfold gpf
  rw [show (23377 : ℕ) = 97 * 241 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

end OMA.A214305Disproof

open OMA.S_oeis_a214305 OMA.A214305Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214305.main) := by
  intro h
  obtain ⟨n, -, hn⟩ := h.2.1 23377 34945 poulet1 omega1 poulet2 (by norm_num)
    (by rw [gpf1]; norm_num)
  rw [gpf1] at hn
  omega
