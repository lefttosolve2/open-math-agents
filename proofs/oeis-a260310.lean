import OMAStatements.S_oeis_a260310

/-!
# Disproof of OEIS A260310 conjecture

We disprove the conjecture that whenever `(x, y)` is a balanced pair in OEIS A260310
with `x` composite, `6 ∣ x`.

The concrete counterexample is `(x, y) = (140140, 141601)`:
- `140140 = 2^2 * 5 * 7^2 * 11 * 13` is composite and not divisible by `6`,
  with `S 140140 = 38` and `T 140140 = 141638`.
- `141601` is prime, with `S 141601 = 141601` and `T 141601 = 1`.
- Thus `S 140140 + S 141601 = 141639 = T 140140 + T 141601`, `S 140140 ≠ S 141601`,
  and `S 141601 ≠ T 141601`, so `IsPair 140140 141601` holds.
-/

namespace OMA.S_oeis_a260310

private lemma prime_141601 : Nat.Prime 141601 := by
  norm_num

private lemma primeFactors_140140 : (140140 : ℕ).primeFactors = {2, 5, 7, 11, 13} := by
  have h : (140140 : ℕ) = 2 ^ 2 * 5 * 7 ^ 2 * 11 * 13 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num),
    Nat.primeFactors_pow 7 (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  decide

private lemma primeFactors_141601 : (141601 : ℕ).primeFactors = {141601} :=
  Nat.Prime.primeFactors prime_141601

private lemma S_140140 : S 140140 = 38 := by
  simp [S, primeFactors_140140]

private lemma T_140140 : T 140140 = 141638 := by
  simp [T, primeFactors_140140]

private lemma S_141601 : S 141601 = 141601 := by
  simp [S, primeFactors_141601]

private lemma T_141601 : T 141601 = 1 := by
  simp [T, primeFactors_141601]

private lemma isPair_counterexample : IsPair 140140 141601 := by
  rw [IsPair, S_140140, T_140140, S_141601, T_141601]
  norm_num

private lemma not_prime_140140 : ¬ Nat.Prime 140140 := by
  norm_num

theorem disproof : ¬ (∀ x y : ℕ, IsPair x y → 1 < x → ¬ Nat.Prime x → 6 ∣ x) := by
  intro h
  have h6 : 6 ∣ 140140 := h 140140 141601 isPair_counterexample (by norm_num) not_prime_140140
  omega

end OMA.S_oeis_a260310

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260310.main) :=
  OMA.S_oeis_a260310.disproof
