import OMAStatements.S_oeis_a248054
import Mathlib

/-!
For a fixed positive multiplier `a` coprime to `n`, the candidates `m = a * p`
with `p` prime and coprime to `a` can be found among the divisors of the single
integer `a² σ(n²) + σ(a²)(n² - an + a²)`. Checking `a ≤ n` gives a finite scan
for each `n`. The residual questions cover odd and even inputs for which that
scan and the choices `m = 1` and `m = n` give no witness.
-/

namespace OMA.R_oeis_a248054_R1

open ArithmeticFunction

private theorem sigma_prime_square {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm]

/-- For a fixed multiplier, test the candidate denominator against a constant
    independent of the prime factor. -/
theorem fixed_multiplier {n a p : ℕ} (ha : Nat.Coprime a n)
    (hp : p.Prime) (hap : Nat.Coprime a p) :
    (n + a * p ∣ sigma 1 ((a * p) ^ 2) + sigma 1 (n ^ 2)) ↔
      ((n : ℤ) + a * p) ∣ (a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
        (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hap.pow 2 2), sigma_prime_square hp]
  have hcop : Nat.Coprime (n + a * p) (a ^ 2) :=
    ((Nat.coprime_add_mul_left_right a n p).2 ha).symm.pow_right 2
  rw [← hcop.dvd_mul_left, ← Int.natCast_dvd_natCast]
  push_cast
  have hdiff :
      (a : ℤ) ^ 2 * ((sigma 1 (a ^ 2) : ℤ) * ((p : ℤ) ^ 2 + p + 1) +
          (sigma 1 (n ^ 2) : ℤ)) =
        ((a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
          (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2)) +
        ((n : ℤ) + a * p) * ((sigma 1 (a ^ 2) : ℤ) * ((a : ℤ) * p + a - n)) := by
    ring
  rw [hdiff]
  exact dvd_add_left (dvd_mul_right _ _)

/-- Odd inputs left after the finite divisor search and the two elementary witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
  (¬ (n + 1) ∣ sigma 1 (n ^ 2) + 1) → (¬ n ∣ sigma 1 (n ^ 2)) →
  (∀ a p : ℕ, 0 < a → a ≤ n → Nat.Coprime a n → p.Prime → Nat.Coprime a p →
    ¬ (((n : ℤ) + a * p) ∣ (a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
      (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2))) →
  ∃ m : ℕ, 1 < m ∧ m ≠ n ∧ (n + m) ∣ sigma 1 (n ^ 2) + sigma 1 (m ^ 2)

/-- Even inputs left after the same search. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Even n →
  (¬ (n + 1) ∣ sigma 1 (n ^ 2) + 1) → (¬ n ∣ sigma 1 (n ^ 2)) →
  (∀ a p : ℕ, 0 < a → a ≤ n → Nat.Coprime a n → p.Prime → Nat.Coprime a p →
    ¬ (((n : ℤ) + a * p) ∣ (a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
      (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2))) →
  ∃ m : ℕ, 1 < m ∧ m ≠ n ∧ (n + m) ∣ sigma 1 (n ^ 2) + sigma 1 (m ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248054.main := by
  intro h1 h2 n hn
  by_cases hone : n + 1 ∣ sigma 1 (n ^ 2) + 1
  · refine ⟨1, by decide, ?_⟩
    simpa [sigma_one, add_comm] using hone
  by_cases hself : n ∣ sigma 1 (n ^ 2)
  · refine ⟨n, hn, ?_⟩
    simpa only [← two_mul] using Nat.mul_dvd_mul_left 2 hself
  by_cases hcert : ∃ a p : ℕ, 0 < a ∧ a ≤ n ∧ Nat.Coprime a n ∧ p.Prime ∧
      Nat.Coprime a p ∧ (((n : ℤ) + a * p) ∣ (a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
        (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2))
  · obtain ⟨a, p, ha, -, han, hp, hap, hd⟩ := hcert
    exact ⟨a * p, Nat.mul_pos ha hp.pos, by
      simpa only [Nat.add_comm n (a * p)] using (fixed_multiplier han hp hap).2 hd⟩
  have hfailed : ∀ a p : ℕ, 0 < a → a ≤ n → Nat.Coprime a n → p.Prime →
      Nat.Coprime a p →
        ¬ (((n : ℤ) + a * p) ∣ (a : ℤ) ^ 2 * (sigma 1 (n ^ 2) : ℤ) +
          (sigma 1 (a ^ 2) : ℤ) * ((n : ℤ) ^ 2 - a * n + (a : ℤ) ^ 2)) :=
    fun a p ha hal han hp hap hd => hcert ⟨a, p, ha, hal, han, hp, hap, hd⟩
  have hn' : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    subst n
    exact hself (one_dvd _)
  obtain ⟨m, hm, -, hd⟩ : ∃ m : ℕ, 1 < m ∧ m ≠ n ∧
      (n + m) ∣ sigma 1 (n ^ 2) + sigma 1 (m ^ 2) := by
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n hn' he hone hself hfailed
    · exact h1 n hn' ho hone hself hfailed
  refine ⟨m, by omega, ?_⟩
  simpa only [Nat.add_comm] using hd

end OMA.R_oeis_a248054_R1
