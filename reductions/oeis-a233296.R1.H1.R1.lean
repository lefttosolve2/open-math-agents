import OMAReductions.R_oeis_a233296_R1

/-!
Use the third and fourth primes as fixed interior indices for the two
linear expressions in A233296.
-/

namespace OMA.R_oeis_a233296_R1_H1_R1

open OMA.S_oeis_a233296

private def covered (n b : ℕ) : Prop :=
  ∃ i : ℕ, 3 ≤ i ∧ i ≤ 4 ∧ i < n ∧ n % 2 = i % 2 ∧
    ((n - i) * prime i + b - 1).Prime

/-- Fixed prime indices give sieve witnesses. The third and fourth indices
each cover arbitrarily large arguments for both signs where the endpoint fails. -/
def H1 : Prop :=
  (∀ n b i : ℕ, 3 ≤ i → i < n → n % 2 = i % 2 →
    ((n - i) * prime i + b - 1).Prime →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t * prime (n - 2*t) + b - 1
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m) ∧
  (∀ B i b : ℕ, (i = 3 ∨ i = 4) → (b = 2 ∨ b = 0) →
    ∃ n : ℕ, B < n ∧ i < n ∧ n % 2 = i % 2 ∧
      ¬ ((n - 1) * 2 + b - 1).Prime ∧
      ((n - i) * prime i + b - 1).Prime)

/-- The residual case when the endpoint and both fixed indices fail. -/
def H2 : Prop :=
  ∀ n b : ℕ, (b = 2 ∧ 1 < n) ∨ (b = 0 ∧ 2 < n) →
    ¬ ((n - 1) * 2 + b - 1).Prime → ¬ covered n b →
    ∃ t : ℕ, 0 < t ∧ 2*t + 1 < n ∧
      let m := 2*t * prime (n - 2*t) + b - 1
      ∀ q : ℕ, q.Prime → q^2 ≤ m → ¬ q ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a233296_R1.H1 := by
  intro family residual n b hn he
  by_cases h : covered n b
  · obtain ⟨i, hi, _, hin, parity, hp⟩ := h
    exact family.1 n b i hi hin parity hp
  · exact residual n b hn he h

end OMA.R_oeis_a233296_R1_H1_R1
