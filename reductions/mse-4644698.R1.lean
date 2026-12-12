import OMAStatements.S_mse_4644698

/-!
# Reduction mse-4644698.R1: the problem in units of 6, split modulo 5

A twin prime average `x > 6` has `x - 1`, `x + 1` prime and larger than 5, so `x` is divisible by 2
and by 3: `x = 6 t` with `t ≥ 2`. Moreover `5 ∤ 6 t ± 1`, which rules out `t ≡ 1, 4 (mod 5)`.
These local facts are proved in `main`. What is left is the canonical form of the question: if
`6 t ± 1` are twin primes, then `t = i + j` with `i, j ≥ 1` and `6 i ± 1`, `6 j ± 1` twin primes
(then `x = 6 i + 6 j` with both summands twin prime averages smaller than `x`).
It is split by the two surviving behaviours modulo 5:

* `H1`: `t ≡ 0 (mod 5)` (`x ≡ 0 (mod 30)`);
* `H2`: `t ≡ 2, 3 (mod 5)` (`x ≡ 12, 18 (mod 30)`).
-/

namespace OMA.R_mse_4644698_R1

/-- `t ≡ 0 (mod 5)`: a twin pair `6t ± 1` splits `t` as a sum of two indices of twin pairs. -/
def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t → t % 5 = 0 → (6 * t - 1).Prime → (6 * t + 1).Prime →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = t ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
      (6 * j - 1).Prime ∧ (6 * j + 1).Prime

/-- `t ≡ 2, 3 (mod 5)`: a twin pair `6t ± 1` splits `t` as a sum of two indices of twin pairs. -/
def H2 : Prop :=
  ∀ t : ℕ, 2 ≤ t → (t % 5 = 2 ∨ t % 5 = 3) → (6 * t - 1).Prime → (6 * t + 1).Prime →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = t ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
      (6 * j - 1).Prime ∧ (6 * j + 1).Prime

/-- A prime has no divisor strictly between 1 and itself. -/
private theorem no_mid_dvd {p q : ℕ} (hp : p.Prime) (hq : q ∣ p) (h1 : 1 < q) (h2 : q < p) :
    False := by
  rcases hp.eq_one_or_self_of_dvd q hq with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_4644698.main := by
  intro h1 h2 x hx ⟨p1, p2⟩
  have a2 : ¬ 2 ∣ x - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have a3 : ¬ 3 ∣ x - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have b3 : ¬ 3 ∣ x + 1 := fun h => no_mid_dvd p2 h (by norm_num) (by omega)
  have a5 : ¬ 5 ∣ x - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have b5 : ¬ 5 ∣ x + 1 := fun h => no_mid_dvd p2 h (by norm_num) (by omega)
  have d2 : 2 ∣ x := by omega
  have d3 : 3 ∣ x := by
    rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
    · omega
    · exact absurd (by omega : 3 ∣ x - 1) a3
    · exact absurd (by omega : 3 ∣ x + 1) b3
  obtain ⟨t, rfl⟩ : 6 ∣ x := by omega
  have ht : 2 ≤ t := by omega
  have hcases : t % 5 = 0 ∨ t % 5 = 2 ∨ t % 5 = 3 := by
    rcases (by omega : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4) with
      h | h | h | h | h
    · exact Or.inl h
    · exact absurd (by omega : 5 ∣ 6 * t - 1) a5
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (by omega : 5 ∣ 6 * t + 1) b5
  obtain ⟨i, j, hi, hj, hij, q1, q2, q3, q4⟩ :
      ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = t ∧ (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
    rcases hcases with h | h | h
    · exact h1 t ht h p1 p2
    · exact h2 t ht (Or.inl h) p1 p2
    · exact h2 t ht (Or.inr h) p1 p2
  exact ⟨6 * i, 6 * j, ⟨q1, q2⟩, ⟨q3, q4⟩, by omega, by omega, by omega⟩

end OMA.R_mse_4644698_R1
