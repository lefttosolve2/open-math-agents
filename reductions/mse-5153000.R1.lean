import OMAStatements.S_mse_5153000

/-!
# Reduction mse-5153000.R1: the problem in units of 6, split modulo 5

A twin middle `m > 348` has `m - 1`, `m + 1` prime and larger than 5, so `m = 6 t` with `t ≥ 59`,
and `5 ∤ 6 t ± 1` rules out `t ≡ 1, 4 (mod 5)`. These local facts are proved in `main`. What is left
is the canonical form of the question: if `6 t ± 1` are twin primes (`t ≥ 59`), there is `0 < s < t`
with `6 (t - s) ± 1` and `6 (t + s) ± 1` twin primes (then `d = 6 s` works for `m = 6 t`).
It is split by the two surviving behaviours modulo 5:

* `H1`: `t ≡ 0 (mod 5)` (`m ≡ 0 (mod 30)`);
* `H2`: `t ≡ 2, 3 (mod 5)` (`m ≡ 12, 18 (mod 30)`).
-/

namespace OMA.R_mse_5153000_R1

/-- `t ≡ 0 (mod 5)`: the twin pair `6t ± 1` is the midpoint of two twin pairs `6(t ∓ s) ± 1`. -/
def H1 : Prop :=
  ∀ t : ℕ, 59 ≤ t → t % 5 = 0 → (6 * t - 1).Prime → (6 * t + 1).Prime →
    ∃ s : ℕ, 0 < s ∧ s < t ∧ (6 * (t - s) - 1).Prime ∧ (6 * (t - s) + 1).Prime ∧
      (6 * (t + s) - 1).Prime ∧ (6 * (t + s) + 1).Prime

/-- `t ≡ 2, 3 (mod 5)`: the twin pair `6t ± 1` is the midpoint of two twin pairs `6(t ∓ s) ± 1`. -/
def H2 : Prop :=
  ∀ t : ℕ, 59 ≤ t → (t % 5 = 2 ∨ t % 5 = 3) → (6 * t - 1).Prime → (6 * t + 1).Prime →
    ∃ s : ℕ, 0 < s ∧ s < t ∧ (6 * (t - s) - 1).Prime ∧ (6 * (t - s) + 1).Prime ∧
      (6 * (t + s) - 1).Prime ∧ (6 * (t + s) + 1).Prime

/-- A prime has no divisor strictly between 1 and itself. -/
private theorem no_mid_dvd {p q : ℕ} (hp : p.Prime) (hq : q ∣ p) (h1 : 1 < q) (h2 : q < p) :
    False := by
  rcases hp.eq_one_or_self_of_dvd q hq with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_5153000.main := by
  intro h1 h2 m hm ⟨p1, p2⟩
  have a2 : ¬ 2 ∣ m - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have a3 : ¬ 3 ∣ m - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have b3 : ¬ 3 ∣ m + 1 := fun h => no_mid_dvd p2 h (by norm_num) (by omega)
  have a5 : ¬ 5 ∣ m - 1 := fun h => no_mid_dvd p1 h (by norm_num) (by omega)
  have b5 : ¬ 5 ∣ m + 1 := fun h => no_mid_dvd p2 h (by norm_num) (by omega)
  have d2 : 2 ∣ m := by omega
  have d3 : 3 ∣ m := by
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
    · omega
    · exact absurd (by omega : 3 ∣ m - 1) a3
    · exact absurd (by omega : 3 ∣ m + 1) b3
  obtain ⟨t, rfl⟩ : 6 ∣ m := by omega
  have ht : 59 ≤ t := by omega
  have hcases : t % 5 = 0 ∨ t % 5 = 2 ∨ t % 5 = 3 := by
    rcases (by omega : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4) with
      h | h | h | h | h
    · exact Or.inl h
    · exact absurd (by omega : 5 ∣ 6 * t - 1) a5
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (by omega : 5 ∣ 6 * t + 1) b5
  obtain ⟨s, hs, hst, q1, q2, q3, q4⟩ :
      ∃ s : ℕ, 0 < s ∧ s < t ∧ (6 * (t - s) - 1).Prime ∧ (6 * (t - s) + 1).Prime ∧
        (6 * (t + s) - 1).Prime ∧ (6 * (t + s) + 1).Prime := by
    rcases hcases with h | h | h
    · exact h1 t ht h p1 p2
    · exact h2 t ht (Or.inl h) p1 p2
    · exact h2 t ht (Or.inr h) p1 p2
  refine ⟨6 * s, by omega, by omega, ?_, ?_⟩
  · rw [show 6 * t - 6 * s = 6 * (t - s) by omega]
    exact ⟨q1, q2⟩
  · rw [show 6 * t + 6 * s = 6 * (t + s) by ring]
    exact ⟨q3, q4⟩

end OMA.R_mse_5153000_R1
