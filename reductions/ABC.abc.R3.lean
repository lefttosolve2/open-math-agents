import FormalConjectures.Wikipedia.ABC

-- Reduction ABC.abc.R3 of the abc Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Rational-Exponent & Radical-Multiplicativity Reduction of the *abc* Conjecture

Eliminates `Real.rpow`, `Pairwise Nat.Coprime` on `{a, b, c}`, and the redundant variable `c`
from `ABC.abc`:
1. `H1`: **Multiplicativity of `ABC.radical`, Coprimality Equivalence & Pure-`ℕ` Power Bridge** —
   (a) `Nat.Coprime m n → ABC.radical (m * n) = ABC.radical m * ABC.radical n` and
       `0 < n → 1 ≤ ABC.radical n ∧ ABC.radical n ≤ n`.
   (b) For `a + b = c`, `({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b`.
   (c) If `k ≥ 1`, `1 / (k : ℝ) ≤ ε`, and `{(a, b) | 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ (rad a * rad b * rad (a + b))^(k + 1) < (a + b)^k}`
       is finite, then the `ABC.abc` triple set for `ε` is finite.
2. `H2`: **Pure-`ℕ` *abc* Core** — for every `k ≥ 1`, only finitely many coprime positive pairs
   `(a, b)` satisfy `(ABC.radical a * ABC.radical b * ABC.radical (a + b)) ^ (k + 1) < (a + b) ^ k`.
-/

namespace OMA.R_ABC_abc_R3

/-- Multiplicativity & bounds on `ABC.radical`, coprimality equivalence for `a + b = c`, and
pure-`ℕ` rational-exponent finiteness bridge. -/
def H1 : Prop :=
  (∀ m n : ℕ, Nat.Coprime m n → ABC.radical (m * n) = ABC.radical m * ABC.radical n) ∧
  (∀ n : ℕ, 0 < n → 1 ≤ ABC.radical n ∧ ABC.radical n ≤ n) ∧
  (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → (({a, b, c} : Set ℕ).Pairwise Nat.Coprime ↔ Nat.Coprime a b)) ∧
  (∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 1 / (k : ℝ) ≤ ε →
    {(a, b) : ℕ × ℕ | 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (ABC.radical a * ABC.radical b * ABC.radical (a + b)) ^ (k + 1) < (a + b) ^ k}.Finite →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (ABC.radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite)

/-- Pure-`ℕ`, `Real.rpow`-free *abc* core with integer exponent `(k + 1) / k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    {(a, b) : ℕ × ℕ | 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (ABC.radical a * ABC.radical b * ABC.radical (a + b)) ^ (k + 1) < (a + b) ^ k}.Finite

theorem main : H1 → H2 → type_of% @ABC.abc := by
  rintro ⟨_, _, _, hbridge⟩ hcore ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hle : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
    push_cast
    exact le_of_lt hk
  exact hbridge (k + 1) ε (by omega) hle (hcore (k + 1) (by omega))

end OMA.R_ABC_abc_R3
