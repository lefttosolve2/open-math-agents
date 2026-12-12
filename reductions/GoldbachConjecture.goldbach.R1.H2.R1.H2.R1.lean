import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1
import Mathlib

/-!
Reduction of `GoldbachConjecture.goldbach.R1.H2.R1.H2` (mod-6 wheel and Eratosthenes √-sieve
Goldbach representation for `n = 2 * m` with `5001 ≤ m`) by unconditionally discharging the
boundary case `m = 5001` via the explicit prime witness `2 * 5001 = 29 + 9973`, then splitting
`5002 ≤ m ≤ 10000` (`H1`) from `10001 ≤ m` (`H2`).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1

private lemma discharge_5001 :
    ∃ p : ℕ, 3 ≤ p ∧ p ≤ 5001 ∧
      (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * 5001 - p) 6 ∧
      (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
      (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * 5001 - p → ¬ r ∣ (2 * 5001 - p)) := by
  refine ⟨29, by omega, by omega, Or.inr (by decide), by decide, ?_, ?_⟩
  · intro r _ hr5 hr2
    have hle5 : r ≤ 5 := by nlinarith
    have hr_eq : r = 5 := by omega
    subst hr_eq
    decide
  · intro r _ hr5 hr2
    have hle99 : r ≤ 99 := by nlinarith
    have hchk : ∀ d ∈ Finset.Icc 5 99, ¬ d ∣ 9973 := by decide
    have hmem : r ∈ Finset.Icc 5 99 := Finset.mem_Icc.mpr ⟨hr5, hle99⟩
    exact hchk r hmem

/-- Medium range `5002 ≤ m ≤ 10000` (`10004 ≤ 2m ≤ 20000`) for the mod-6 wheel sieve Goldbach leaf. -/
def H1 : Prop :=
  ∀ m : ℕ, 5002 ≤ m → m ≤ 10000 → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * m - p) 6 ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

/-- Asymptotic range `10001 ≤ m` (`20002 ≤ 2m`) for the mod-6 wheel sieve Goldbach leaf. -/
def H2 : Prop :=
  ∀ m : ℕ, 10001 ≤ m → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * m - p) 6 ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

theorem main : H1 → H2 →
    OMA.R_GoldbachConjecture_goldbach_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm5001 : m = 5001
  · subst hm5001
    exact discharge_5001
  · by_cases hm10000 : m ≤ 10000
    · exact h1 m (by omega) hm10000
    · exact h2 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1
