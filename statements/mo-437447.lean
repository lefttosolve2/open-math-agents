import Mathlib

namespace OMA.S_mo_437447

private def weight (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private def f (n : ℕ) : ℕ := n - 2 ^ n.log2

/-- The exponent of the first power of two reached by repeatedly halving n. -/
private noncomputable def g (n : ℕ) : ℕ :=
  let t := sInf {t : ℕ | ∃ k : ℕ, n / 2 ^ t = 2 ^ k}
  (n / 2 ^ t).log2

/-- The number of halvings needed to reach an all-ones binary prefix, including zero. -/
private noncomputable def h (n : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ k : ℕ, n / 2 ^ t = 2 ^ k - 1}

private noncomputable def s (n : ℕ) : ℕ :=
  n + if 0 < h n then 2 ^ (h n - 1) else 0

private def partialPermutations (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * n.choose k ^ 2

/-- The recurrence determines the entries with positive column index. -/
private def satisfiesRecurrence (T : ℕ → ℕ → ℤ) : Prop :=
  T 0 1 = 1 ∧ T 0 2 = 1 ∧
  (∀ k : ℕ, 2 < k → T 0 k = 0) ∧ (∀ n : ℕ, 0 < n → T n 1 = 1) ∧
  ∀ n k : ℕ, 0 < n → 1 < k →
    T n k = ((weight (f n) : ℤ) + 2) * ((g n : ℤ) + 1) * T (f n) (k - 1) + T (s (f n)) k

/-- MathOverflow 437447. The sum of the prescribed recurrence entries
equals 2(n + 1) times the number of partial permutations of an n-set. -/
theorem main :
    (∃ T, satisfiesRecurrence T) ∧
    ∀ T, satisfiesRecurrence T → ∀ n : ℕ,
      (∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (weight k + 2), T k j) =
        2 * ((n : ℤ) + 1) * (partialPermutations n : ℤ) := by
  sorry

end OMA.S_mo_437447
