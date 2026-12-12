import OMAStatements.S_mo_153426

/-!
# Reduction mo-153426.R1: ratios in `(1, 2)` and ratios above `2`

Let `r = a / b` with `gcd(a, b) = 1` and `1 < b < a`. The ratio is never an integer. In particular
`a ≠ 2b`, since `b ∣ a` would force `b = 1`; `main` proves this. So `r` lies in `(1, 2)` or in `(2, ∞)`.
These are the two regimes in which `⌊r^n⌋` behaves differently. For `r < 2`, consecutive values grow
by less than a factor of two, so the sequence is dense on a logarithmic scale. For `r > 2`,
the sequence is sparse, like Mills-type sequences. The two cases are separate steps:

* `H1`: `b < a < 2b`;
* `H2`: `2b < a`.
-/

namespace OMA.R_mo_153426_R1

/-- Ratios `a / b ∈ (1, 2)`. -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 < b → Nat.Coprime a b → b < a → a < 2 * b →
    {n : ℕ | (⌊((a : ℚ) / b) ^ n⌋₊).Prime}.Infinite

/-- Ratios `a / b > 2`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 1 < b → Nat.Coprime a b → 2 * b < a →
    {n : ℕ | (⌊((a : ℚ) / b) ^ n⌋₊).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_153426.main := by
  intro h1 h2 a b hb hc hba
  have hne : a ≠ 2 * b := by
    intro h
    have hdvd : b ∣ a := ⟨2, by omega⟩
    have := hc.symm.eq_one_of_dvd hdvd
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact h1 a b hb hc hba h
  · exact h2 a b hb hc h

end OMA.R_mo_153426_R1
