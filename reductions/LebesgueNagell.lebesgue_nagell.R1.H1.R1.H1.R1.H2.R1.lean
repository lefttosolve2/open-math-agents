import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1
import Mathlib

/-!
# Step `LebesgueNagell…H1.R1.H1.R1.H2.R1`: split the two components of the conclusion

`H2` of that reduction: for `m ≥ 1` with `2m+1` prime, and integers `a, b`, the vanishing condition on the
alternating binomial sum

    Σ_j [ C(2m+1,2j) a^(2m+1-2j) b^(2j) + C(2m+1,2j+1) a^(2m-2j) b^(2j+1) ] · 2^j = 1

forces `a = 1 ∧ b = 0`.

The conclusion is a **conjunction** of two equations, so it splits into the two determinations:

* `H1` — `a = 1`;
* `H2` — `b = 0`.

Both are extracted from the *same* identity, which is what makes this a legitimate split rather than a
conjunction of unrelated claims: a proof that the identity pins `a` and a proof that it pins `b` are different
extractions (in the Lebesgue–Nagell setting one compares coefficients or sizes to get `a`, and separately to
get `b`), and `main` conjoins them. Neither half alone gives the full conclusion.
-/

-- Reduction LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1.R1.H2.R1 of step
-- LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1_H2_R1

/-- The determination of `a`. -/
def H1 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → (2 * m + 1).Prime → ∀ (a b : ℤ),
    ∑ j ∈ Finset.range (m + 1),
      (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) * 2 ^ j = 1 →
      a = 1

/-- The determination of `b`. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → (2 * m + 1).Prime → ∀ (a b : ℤ),
    ∑ j ∈ Finset.range (m + 1),
      (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) * 2 ^ j = 1 →
      b = 0

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hm hp a b hsum
  exact ⟨h1 m hm hp a b hsum, h2 m hm hp a b hsum⟩

end OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1_H2_R1
