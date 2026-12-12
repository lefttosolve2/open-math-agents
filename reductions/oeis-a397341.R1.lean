import OMAStatements.S_oeis_a397341

/-!
# Reduction oeis-a397341.R1

Write `F‖p` for the decimal concatenation `F·10^len(p) + p`. Since `10 ≡ 1 (mod 3)`, `F‖p ≡ F + p (mod 3)`:
when `3 ∣ F` every prime `p > 3` gives a concatenation prime to 3, while for `3 ∤ F` the prime `p` must avoid
the class `-F (mod 3)`. So:

* `H1`: `3 ∣ F`;
* `H2`: `3 ∤ F`.
-/

namespace OMA.R_oeis_a397341_R1

/-- `3 ∣ F`. -/
def H1 : Prop :=
  ∀ F : ℕ, 1 ≤ F → 3 ∣ F → ∃ p : ℕ, p.Prime ∧ (F * 10 ^ (Nat.digits 10 p).length + p).Prime

/-- `3 ∤ F`. -/
def H2 : Prop :=
  ∀ F : ℕ, 1 ≤ F → ¬ 3 ∣ F → ∃ p : ℕ, p.Prime ∧ (F * 10 ^ (Nat.digits 10 p).length + p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397341.main := by
  intro h1 h2 F hF
  by_cases h : 3 ∣ F
  · exact h1 F hF h
  · exact h2 F hF h

end OMA.R_oeis_a397341_R1
