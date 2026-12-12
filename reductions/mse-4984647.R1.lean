import OMAStatements.S_mse_4984647

/-!
# Reduction mse-4984647.R1: the parity of `b` is forced by the parity of `a`

We want `b² + p = a³` with `p` prime, i.e. `b² < a³` and `a³ - b²` prime.

* If `a` is even, `p = 2` is impossible: `b` would be even, so `4 ∣ a³ - b² = 2`. Hence `p` is odd
  and `b` must be odd.
* If `a` is odd and `p` is odd, then `b` is even. The only other option is `p = 2`, as in
  `27 = 5² + 2`.

The steps record the normal form with the parity of `b` fixed. `main` converts back to the
statement:

* `H1`: `a` odd and not a square: an even `b` with `a³ - b²` prime;
* `H2`: `a` even and not a square: an odd `b` with `a³ - b²` prime.
-/

namespace OMA.R_mse_4984647_R1

/-- Odd non-square `a`: some even `b` with `b² < a³` and `a³ - b²` prime. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ IsSquare a → Odd a →
    ∃ b : ℕ, Even b ∧ b ^ 2 < a ^ 3 ∧ (a ^ 3 - b ^ 2).Prime

/-- Even non-square `a`: some odd `b` with `b² < a³` and `a³ - b²` prime. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ IsSquare a → Even a →
    ∃ b : ℕ, Odd b ∧ b ^ 2 < a ^ 3 ∧ (a ^ 3 - b ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_4984647.main := by
  intro h1 h2 a ha hs
  obtain ⟨b, hlt, hp⟩ : ∃ b : ℕ, b ^ 2 < a ^ 3 ∧ (a ^ 3 - b ^ 2).Prime := by
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨b, -, hlt, hp⟩ := h2 a ha hs he
      exact ⟨b, hlt, hp⟩
    · obtain ⟨b, -, hlt, hp⟩ := h1 a ha hs ho
      exact ⟨b, hlt, hp⟩
  exact ⟨b, a ^ 3 - b ^ 2, hp, Nat.add_sub_of_le hlt.le⟩

end OMA.R_mse_4984647_R1
