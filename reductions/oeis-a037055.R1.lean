import OMAStatements.S_oeis_a037055
import Mathlib

/-! # Reduction oeis-a037055.R1 - two "least prime" sets: common least + uniqueness

The conjecture: for `n > 1`, the least prime with exactly `n` digits `1`
(OEIS A037055) coincides with the least prime having some digit exactly `n`
times (OEIS A084673) - stated as `IsLeast S₁ p ↔ IsLeast S₂ p` for every `p`.
Since a least element of a set of naturals is unique, each side of the
equivalence forces `p` to be the least element of its set; the claim is pinned
on one common element. Split:

* `H1` : some `m` is simultaneously the least prime with `n` digits `1` and
  the least prime with some digit `n` times - the full content of the
  conjecture, now attached to a single number.
* `H2` : a least element of a set of naturals is unique - provable: each
  minimality clause forbids strict inequality in both directions. -/

namespace OMA.R_oeis_a037055_R1

/-- The two sets of the statement share their least element. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ m : ℕ,
    IsLeast {q : ℕ | Nat.Prime q ∧ OMA.S_oeis_a037055.hasNDigits1 n q} m ∧
      IsLeast {q : ℕ | Nat.Prime q ∧ OMA.S_oeis_a037055.hasSomeDigitNTimes n q} m

/-- The least element of a set of naturals is unique. -/
def H2 : Prop :=
  ∀ (s : Set ℕ) (a b : ℕ), IsLeast s a → IsLeast s b → a = b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037055.main := by
  intro h1 h2 n p hn
  obtain ⟨m, hmA, hmB⟩ := h1 n hn
  constructor
  · intro hp
    rw [h2 _ p m hp hmA]
    exact hmB
  · intro hp
    rw [h2 _ p m hp hmB]
    exact hmA

end OMA.R_oeis_a037055_R1
