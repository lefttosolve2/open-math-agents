import OMAStatements.S_mo_187699
import Mathlib

/-!
# Proof of MO 187699: Divisor-partitions of a prime

The divisors of a prime `p` are `1` and `p` by `Nat.dvd_prime`. For `a + p * b = p` with `p ≥ 2`,
either `b = 0` (`a = p`) or `b = 1` (`a = 0`), since `b ≥ 2` gives `a + p * b ≥ 2 * p > p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  constructor
  · exact fun d hd => (Nat.dvd_prime hp).mp hd
  · intro a b
    constructor
    · intro h
      have hp2 : 2 ≤ p := hp.two_le
      rcases b with _ | _ | b
      · left; exact ⟨by omega, rfl⟩
      · right; exact ⟨by omega, rfl⟩
      · exfalso
        nlinarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
