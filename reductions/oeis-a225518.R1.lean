import OMAStatements.S_oeis_a225518

/-!
# Reduction oeis-a225518.R1

In `m = p + 8q` the prime `p` lies in the class of `m` modulo 8, so the odd `m` split by their class modulo 4
(`p ≡ 1, 5` versus `p ≡ 3, 7 (mod 8)`), two independent problems.
-/

namespace OMA.R_oeis_a225518_R1

/-- Odd `m > 17`, `m ≠ 25, 49`, `m ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 17 < m → m % 4 = 1 → m ≠ 25 → m ≠ 49 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 8 * q

/-- Odd `m > 17`, `m ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 17 < m → m % 4 = 3 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 8 * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225518.main := by
  intro h1 h2 m hm ho h25 h49
  obtain ⟨t, rfl⟩ := ho
  rcases (by omega : (2 * t + 1) % 4 = 1 ∨ (2 * t + 1) % 4 = 3) with h | h
  · exact h1 _ hm h h25 h49
  · exact h2 _ hm h

end OMA.R_oeis_a225518_R1
