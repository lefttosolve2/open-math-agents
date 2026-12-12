import OMAStatements.S_oeis_a195352

/-!
# Reduction oeis-a195352.R1: Lemoine's conjecture by residue modulo 4

`7 = 2·2 + 3` is settled here. For odd `m ≥ 9`, the residue of `m` modulo 4 fixes which residue classes of
`2p + q` can work (for odd `p`, `2p ≡ 2 (mod 4)`, so `q ≡ m - 2 (mod 4)`), so the two classes are separate:

* `H1`: odd `m > 5` with `m ≡ 1 (mod 4)`;
* `H2`: `m ≥ 9` with `m ≡ 3 (mod 4)`.
-/

namespace OMA.R_oeis_a195352_R1

/-- `m ≡ 1 (mod 4)`, `m > 5`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m % 4 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

/-- `m ≡ 3 (mod 4)`, `m ≥ 9`. -/
def H2 : Prop :=
  ∀ m : ℕ, 9 ≤ m → m % 4 = 3 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195352.main := by
  intro h1 h2 m ho h5
  obtain ⟨t, rfl⟩ := ho
  rcases (by omega : (2 * t + 1) % 4 = 1 ∨ 2 * t + 1 = 7 ∨ (9 ≤ 2 * t + 1 ∧ (2 * t + 1) % 4 = 3)) with
    h | h | ⟨h9, h3⟩
  · exact h1 _ h5 h
  · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by omega⟩
  · exact h2 _ h9 h3

end OMA.R_oeis_a195352_R1
