import OMAStatements.S_oeis_a387060

-- Reduction oeis-a387060.R1 of A387060: Numbers k such that 16 * 3^k + 1 is prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is that k = 3 is the only k with 16 * 3^k + 1 and 16 * 3^k - 1 both prime,
-- i.e. the only twin-prime centre of the form 2^4 * 3^k. The split is the witness/exclusion
-- seam: H2 is the finite half, that k = 3 really is such a k (433 and 431 are both prime),
-- and is proved here; H1 is the open half, that no other k is.

namespace OMA.R_oeis_a387060_R1

/-- The open half: no `k` other than 3 lies in both sequences. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≠ 3 → ¬ (_root_.OMA.S_oeis_a387060.A387060 k ∧ _root_.OMA.S_oeis_a387060.A385115 k)

/-- The finite half: `k = 3` does, i.e. 433 and 431 are both prime. -/
def H2 : Prop :=
  _root_.OMA.S_oeis_a387060.A387060 3 ∧ _root_.OMA.S_oeis_a387060.A385115 3

/-- H2 is a finite check. -/
lemma h2_true : H2 := by
  constructor
  · show Nat.Prime (16 * 3 ^ 3 + 1)
    norm_num
  · show Nat.Prime (16 * 3 ^ 3 - 1)
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387060.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hk
    by_contra hne
    exact h1 k hne hk
  · rintro rfl
    exact h2

end OMA.R_oeis_a387060_R1
