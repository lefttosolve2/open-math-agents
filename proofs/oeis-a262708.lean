import OMAStatements.S_oeis_a262708

/-!
# Proof of OEIS A262708

We prove that `a n + 1 = nthPrime n ∨ a n = nthPrime n ∨ a n = nthPrime n + 1` for all `n ≥ 4`
by unfolding `a` and splitting on the three residue branches modulo `5` (note that `p % 5 = 1` or
`p % 5 = 4` excludes `p = 0`, so `(p - 1) + 1 = p` holds in `ℕ`).
-/

namespace OMA.A262708Proof

open OMA.S_oeis_a262708

private theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    a n + 1 = nthPrime n ∨ a n = nthPrime n ∨ a n = nthPrime n + 1 := by
  intro n _
  unfold a
  split_ifs
  · left
    omega
  · right
    left
    rfl
  · right
    right
    rfl

end OMA.A262708Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a262708.main :=
  OMA.A262708Proof.main_proof
