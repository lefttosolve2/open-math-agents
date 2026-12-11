import OMAStatements.S_oeis_a240708

/-!
# oeis-a240708.R2: the finite range proved, tail split by parity

The range `3 <= n <= 300` is proved outright: a table gives a witness `p`
such that `p` and `2 n - p` both lie in A240699, and one kernel computation
checks the whole table.  The remaining tail `n > 300` is split into its
even and odd halves.
-/

-- Credit: @hafidh561

namespace OMA.R_oeis_a240708_R2

open OMA.S_oeis_a240708

set_option maxHeartbeats 2000000 in
theorem finite_range : ∀ n : ℕ, n ≤ 300 → 3 ≤ n →
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
  let ps : List ℕ := [3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7]
  let wsf : ℕ → ℕ := fun n => ps.getD (n - 3) 0
  let A : ℕ → Prop := fun p =>
    p.Prime ∧ ∃ d ∈ ({2, 4, 6} : Finset ℕ), ((p + d).Prime ∨ (d < p ∧ (p - d).Prime))
  have hall : ∀ i ∈ Finset.range 298,
      A (wsf (i + 3)) ∧ A (2 * (i + 3) - wsf (i + 3)) ∧
        wsf (i + 3) ≤ 2 * (i + 3) := by
    decide +kernel
  intro n hn h3
  have hmem : n - 3 ∈ Finset.range 298 := by
    simp only [Finset.mem_range]
    omega
  have hh := hall (n - 3) hmem
  have hn3 : n - 3 + 3 = n := Nat.sub_add_cancel h3
  rw [hn3] at hh
  exact ⟨wsf n, 2 * n - wsf n, hh.1, hh.2.1, Nat.add_sub_of_le hh.2.2⟩

/-- The tail on even `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → Even n →
    (3 ≤ n → ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n)

/-- The tail on odd `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    (3 ≤ n → ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240708.main := by
  intro h1 h2 n h3
  by_cases hn : n ≤ 300
  · exact finite_range n hn h3
  · have hlt : 300 < n := by omega
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hlt he h3
    · exact h2 n hlt ho h3

end OMA.R_oeis_a240708_R2
