import OMAStatements.S_oeis_a396188

-- Reduction oeis-a396188.R1 of A396188: Index of 2^n in A394166, or -1 if 2^n does not appear.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! The knight conditions `Ok1`, `Ok2` are monotone under clearing bits, so every submask of a
term `a n` is compatible at step `n` and not larger than `a n`; by greedy minimality it is a term
itself (H2, a down-closure lemma). Hence `2^k` is a term as soon as some term has bit `k` set,
and the conjecture reduces to: every bit position is used by some term (H1). -/

namespace OMA.R_oeis_a396188_R1

open OMA.S_oeis_a396188

/-- Every bit position is set in some term of A394166. -/
def H1 : Prop := ∀ k : ℕ, ∃ n : ℕ, (a n).testBit k = true

/-- The set of terms of A394166 is closed under taking submasks. -/
def H2 : Prop := ∀ n m : ℕ, (∀ j, m.testBit j = true → (a n).testBit j = true) → ∃ i, a i = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396188.main := by
  intro h1 h2 k
  obtain ⟨n, hn⟩ := h1 k
  refine h2 n (2 ^ k) ?_
  intro j hj
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
  subst hj
  exact hn

end OMA.R_oeis_a396188_R1
