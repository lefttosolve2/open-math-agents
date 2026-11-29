import OMAStatements.S_oeis_a362465
import Mathlib

/-!
# A362465: a(n) = 2 for positive even n that occur as a gap between consecutive primes

AI-assisted (Claude).
Credit: @timlantin
OEIS A362465 author: Karl-Heinz Hofmann (https://oeis.org/A362465); the statement proved here is
his comment that a(n) = 2 for every positive even n, provided two consecutive primes are
separated by a gap of size n.

Proof. If p and p + n are consecutive primes then -p + (p + n) = n is a signed sum of 2
consecutive primes, so 2 lies in the set whose infimum defines a(n). Every member of that set
is at least 2 by definition, hence the infimum is exactly 2.
-/

namespace OMA.P362465

theorem sInf_two (P : ℕ → Prop) (h : P 2) : sInf {k : ℕ | 2 ≤ k ∧ P k} = 2 := by
  have hmem : 2 ∈ {k : ℕ | 2 ≤ k ∧ P k} := ⟨le_refl _, h⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨2, hmem⟩).1

end OMA.P362465

theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := by
  intro n _ _ ⟨i, hi⟩
  refine OMA.P362465.sInf_two _ ?_
  refine ⟨i, ![-1, 1], ?_, ?_⟩
  · intro j
    fin_cases j <;> simp
  · simp [Fin.sum_univ_two, hi]
