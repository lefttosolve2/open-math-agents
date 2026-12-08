import OMAStatements.S_oeis_a248125

-- Reduction oeis-a248125.R1 of A248125: Least positive integer m such that m + n divides C(2m,m) + C(2n,n), where C(2k,k) = (2k)!/(k!)^2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A248125: finitely many small cases, plus Sun's tail conjecture

The second conjunct (some `0 < m < n` works for every `n > 66` other than `364` and `408`) also gives
the first conjunct for those `n`. So the first conjunct only needs the remaining finitely many `n`.

* `H1` (finite, provable): every `n` with `0 < n ≤ 66` or `n = 364` or `n = 408` has a witness `m`.
  The least witnesses are in the b-file of A248125; the largest is `a(408) = 420`. Each one is a
  `decide` on `(2m)! / (m! m!) + (2n)! / (n! n!)` modulo `m + n`.
* `H2` (open, Z.-W. Sun's conjecture): every `n > 66` other than `364, 408` has a witness `m < n`.

`main` gets the first conjunct from `H1` for the small `n` and from `H2` for the others.
-/

namespace OMA.R_oeis_a248125_R1

/-- Finite, provable: the small and exceptional `n` have a witness. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (n ≤ 66 ∨ n = 364 ∨ n = 408) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.choose (2 * m) m + Nat.choose (2 * n) n

/-- Open (Sun): for `n > 66` other than `364, 408` some `0 < m < n` works. -/
def H2 : Prop :=
  ∀ n : ℕ, 66 < n → n ≠ 364 → n ≠ 408 →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ m + n ∣ Nat.choose (2 * m) m + Nat.choose (2 * n) n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248125.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, h2⟩
  by_cases hs : n ≤ 66 ∨ n = 364 ∨ n = 408
  · exact h1 n hn hs
  · push_neg at hs
    obtain ⟨m, hm, -, hd⟩ := h2 n (by omega) hs.2.1 hs.2.2
    exact ⟨m, hm, hd⟩

end OMA.R_oeis_a248125_R1
