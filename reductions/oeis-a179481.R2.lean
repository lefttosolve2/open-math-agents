import OMAStatements.S_oeis_a179481

-- Reduction oeis-a179481.R2 of A179481: a(n) = 2*t(n)-1 where t(n) is the sequence of records positions of A179480.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! With `m = 2n - 1`, the map `x ↦ oddPart (m - x)` sends an odd `x < m` coprime to `m`
to an odd number below `m / 2`, again coprime to `m`. So the cycle of `1` lies in the set of
odd units of `ZMod m` below `m / 2`, which bounds `per n` by the size of that set (H1).
A record at a composite modulus is then excluded as soon as some smaller index already
reaches that size (H2, the Artin-type core: a long cycle just below a composite modulus). -/

namespace OMA.R_oeis_a179481_R2

open OMA.S_oeis_a179481

/-- The period is at most the number of odd `y < m / 2` coprime to `m = 2n - 1`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  per n ≤ ((Finset.range (2 * n - 1)).filter
    (fun y => y % 2 = 1 ∧ 2 * y < 2 * n - 1 ∧ Nat.Coprime y (2 * n - 1))).card

/-- Below a composite modulus `m = 2n - 1`, some smaller index already has a period at least
the number of odd `y < m / 2` coprime to `m`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ (2 * n - 1).Prime →
  ∃ j : ℕ, 2 ≤ j ∧ j < n ∧
    ((Finset.range (2 * n - 1)).filter
      (fun y => y % 2 = 1 ∧ 2 * y < 2 * n - 1 ∧ Nat.Coprime y (2 * n - 1))).card ≤ per j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179481.main := by
  intro bound long n hn record
  by_contra hcomp
  obtain ⟨j, hj2, hjn, hle⟩ := long n hn hcomp
  have h1 := bound n hn
  have h2 := record j hj2 hjn
  omega

end OMA.R_oeis_a179481_R2
