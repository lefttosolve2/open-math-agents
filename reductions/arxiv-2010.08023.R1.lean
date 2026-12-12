import OMAStatements.S_arxiv_2010_08023

/-!
# Reduction arxiv-2010.08023.R1: the quadratic case `n = 3` and the case `n ≥ 5`

For a prime `n`, write `Φ_n(p) = ∑_{i<n} p^i = (p^n - 1)/(p - 1)`. When `n = 3`, `Φ_3(p) = p² + p + 1` is a
single quadratic. Infinitely many prime values of it at prime arguments is a two-variable,
Bateman–Horn-type instance of the simplest kind, and it is stated in that explicit polynomial form.
Every larger prime `n` is at least `5`, because `4` is not prime. Recall that `p ≡ 1 (mod n)` forces
`n ∣ Φ_n(p)`, so only residues `p ≢ 1 (mod n)` can contribute.

* `H1`: infinitely many primes `p` with `p² + p + 1` prime;
* `H2`: the statement for every prime `n ≥ 5`.
-/

namespace OMA.R_arxiv_2010_08023_R1

/-- `n = 3` in explicit form: infinitely many primes `p` with `p² + p + 1` prime. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (p ^ 2 + p + 1).Prime}.Infinite

/-- Every prime `n ≥ 5`. -/
def H2 : Prop := ∀ n : ℕ, n.Prime → 5 ≤ n →
    {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range n, p ^ i).Prime}.Infinite

theorem sum_three (x : ℕ) : (∑ i ∈ Finset.range 3, x ^ i) = x ^ 2 + x + 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_08023.main := by
  intro h1 h2 n hn h3
  by_cases h : n = 3
  · subst h
    have e : {p : ℕ | p.Prime ∧ (∑ i ∈ Finset.range 3, p ^ i).Prime} =
        {p : ℕ | p.Prime ∧ (p ^ 2 + p + 1).Prime} := by
      ext x
      simp only [Set.mem_setOf_eq, sum_three]
    rw [e]
    exact h1
  · have h4 : n ≠ 4 := by
      rintro rfl
      norm_num at hn
    exact h2 n hn (by omega)

end OMA.R_arxiv_2010_08023_R1
