import OMAStatements.S_oeis_a308021

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a308021.R1: the Slater-Velez walk: every index is visited and the filled values form a bijection

A308021 walks on the indices `1, 2, ...`: standing at `n`, it fills `a(n)` with the least unused
`d > 0` for which `n - d` or `n + d` is the least index not visited yet, then moves there. Hasler
conjectures that `a` is a permutation of the positive integers.

* `H1`: every positive index is visited. This is what makes `a` defined everywhere and is the
  A081145 (Slater-Vélez) part of the conjecture.
* `H2`: the filled values form a bijection from the positive integers onto the positive integers.

`H1` is about the walk `R`, `H2` about the values `a`; the statement's target is their conjunction
under the hypotheses `Walk R a`, and `main` reassembles it.
-/

namespace OMA.R_oeis_a308021_R1

open OMA.S_oeis_a308021

/-- Every positive index is visited by the walk. -/
def H1 : Prop :=
  ∀ R a : ℕ → ℕ, Walk R a → ∀ n, 1 ≤ n → ∃ t, 1 ≤ t ∧ R t = n

/-- The values filled by the walk are a permutation of the positive integers. -/
def H2 : Prop :=
  ∀ R a : ℕ → ℕ, Walk R a → Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308021.main := by
  intro h1 h2 R a hw
  exact ⟨h1 R a hw, h2 R a hw⟩

end OMA.R_oeis_a308021_R1
