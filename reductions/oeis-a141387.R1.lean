import OMAStatements.S_oeis_a141387

-- Reduction oeis-a141387.R1 of A141387: the diagonal of the squared angular-momentum matrices.
-- Credit: @OreKouNeko
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting the two diagonal identities

The frozen target is a conjunction, for every block size `n` and every `k`:

* `H1`: the diagonal entries of `J₁²` are `triangle n k / 4`;
* `H2`: the same for `J₂²`.

The two matrices are independent (`J₁` is the symmetric, `J₂` the antisymmetric
combination of the raising matrix), so the two diagonal computations are separate
sub-problems. The assembly is pointwise `⟨h1 n k, h2 n k⟩`.
-/

namespace OMA.R_oeis_a141387_R1

open OMA.S_oeis_a141387

/-- The diagonal of the square of the symmetric combination `J₁`. -/
def H1 : Prop := ∀ (n : ℕ) (k : Fin (n + 1)),
  (J₁ n * J₁ n) k k = (triangle n k.val : ℂ) / 4

/-- The diagonal of the square of the antisymmetric combination `J₂`. -/
def H2 : Prop := ∀ (n : ℕ) (k : Fin (n + 1)),
  (J₂ n * J₂ n) k k = (triangle n k.val : ℂ) / 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141387.main := by
  intro h1 h2 n k
  exact ⟨h1 n k, h2 n k⟩

end OMA.R_oeis_a141387_R1
