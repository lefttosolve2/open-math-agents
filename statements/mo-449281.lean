import Mathlib
/-! # A branching law involving 2-power exterior representations
https://mathoverflow.net/questions/449281

Formal-character version of the branching rule. The exterior-square weight basis
is indexed by strictly ordered pairs of basis indices. A second exterior square
uses lexicographically ordered pairs of such columns. The single Schur character
on the right uses semistandard tableaux of shape (2,1,1), in column order.
-/
namespace OMA.S_mo_449281
abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n
def nested (n : ℕ) : Finset (Quad n) := Finset.univ.filter fun (a,b,c,d) =>
  a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d))
def tableaux (n : ℕ) : Finset (Quad n) := Finset.univ.filter fun (a,b,c,d) =>
  a < b ∧ b < c ∧ a ≤ d
noncomputable def mon {n : ℕ} (q : Quad n) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.X q.1 * MvPolynomial.X q.2.1 * MvPolynomial.X q.2.2.1 * MvPolynomial.X q.2.2.2
theorem main : ∀ n : ℕ, 3 ≤ n → (∑ q ∈ nested n, mon q) = ∑ q ∈ tableaux n, mon q := by sorry
end OMA.S_mo_449281
