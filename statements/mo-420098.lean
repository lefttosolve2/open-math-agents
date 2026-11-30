import Mathlib

/-!
# Minimal number of generators of a kernel over Z[x] and over Q[x]

Source: https://mathoverflow.net/questions/420098
Credit: @t1c1

Let `A` be a `k x l` matrix over `Z[x_1, ..., x_n]` whose `l` columns, read over
`Q[x_1, ..., x_n]`, are a generating set of least cardinality of the submodule `M'` of `Q[x]^k`
they span. The question asks whether the kernel of `A` on `Z[x]^l` and the kernel of `A` on
`Q[x]^l` always have the same minimal number of generators. `main` states this claim as posed,
for every `n`, `k`, `l` and every such `A`.
Conventions: `mu N` is the least `m` such that `N` is spanned by `m` elements; `A` acts by
`Matrix.mulVecLin`; the columns of `A` are the rows of its transpose.
-/

namespace OMA.S_mo_420098

/-- The minimal number of generators of a submodule `N`: the least `m` such that some family
of `m` elements spans `N`. -/
noncomputable def mu {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (N : Submodule S M) : ℕ :=
  sInf {m : ℕ | ∃ g : Fin m → M, Submodule.span S (Set.range g) = N}

/-- The matrix `A` with its entries viewed in `Q[x_1, ..., x_n]`. -/
noncomputable def toQ {n k l : ℕ} (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)) :
    Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℚ) :=
  A.map (MvPolynomial.map (Int.castRingHom ℚ))

theorem main : ∀ (n k l : ℕ) (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)),
    mu (Submodule.span (MvPolynomial (Fin n) ℚ) (Set.range (toQ A).transpose)) = l →
    mu (LinearMap.ker (Matrix.mulVecLin A)) = mu (LinearMap.ker (Matrix.mulVecLin (toQ A))) := by
  sorry

end OMA.S_mo_420098
