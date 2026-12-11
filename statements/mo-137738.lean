import Mathlib

/-!
# Colon stabilization `I^(n+1) : I = I^n` for monomial ideals
Source: https://mathoverflow.net/questions/137738
The asker wants an elementary proof that for a monomial ideal `I` of `K[x_1, ..., x_r]`
one has `I^(n+1) : I = I^n` for all large `n` (the step that gives stabilization of
`Ass(I^n)`). The claim below is exactly this statement, for every field `K`, every number
of variables `r` and every nonzero monomial ideal `I`, using Mathlib's `Submodule.colon`.
The nonzero hypothesis is necessary (for `I = 0` the colon is the whole ring).
The statement is a case of the classical Ratliff-Rush / Rees stabilization.
-/

namespace OMA.S_mo_137738

/-- A monomial ideal: together with every polynomial it contains all monomials in its support. -/
def IsMonomialIdeal {K : Type} [Field K] {r : ℕ} (I : Ideal (MvPolynomial (Fin r) K)) : Prop :=
  ∀ f ∈ I, ∀ m ∈ f.support, MvPolynomial.monomial m (1 : K) ∈ I

theorem main : ∀ (K : Type) [Field K] (r : ℕ) (I : Ideal (MvPolynomial (Fin r) K)),
    IsMonomialIdeal I → I ≠ ⊥ →
    ∃ N : ℕ, ∀ n ≥ N,
      (I ^ (n + 1)).colon (I : Set (MvPolynomial (Fin r) K)) = I ^ n := by
  sorry

end OMA.S_mo_137738
