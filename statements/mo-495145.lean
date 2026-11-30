import Mathlib

/-!
# Lower bounds on positive sin-polynomials

Source: https://mathoverflow.net/questions/495145
Credit: @max-otc

Let `p ∈ ℤ[x_1,…,x_n, sin x_1,…, sin x_n]` be everywhere positive on `ℝ^n`. The comment
by tomasz proposes that `p` is positive if and only if it stays positive when the sines
are replaced by arbitrary values in `[-1,1]`, at least for large `x`. The asker's
counterexample is `(x^2 - 2y^2)^2 + (sin x - 1/2)^2 + (sin y - 1/2)^2`.

Formalisation of the claim (the nontrivial direction): for every `n` and every integer
polynomial `p` in the `2n` variables (`Sum.inl i` stands for `x_i`, `Sum.inr i` stands
for `sin x_i`), if `p(x, sin x) > 0` for all `x ∈ ℝ^n`, then there is a bound `R` such
that `p(x, s) > 0` for all `x` with `‖x‖ > R` (sup norm) and all `s ∈ [-1,1]^n`.
-/

namespace OMA.S_mo_495145

theorem main :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ),
      (∀ x : Fin n → ℝ,
        0 < MvPolynomial.aeval (Sum.elim x (fun i => Real.sin (x i))) p) →
      ∃ R : ℝ, ∀ (x s : Fin n → ℝ), R < ‖x‖ →
        (∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) →
        0 < MvPolynomial.aeval (Sum.elim x s) p := by
  sorry

end OMA.S_mo_495145
