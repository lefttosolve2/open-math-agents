import Mathlib

/-!
# Is there an Ax-Grothendieck result for entire functions?

Source: https://mathoverflow.net/questions/251612 (Yoyo, CC BY-SA).
Credit: @jeremyfo

The source: the Ax-Grothendieck result states that any polynomial injective function from
`ℂⁿ` to itself is surjective. Is there such a statement for entire functions?

`main` states the Ax-Grothendieck statement with polynomial replaced by entire: for every `n`,
every injective entire map from `ℂⁿ` to itself is surjective. A counterexample is a proof of
the negation of `main`.

Reading choices, where the source leaves something implicit:
* Such a statement is read as the same statement for entire maps, in every dimension `n`, as
  in the Ax-Grothendieck theorem quoted by the source.
* An entire map `ℂⁿ → ℂⁿ` is a map which is complex differentiable at every point, here
  `Differentiable ℂ f` on `Fin n → ℂ`.

Status, from the comments under the source (not part of the statement): for `n = 1` an
injective entire function is affine, hence surjective. A commenter states that the answer is
no in general, with the key words Fatou-Bieberbach domains (proper subdomains of `ℂⁿ`, for
`n ≥ 2`, which are images of injective entire maps).
-/

namespace OMA.S_mo_251612

theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ)),
      Differentiable ℂ f → Function.Injective f → Function.Surjective f := by
  sorry

end OMA.S_mo_251612
