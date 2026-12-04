import Mathlib

/-!
# Dimension of the powers of the locale of rational numbers

Source: MathOverflow question 495142, https://mathoverflow.net/questions/495142

As topological spaces, the powers `ℚ^n` (`n ≥ 1`) are all homeomorphic, so dimension is invisible
for them. As locales they differ at least partly: the locale `ℚ` is spatial while the localic
product `ℚ × ℚ` is not. The question asks to classify the locales `ℚ^n`, and in particular (as made
explicit in the comments) whether `ℚ^m ≅ ℚ^n` as locales implies `m = n`, that is, whether the
`m`-fold and `n`-fold coproducts of the frame of open subsets of `ℚ` can be isomorphic for `m ≠ n`.
`main` states that they cannot.

Formalization. `Locale` is Mathlib's category of locales (the opposite of the category of frames),
and `topToLocale` sends a topological space to its locale of open sets. The locale `ℚ^m` is any
product, in `Locale`, of `m` copies of the locale of `ℚ`, given as a limit fan; products of locales
are coproducts of frames. Isomorphism is isomorphism in `Locale`. For `m = 0` the product is the
terminal locale (a point), which is not isomorphic to `ℚ^n` for `n ≥ 1`, so including `0` does not
change the question.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_495142

open CategoryTheory CategoryTheory.Limits

/-- The locale of the topological space `ℚ`. -/
noncomputable abbrev ratLocale : Locale := topToLocale.obj (TopCat.of ℚ)

theorem main :
    ∀ (m n : ℕ) (P : Fan (fun _ : Fin m => ratLocale)) (Q : Fan (fun _ : Fin n => ratLocale)),
      Nonempty (IsLimit P) → Nonempty (IsLimit Q) → Nonempty (P.pt ≅ Q.pt) → m = n := by
  sorry

end OMA.S_mo_495142
