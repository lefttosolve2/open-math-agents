import Mathlib

/-!
# Cogenerators in a triangulated category

Source: https://mathoverflow.net/questions/417227
Credit: @isaiahadams7

The post asks:
'Let $\mathscr{T}$ be a triangulated category and $[1]$ be the shift functor in $\mathscr{T}$ and $X\in \mathscr{T}$ be a cogenerator i.e. if $Hom(Y,X[i])=0,i\in\mathbb{Z}$, then we have $Y=0$. My question is, assume $f:M\to N$ is a morphism and $Hom(f,X[i])=0,i\in\mathbb{Z}$, then do we have $f=0$ in this case? Here $Hom(f,X): Hom(N,X)\to Hom(M,X)$ is induced by $f$.'

`main` states that the answer is no: it is NOT true that for every triangulated category `T`, every
cogenerator `X` of `T` (in the sense of the post) and every morphism `f : M ⟶ N` of `T` such that all
the induced maps `Hom(N, X[i]) → Hom(M, X[i])` vanish, one has `f = 0`. The whole question is covered.

Reading choices:
* A triangulated category is a Mathlib category with `Preadditive`, `HasZeroObject`, `HasShift T ℤ`,
  additive shift functors, `Pretriangulated` and `IsTriangulated` (the octahedral axiom), which is
  Mathlib's standard packaging of the notion.
* `X[i]` is `X⟦i⟧`, the image of `X` under `shiftFunctor T i`, for `i : ℤ`.
* '$Hom(Y,X[i])=0,i\in\mathbb{Z}$' is read as: for every `i : ℤ`, every morphism `g : Y ⟶ X⟦i⟧` is zero.
  '$Y=0$' is read as `IsZero Y` (the object `Y` is a zero object).
* '$Hom(f,X[i])=0,i\in\mathbb{Z}$' is read as: for every `i : ℤ`, the map `Hom(N, X⟦i⟧) → Hom(M, X⟦i⟧)`,
  `g ↦ f ≫ g`, is zero, that is `f ≫ g = 0` for every `g : N ⟶ X⟦i⟧`. This is the definition given in
  the last sentence of the post.
* Universe levels: a negative answer is the existence of one counterexample, so the universes are
  fixed: `T : Type 1` with morphisms in `Type 1` (large enough to contain the derived category of
  abelian groups in `Type 0` as constructed in Mathlib). The universal statement being negated is
  therefore the claim of the post restricted to these universes.
* The answer is read as no: `main` is the negation of the universally quantified claim of the post.

Disclosure: there are no answers on the page as of the dump. A comment by John Palmieri says that
the corresponding question for generators has answer no (ghost maps in stable homotopy theory) and
suggests passing to the opposite category; no proof is given on the page.
-/

open CategoryTheory Limits Pretriangulated

namespace OMA.S_mo_417227

/-- It is not true that in every triangulated category `T`, for every cogenerator `X` (an object such
that any `Y` with `Hom(Y, X[i]) = 0` for all `i : ℤ` is a zero object), every morphism `f : M ⟶ N`
with `Hom(f, X[i]) = 0` for all `i : ℤ` (that is, `f ≫ g = 0` for all `g : N ⟶ X[i]`) is zero. -/
theorem main : ¬ ∀ (T : Type 1) [Category.{1} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    [IsTriangulated T] (X : T),
    (∀ Y : T, (∀ (i : ℤ) (g : Y ⟶ X⟦i⟧), g = 0) → IsZero Y) →
    ∀ (M N : T) (f : M ⟶ N), (∀ (i : ℤ) (g : N ⟶ X⟦i⟧), f ≫ g = 0) → f = 0 := by
  sorry

end OMA.S_mo_417227
