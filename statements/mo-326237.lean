import Mathlib

namespace OMA.S_mo_326237

/-!
MathOverflow 326237, "Ultrapower of a field is purely transcendental"
(https://mathoverflow.net/questions/326237).

"Let $F$ be a field, $I$ a set, and $U$ an ultrafilter on $I$. Is the ultrapower $\prod_U F$ a
purely transcendental field extension of $F$? According to Chapter VII, Exercise 3.6 from Barnes,
Mack "An algebraic introduction to mathematical logic" the answer is apparently yes."

`main` is that claim: for every field `F`, set `I` and ultrafilter `U` on `I`, the ultrapower
`(U : Filter I).Germ F` (an `F`-algebra via constant germs) is `F`-isomorphic to a rational
function field `FractionRing (MvPolynomial ι F)` in some set `ι` of variables.
(The answer is no: e.g. a nonprincipal ultrapower of `ℂ` is algebraically closed and is not `ℂ`.)
-/

theorem main :
    ∀ (F : Type) [Field F] (I : Type) (U : Ultrafilter I),
      letI : Algebra F ((U : Filter I).Germ F) :=
        ((Filter.Germ.coeRingHom (U : Filter I)).comp (Pi.constRingHom I F)).toAlgebra
      ∃ ι : Type, Nonempty (((U : Filter I).Germ F) ≃ₐ[F] FractionRing (MvPolynomial ι F)) := by
  sorry

end OMA.S_mo_326237
