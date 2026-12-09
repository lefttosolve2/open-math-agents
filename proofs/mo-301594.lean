import OMAStatements.S_mo_301594
import Mathlib

/-!
Take `c = X` and `D` the multiplication by `X`. Then `(D p)(a) = a * p(a)` vanishes when
`p(a) = 0`; a translation with `a + h = a` has `h = 0` and is the identity; and `D` does not
commute with the translation by `1`: on `p = 1` the two sides are `X` and `X + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301594.main := by
  refine ⟨Polynomial.X, LinearMap.mulLeft ℂ Polynomial.X, fun p => rfl, ?_, ?_, ?_⟩
  · intro a p q hq hp
    simp [OMA.S_mo_301594.restriction, hp]
  · intro a h hah p q hq
    have h0 : h = 0 := by simpa using hah
    subst h0
    simp [OMA.S_mo_301594.translate]
  · intro hcomm
    have h1 := hcomm 1 1
    have h2 := congrArg (Polynomial.eval 0) h1
    simp [OMA.S_mo_301594.translate] at h2
