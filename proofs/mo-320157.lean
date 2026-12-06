import OMAStatements.S_mo_320157
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Prod.Basic

/-!
# Proof of `OMA.S_mo_320157.main`

If `e` is an identity of `T`, then `T (e, e) = (e, e)`, hence `T^[n] (e, e) = (e, e)` for every
`n : ℕ`. Applying the permutativity condition at `(e, e)` yields `n` and `r` with
`(e, e) = T^[n] (e, e) = (one, r)`, so `e = one`.
-/

/-- Complete proof of `OMA.S_mo_320157.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e ⟨_, _, hreach⟩ he
  rcases hreach e e with ⟨n, r, hr⟩
  have hfix : T^[n] (e, e) = (e, e) := Function.iterate_fixed (he e).1 n
  rw [hfix] at hr
  exact (Prod.mk.inj hr).1
