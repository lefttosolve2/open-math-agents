import OMAStatements.S_mo_263940
import Mathlib

-- Credit: @Oceanswave

/-!
Convergence of regular continued fraction convergents: for every real number `v`, the sequence of
convergents `(GenContFract.of v).convs` converges to `v`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263940.main :=
  fun v => GenContFract.of_convergence v
