import OMAStatements.S_mo_244450
import Mathlib

/-!
A numeral computation: the product is evaluated, the three factors are checked to be prime, and
the list of prime factors is computed by the Mathlib simproc for `Nat.primeFactorsList`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_244450.main :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
