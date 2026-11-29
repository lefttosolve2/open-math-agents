import OMAStatements.S_oeis_a072071
import Mathlib

open OMA.S_oeis_a072071

theorem OMA.solution : type_of% @OMA.S_oeis_a072071.main :=
  ⟨fun n => Set.ncard {x : ℤ × ℤ × ℤ | 4 * x.1 ^ 2 + x.2.1 ^ 2 + 32 * x.2.2 ^ 2 = (n : ℤ)},
    fun _ => rfl, fun a ha => funext fun n => ha n⟩
