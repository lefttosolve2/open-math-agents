import OMAStatements.S_oeis_a202056
import Mathlib

namespace OMA.A202056proof
open OMA.S_oeis_a202056

theorem thm : type_of% @OMA.S_oeis_a202056.main := by
  intro n h1 h2
  interval_cases n <;> decide

end OMA.A202056proof

theorem OMA.solution : type_of% @OMA.S_oeis_a202056.main := OMA.A202056proof.thm
