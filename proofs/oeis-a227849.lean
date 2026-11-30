import OMAStatements.S_oeis_a227849
import Mathlib

namespace OMA.A227849proof
open OMA.S_oeis_a227849

theorem thm : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold a
  generalize (3 * n ^ 2) / 14 = x
  generalize (3 * n ^ 2 + 7) / 14 = y
  split_ifs with h <;> omega

end OMA.A227849proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := OMA.A227849proof.thm
