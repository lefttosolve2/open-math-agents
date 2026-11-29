import OMAStatements.S_oeis_a002294
import Mathlib
-- Credit: @sergej-gif. Shortened from the merged proof.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002294.main) :=
  fun h => absurd (h 2) (by decide)
