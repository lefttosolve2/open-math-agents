import OMAStatements.S_oeis_a141387
import Mathlib

open OMA.S_oeis_a141387

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main :=
  ⟨fun x => x.1.1 + 2 * x.1.2 * (x.1.1 - x.1.2), fun _ => rfl, fun _ h => funext h⟩
