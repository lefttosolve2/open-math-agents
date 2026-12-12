import OMAStatements.S_mo_442447
import Mathlib

/-!
# Proof of mo-442447

Verifies that the strict Dedekind-MacNeille completion `Pbar` of `2^2` has
cardinality `3` and is totally ordered by inclusion via `decide +kernel`.
-/

namespace OMA.P_mo_442447

open OMA.S_mo_442447

theorem main_proof : Pbar.card = 3 ∧ ∀ I ∈ Pbar, ∀ J ∈ Pbar, I ⊆ J ∨ J ⊆ I := by
  decide +kernel

end OMA.P_mo_442447

theorem OMA.solution : type_of% @OMA.S_mo_442447.main := OMA.P_mo_442447.main_proof
