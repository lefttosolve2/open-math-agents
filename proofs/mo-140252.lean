import OMAStatements.S_mo_140252
import Mathlib

/-!
The characteristic polynomial of a Hermitian matrix is the product of `X - λᵢ` over its real eigenvalues (`Matrix.IsHermitian.charpoly_eq`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_140252.main :=
  fun _ _ _ _ hA => ⟨hA.eigenvalues, hA.charpoly_eq⟩
