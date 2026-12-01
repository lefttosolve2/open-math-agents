import OMAStatements.S_mo_116352
import Mathlib

/-!
An initial segment of a regular sequence is regular: weak regularity of `fs ++ [f]` contains
weak regularity of `fs`, and `(fs) ⊆ (fs, f)` so the quotient by `(fs)` is still nonzero.
-/

open RingTheory.Sequence in
theorem OMA.solution : type_of% @OMA.S_mo_116352.main := by
  intro k _ N fs f _ hX
  have hw := ((isWeaklyRegular_append_iff (MvPolynomial (Fin (N + 1)) k) fs [f]).mp
    hX.toIsWeaklyRegular).1
  refine ⟨hw, ?_⟩
  intro htop
  apply hX.top_ne_smul
  have hle : Ideal.ofList fs ≤ Ideal.ofList (fs ++ [f]) := by
    rw [Ideal.ofList_append]
    exact le_sup_left
  exact le_antisymm (htop.le.trans (Submodule.smul_mono_left hle)) le_top
