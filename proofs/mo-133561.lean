import OMAStatements.S_mo_133561
import Mathlib

/-!
Take the empty vertex set `Fin 0` with `k = 0` and `m = 0`. For any recovery rule, the empty
weight and the unique bijection between empty types satisfy the hypotheses vacuously, since there
are no vertices and no parts. The guarantee would then give a natural number below
`(Fintype.card (Fin 0)) ^ 2 = 0`, which is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε _ h
  obtain ⟨recover, hrec⟩ := h (Fin 0) 0 0
  have h0 := hrec (fun u _ => u.elim0) (Equiv.equivOfIsEmpty (Fin 0 × Fin 0) (Fin 0))
    (fun u => u.elim0) (by intro i; exact i.elim0)
  simp at h0
