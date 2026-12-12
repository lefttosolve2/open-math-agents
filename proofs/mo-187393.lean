import OMAStatements.S_mo_187393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187393.main := by
  refine ⟨?_,by intros; omega,?_,by intros;omega,?_⟩
  · intro u v a b ha hb
    have sep (i : Fin (u+1)) (j : Fin v) : a i + b 0 < a (Fin.last u) + b j.succ :=
      Nat.add_lt_add_of_le_of_lt (ha.monotone (Fin.le_last i)) (hb (Fin.succ_pos j))
    rintro (i|i) (j|j) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h
    · exact congrArg Sum.inl (ha.injective (Nat.add_right_cancel h))
    · exact ((sep i j).ne h).elim
    · exact ((sep j i).ne h.symm).elim
    · exact congrArg Sum.inr (Fin.succ_injective _ (hb.injective (Nat.add_left_cancel h)))
  · intro g m d hm hd h
    by_cases hc : d-m ≤ g-1
    · exact ⟨d-m,d-g,by omega⟩
    · exact ⟨2*g-2-d+m,m-1,by omega⟩
  · intro g m d hm hd h h'
    dsimp only
    omega
