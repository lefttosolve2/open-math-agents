import OMAStatements.S_mo_484782

open OMA.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  have hlast (i : Fin n) : i.castSucc ≠ Fin.last n := by
    intro h
    have e := congrArg Fin.val h
    change i.val = n at e
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    unfold neighbor at h
    have he := mul_right_cancel h
    have h' := congrArg (fun e : Perm n => e (Fin.last n)) he
    simpa only [Equiv.swap_apply_right,Fin.castSucc_inj] using h'
  · intro i
    constructor
    · intro h
      unfold neighbor at h
      have he : Equiv.swap i.castSucc (Fin.last n) = 1 :=
        mul_right_cancel (h.trans (one_mul g).symm)
      have h' := congrArg (fun e : Perm n => e (Fin.last n)) he
      exact hlast i (by simpa [Equiv.swap_apply_right] using h')
    · simp [neighbor, ← mul_assoc]
  · have hsign (i : Fin n) : parity n (neighbor n i g) = -parity n g := by
      simp [parity,neighbor,Equiv.Perm.sign_swap (hlast i)]
    unfold lap
    simp_rw [hsign]
    simp [Finset.sum_const, nsmul_eq_mul]
    <;> ring