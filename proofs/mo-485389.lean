import OMAStatements.S_mo_485389

open OMA.S_mo_485389

private theorem eleven : List.IsChain oddJump [11,17,13,5,1] := by
  simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
  exact ⟨⟨by decide, by decide, 1, by decide, by decide⟩,
    ⟨by decide, by decide, 2, by decide, by decide⟩,
    ⟨by decide, by decide, 3, by decide, by decide⟩,
    ⟨by decide, by decide, 4, by decide, by decide⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_485389.main := by
  refine ⟨eleven, ?_, ?_⟩
  · rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨⟨by decide, by decide, 1, by decide, by decide⟩,
      ⟨by decide, by decide, 3, by decide, by decide⟩, eleven⟩
  · intro j x y h
    obtain ⟨hx, hy, k, hk, h⟩ := h
    have key (j : ℕ) : 3*lift j x+1 = 4^j*(3*x+1) := by
      induction j with
      | zero => simp [lift]
      | succ j ih =>
        rw [lift, pow_succ]
        calc
          _ = 4 * (3*lift j x+1) := by ring
          _ = _ := by rw [ih]; ring
    refine ⟨?_, hy, 2*j+k, by omega, ?_⟩
    · cases j with
      | zero => exact hx
      | succ j => simp only [lift]; omega
    · rw [key, h, pow_add, pow_mul]
      norm_num
      ring