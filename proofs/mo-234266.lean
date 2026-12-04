import OMAStatements.S_mo_234266

open OMA.S_mo_234266

private theorem rep_length (w : List ℕ) (r : ℕ) : (rep w r).length = r * w.length := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate]

theorem OMA.solution : type_of% @OMA.S_mo_234266.main := by
  let a := [0, 1, 0, 1, 0]
  refine ⟨a, [1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1], 2, 2,
    by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  · intro w r h
    by_contra! short
    have hl : r * w.length = 10 := by simpa [rep_length, a] using congrArg List.length h
    have hr : r ≤ 10 := Nat.le_of_dvd (by decide) ⟨w.length, hl.symm⟩
    have hw : w = (rep a 2).take w.length := by
      rw [← h]
      cases r with
      | zero => simp at hl
      | succ r => simp [rep, List.replicate_succ]
    have check : ∀ (i : Fin 5) (j : Fin 11), rep ((rep a 2).take i.val) j.val ≠ rep a 2 := by decide
    exact check ⟨w.length, short⟩ ⟨r, by omega⟩ (by simpa only [← hw] using h)
  · intro v h
    have hl : 4 = v * 5 := by simpa [rep_length, a] using congrArg List.length h
    omega
