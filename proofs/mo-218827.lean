import OMAStatements.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hs hsum
  have key : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      ((l.map (fun v => v.1 + v.2)).sum - (l.length : ℤ)) % 2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons w l ihl =>
      intro hl
      have := ihl (fun v hv => hl v (List.mem_cons_of_mem w hv))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases hl w List.mem_cons_self with h | h | h | h <;> subst h <;> dsimp only <;> omega
  have := key steps hs
  rw [hsum] at this
  omega
