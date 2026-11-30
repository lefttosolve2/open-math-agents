import OMAStatements.S_mo_71022

open OMA.S_mo_71022

private theorem entangled_of_checks (w : List ℕ)
    (h : ∀ k : Fin (w.length + 1), k.val = 0 ∨ k.val = w.length ∨
      ¬ List.Disjoint (w.take k.val) (w.drop k.val)) : Entangled w := by
  intro u v hu hv hw hd
  have hlen : w.length = u.length + v.length := by rw [hw, List.length_append]
  let k : Fin (w.length + 1) := ⟨u.length, by omega⟩
  rcases h k with h0 | he | hn
  · exact hu (List.length_eq_zero_iff.mp h0)
  · have hzero : v.length = 0 := by
      change u.length = w.length at he
      omega
    exact hv (List.length_eq_zero_iff.mp hzero)
  · apply hn
    change List.Disjoint (w.take u.length) (w.drop u.length)
    simpa [hw] using hd

theorem OMA.solution : type_of% @OMA.S_mo_71022.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [IsWord, List.mem_cons]
  · intro h
    exact h [1, 2, 2, 1, 2] [3, 3, 3, 3] (by decide) (by decide) rfl (by simp)
  · simp [IsWord, List.mem_cons]
  · intro h
    exact h [1, 1] [2, 3, 2, 3, 3, 3, 2] (by decide) (by decide) rfl (by simp)
  · simp [IsWord, List.mem_cons]
  · apply entangled_of_checks
    intro k
    fin_cases k <;> simp
  · simp [IsWord, List.mem_cons]
  · apply entangled_of_checks
    intro k
    fin_cases k <;> simp
