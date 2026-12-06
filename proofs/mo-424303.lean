import OMAStatements.S_mo_424303

open OMA.S_mo_424303

theorem OMA.solution : type_of% @OMA.S_mo_424303.main := by
  intro n m f b
  classical
  have all (a : Assignment m) :
      ∃ i : Fin (2 ^ m), (fun j => (finFunctionFinEquiv (m := 2) (n := m)).symm i j != 0) = a := by
    let c : Fin m → Fin 2 := fun j => if a j then 1 else 0
    refine ⟨finFunctionFinEquiv c, ?_⟩
    funext j
    rw [Equiv.symm_apply_apply]
    cases h : a j <;> simp [c, h]
  have blocks (a : Assignment m) :
      satisfiesClause b (List.ofFn fun j => (j, !a j)) ↔ b ≠ a := by
    simp only [satisfiesClause, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩ heq
      subst a
      cases h : b j <;> simp_all
    · intro h
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
        by_contra! h'
        exact h (funext h')
      refine ⟨_, ⟨j, rfl⟩, ?_⟩
      cases hb : b j <;> cases ha : a j <;> simp_all
  simp only [impossibleOutputs, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.mem_ofFn]
  constructor
  · intro h hf
    obtain ⟨i, hi⟩ := all b
    exact (blocks b).mp (h _ ⟨b, ⟨⟨_, ⟨i, rfl⟩, hi⟩, hf⟩, rfl⟩) rfl
  · rintro h _ ⟨a, ⟨_, ha⟩, rfl⟩
    apply (blocks a).mpr
    rintro rfl
    exact h ha
