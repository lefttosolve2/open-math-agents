import OMAStatements.S_mo_319418

open OMA.S_mo_319418

private def pts : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (1, 1), (1, 3), (2, 0), (3, 5), (4, 2), (4, 3), (5, 2), (5, 4)]

theorem OMA.solution : type_of% @OMA.S_mo_319418.main := by
  refine ⟨pts.toFinset, ?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (by decide)]
    decide
  · intro p hp
    rw [List.mem_toFinset] at hp
    revert p hp
    decide +kernel
  · intro p hp q hq r hr
    rw [List.mem_toFinset] at hp hq hr
    revert p hp q hq r hr
    decide +kernel
  · intro a ha b hb c hc d hd
    rw [List.mem_toFinset] at ha hb hc hd
    revert a ha b hb c hc d hd
    decide +kernel
