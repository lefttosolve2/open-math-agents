import OMAStatements.S_mo_277790

namespace MO277790

/-- The four binary words of length two. -/
def T : Finset (List (Fin 2)) := {[0, 0], [0, 1], [1, 0], [1, 1]}

theorem mem_T (w : List (Fin 2)) (hw : w.length = 2) : w ∈ T := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hw
  fin_cases a <;> fin_cases b <;> decide

end MO277790

open OMA.S_mo_277790 in
theorem OMA.solution : type_of% @OMA.S_mo_277790.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold UniqueWindows
    decide +kernel
  · unfold UniqueWindows
    decide +kernel
  · unfold UniqueWindows
    decide +kernel
  · intro s hs hU
    unfold UniqueWindows at hU
    have hsub : (windows 2 s).toFinset ⊆ MO277790.T := by
      intro w hw
      rw [List.mem_toFinset] at hw
      unfold windows at hw
      rw [List.mem_map] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      rw [List.mem_range] at hi
      apply MO277790.mem_T
      rw [List.length_take, List.length_drop]
      omega
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hU] at h1
    have h2 : (windows 2 s).length = s.length + 1 - 2 := by
      unfold windows
      simp
    have h3 : MO277790.T.card = 4 := by decide
    omega
