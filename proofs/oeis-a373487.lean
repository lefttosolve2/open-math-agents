import OMAStatements.S_oeis_a373487

open OMA.S_oeis_a373487

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  have hprime : ∀ p ∈ ([67, 113, 113] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hdigit : ∀ p ∈ ([67, 113, 113] : List ℕ), ([67, 113, 113] : List ℕ).count p < p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  have hdvd : derivative [67, 113, 113] ∣ primorialLog [67, 113, 113] := by decide +kernel
  exact (by decide : ¬ ([67, 113, 113] : List ℕ).Nodup) (h _ hprime hdigit hdvd)
