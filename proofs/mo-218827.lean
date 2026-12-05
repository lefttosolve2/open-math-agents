import OMAStatements.S_mo_218827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hs h0
  have key : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      ∃ k : ℤ, (l.map (fun v => v.1 + v.2)).sum = l.length + 2 * k := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, by simp⟩
    | cons v l ih =>
      intro hl
      obtain ⟨k, hk⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons, List.length_cons, hk]
      rcases hl v (List.mem_cons_self) with rfl | rfl | rfl | rfl
      · exact ⟨k, by push_cast; ring⟩
      · exact ⟨k - 1, by push_cast; ring⟩
      · exact ⟨k, by push_cast; ring⟩
      · exact ⟨k - 1, by push_cast; ring⟩
  obtain ⟨k, hk⟩ := key steps hs
  rw [h0] at hk
  omega
