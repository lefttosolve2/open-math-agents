import OMAStatements.S_mo_218827
import Mathlib

private lemma walkParity (s : List (ℤ × ℤ))
    (h : ∀ v ∈ s, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) :
    (s.map (fun v => v.1 + v.2)).sum % 2 = (s.length : ℤ) % 2 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rcases h a (by simp) with rfl | rfl | rfl | rfl <;>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] <;>
      dsimp <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps h hz
  rw [← walkParity steps h, hz]
  decide
