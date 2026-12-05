import OMAStatements.S_mo_350082
import Mathlib

theorem OMA.mem_candidates_iff (n k : ℕ) (l : List (Fin n)) :
    l ∈ OMA.S_mo_350082.candidates n k ↔ l.length = k := by
  induction k generalizing l with
  | zero =>
    simp [OMA.S_mo_350082.candidates]
  | succ k ih =>
    simp only [OMA.S_mo_350082.candidates, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and]
    constructor
    · rintro ⟨l', hl', a, rfl⟩
      simp [(ih l').1 hl']
    · intro h
      cases l with
      | nil => simp at h
      | cons a l' =>
        refine ⟨l', (ih l').2 ?_, a, rfl⟩
        simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target tours l
  simp only [tours, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
  refine and_iff_right_of_imp (fun ht => ?_)
  have h1 := ht.2.1.length_le_card
  simp only [List.length_cons, Fintype.card_fin] at h1
  exact ⟨l.length, by omega, (OMA.mem_candidates_iff n l.length l).2 rfl⟩
