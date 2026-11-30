import OMAStatements.S_mo_394893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394893.main := by
  refine ⟨fun θ x => if θ.val = 0 then 1 else if θ.val = 1 then (if x.val = 0 then 0 else 3)
      else (if x.val = 0 then 3 else 0), 0, fun x => if x.val = 0 then 1 else 2,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro θ x; fin_cases θ <;> fin_cases x <;> norm_num
  · intro θ hθ; fin_cases θ
    · exact absurd rfl hθ
    all_goals norm_num [Fin.sum_univ_two]
  · intro x θ hθ; fin_cases x <;> fin_cases θ
    all_goals first | exact absurd rfl hθ | norm_num
  · intro x; fin_cases x <;> decide
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have e2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e0' : ((0 : Fin 3) : ℕ) = 0 := rfl
    have e1' : ((1 : Fin 3) : ℕ) = 1 := rfl
    simp only [e2, e1, e0, e0', e1', if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, reduceIte]
    norm_num
