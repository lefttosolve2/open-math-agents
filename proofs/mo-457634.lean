import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  let x : Fin 8 → ℝ := fun i => if i = 0 then -2 else 0
  have hx : x ∈ OMA.S_mo_457634.E8 := by
    constructor
    · left
      intro i
      by_cases hi : i = 0
      · exact ⟨-2, by simp [x, hi]⟩
      · exact ⟨0, by simp [x, hi]⟩
    · exact ⟨-1, by norm_num [x]⟩
  have hb : ∑ i, x i ^ 2 ≤ 10 := by norm_num [x, ite_pow]
  have he := h x hx hb
  have hf : Finset.univ.filter (fun i => x i < 0) = {0} := by
    ext i
    by_cases hi : i = 0 <;> simp [x, hi]
  rw [hf, Finset.card_singleton] at he
  exact (by decide : ¬ Even (1 : ℕ)) he
