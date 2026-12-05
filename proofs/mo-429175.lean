import OMAStatements.S_mo_429175
open OMA.S_mo_429175
namespace OMAAux_S_mo_429175

theorem main_aux : ∀ A B : Matrix (Fin 3) (Fin 3) ℤ,
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) = 0  := by
  intro A B
  set x : Fin 3 → ℚ := Pi.single 0 1 with hx
  have hx0 : x ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [hx] at this
  have key : ∀ u v : ℤ, (∑ i : Fin 3, ∑ j : Fin 3,
      x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) = ((u * A 0 0 - v * B 0 0 : ℤ) : ℚ) := by
    intro u v
    simp [hx, Fin.sum_univ_three, Pi.single_apply]
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, x, hx0, ?_⟩
    rw [key, h.1, h.2]; simp
  · refine ⟨B 0 0, A 0 0, ?_, x, hx0, ?_⟩
    · rcases not_and_or.mp h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [key, mul_comm, sub_self]; simp
end OMAAux_S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by exact @OMAAux_S_mo_429175.main_aux
