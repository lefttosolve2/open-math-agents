import OMAStatements.S_mo_429175

namespace OMA.P_mo_429175
open OMA.S_mo_429175

theorem solution : ∀ A B : Matrix (Fin 3) (Fin 3) ℤ,
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) = 0 := by
  intro A B
  by_cases h0 : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ![1, 0, 0], ?_, ?_⟩
    · intro hz; have := congr_fun hz 0; norm_num at this
    · simp [Fin.sum_univ_three, h0.1, h0.2]
  · refine ⟨B 0 0, A 0 0, ?_, ![1, 0, 0], ?_, ?_⟩
    · by_contra hboth
      push Not at hboth
      exact h0 ⟨hboth.2, hboth.1⟩
    · intro hz; have := congr_fun hz 0; norm_num at this
    · simp [Fin.sum_univ_three]
      ring

end OMA.P_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := OMA.P_mo_429175.solution
