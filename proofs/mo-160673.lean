import OMAStatements.S_mo_160673

namespace OMA.P_mo_160673

open OMA.S_mo_160673 Matrix

/-- The data of the instance: `X = I₂`, `β* = (2, 0)`, `w = (-1, 0)`, so `y = (1, 0)`. -/
theorem y_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![2, 0] + ![-1, 0] = ![1, 0] := by
  ext j; fin_cases j <;> norm_num

/-- On vectors supported on `S = {0}`, the objective is at least its value at `0`. -/
theorem obj_ge (β : Fin 2 → ℝ) (hβ : ∀ j, j ∉ ({0} : Finset (Fin 2)) → β j = 0) :
    lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (1 / 2) 0 ≤
      lassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] (1 / 2) β := by
  have h1 : β 1 = 0 := hβ 1 (by decide)
  simp only [lassoObj, one_mulVec, Fin.sum_univ_two, h1, Pi.zero_apply]
  norm_num
  rcases abs_cases (β 0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (β 0)]

end OMA.P_mo_160673

open OMA.S_mo_160673 OMA.P_mo_160673 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_160673.main := by
  refine ⟨2, 2, 1, ![2, 0], ![-1, 0], 1 / 2, {0}, 0, ![1, 0], by norm_num, by norm_num, ?_, ?_,
    ⟨0, ?_⟩⟩
  · intro j; fin_cases j <;> simp
  · rw [y_eq]
    refine ⟨fun j _ => rfl, obj_ge, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      refine ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
      norm_num
    · intro j
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · intro j hj
      fin_cases j
      · simp at hj
      · simp
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [Real.sign_of_pos]
  · simp [Real.sign_zero, Real.sign_of_pos]
