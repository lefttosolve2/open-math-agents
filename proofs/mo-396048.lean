import OMAStatements.S_mo_396048
import Mathlib

open Polynomial

private theorem quadraticDegree (a b : ℚ) :
    (X ^ 2 + C a * X + C b).natDegree = 2 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, natDegree_X, mul_one]
  calc
    (C a * X + C b).natDegree ≤ max (C a * X).natDegree (C b).natDegree := natDegree_add_le _ _
    _ ≤ 1 := max_le (by simpa using natDegree_mul_le (p := C a) (q := X)) (by simp)
    _ < (X ^ 2 : ℚ[X]).natDegree := by simp [natDegree_pow]

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hfact : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    simp only [add_comp, pow_comp, X_comp, C_comp]
    simp only [C_ofNat]
    ring
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, ⟨?_, ?_, hfact⟩⟩
  · have hfact₁ : ((X - C 1 : ℚ[X]).comp (X ^ 2)) = (X - C 1) * (X + C 1) := by
      simp only [sub_comp, X_comp, C_comp]
      simp only [C_1]
      ring
    rw [hfact₁]
    intro h
    rcases h.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_sub_C]; decide) hu
    · exact not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_add_C]; decide) hu
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · simp
    · intro x hx
      have he : x ^ 2 + 4 = 0 := by simpa [IsRoot] using hx
      nlinarith [sq_nonneg x]
  · rw [hfact]
    intro h
    rcases h.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_of_natDegree_pos _ (by rw [quadraticDegree]; decide) hu
    · have hd : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by
        simpa [sub_eq_add_neg, neg_mul] using quadraticDegree (-2) 2
      exact not_isUnit_of_natDegree_pos _ (by rw [hd]; decide) hu
