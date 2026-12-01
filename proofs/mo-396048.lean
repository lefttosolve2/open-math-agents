import OMAStatements.S_mo_396048
import Mathlib

namespace OMA.P396048

open Polynomial

lemma red_of_mul (A B : ℚ[X]) (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) :
    ¬ Irreducible (A * B) := by
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have := natDegree_eq_zero_of_isUnit hu; omega

lemma fac : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
    (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
  have e2 : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
  have e4 : (C 4 : ℚ[X]) = 4 := map_ofNat C 4
  simp only [add_comp, pow_comp, X_comp, C_comp]
  rw [e2, e4]; ring

lemma fac1 : ((X - C 1 : ℚ[X]).comp (X ^ 2)) = (X + C 1) * (X - C 1) := by
  simp only [sub_comp, X_comp, C_comp]
  have : (C 1 : ℚ[X]) = 1 := by simp
  rw [this]; ring

lemma d1 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
lemma d2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
lemma d3 : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!

end OMA.P396048

open OMA.S_mo_396048 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, OMA.P396048.fac⟩
  · exact irreducible_X_sub_C 1
  · rw [OMA.P396048.fac1]
    exact OMA.P396048.red_of_mul _ _ (by rw [natDegree_X_add_C]; omega) (by rw [natDegree_X_sub_C]; omega)
  · refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [OMA.P396048.d3]; simp
    · intro x hx
      simp at hx
      nlinarith [sq_nonneg x]
  · rw [OMA.P396048.fac]
    exact OMA.P396048.red_of_mul _ _ (by rw [OMA.P396048.d1]; omega) (by rw [OMA.P396048.d2]; omega)
