import OMAStatements.S_mo_311838
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_311838.main := by
  intro k _
  have hcp : ∀ a b : k, Matrix.charpoly !![0, a; b, 0] = X ^ 2 - C (a * b) := by
    intro a b
    rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_neg]
  constructor
  · rintro ⟨a, b, -, -, hsep⟩ h2
    rw [hcp] at hsep
    have h2' : (1 : k[X]) + 1 = 0 := by
      rw [one_add_one_eq_two, show (2 : k[X]) = C (2 : k) from (map_ofNat C 2).symm, h2, C_0]
    have hd : derivative (X ^ 2 - C (a * b) : k[X]) = 0 := by
      simp [h2']
    rw [separable_def, hd, isCoprime_zero_right] at hsep
    have hdeg : (X ^ 2 - C (a * b) : k[X]).natDegree = 2 := natDegree_X_pow_sub_C
    have := natDegree_eq_zero_of_isUnit hsep
    omega
  · intro h2
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [hcp]
    have : (X ^ 2 - C ((1 : k) * 1) : k[X]) = X ^ 2 - 1 := by simp
    rw [this, X_pow_sub_one_separable_iff]
    exact_mod_cast h2
