import OMAStatements.S_mo_296469
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_296469.main := by
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
    rw [map_ofNat]; decide
  have h4 : PadicInt.toZMod (4 : ℤ_[2]) = 0 := by
    rw [map_ofNat]; decide
  have h3 : PadicInt.toZMod (3 : ℤ_[2]) = 1 := by
    rw [map_ofNat]; decide
  have hm1 : PadicInt.toZMod (-1 : ℤ_[2]) = 1 := by
    rw [map_neg, map_one]; decide
  refine ⟨!![3, -1; -1, 3], diagonal ![2, 4], !![1, 1; 1, -1], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_fin_two_of]; norm_num
  · rw [det_diagonal]; simp [Fin.prod_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h3, hm1] <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro u v huv
    have e0 := congrFun huv 0
    have e1 := congrFun huv 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have a : (2 : ℤ_[2]) * (u 0 - v 0) = 0 := by linear_combination e0 + e1
    have b : (2 : ℤ_[2]) * (u 1 - v 1) = 0 := by linear_combination e0 - e1
    rcases mul_eq_zero.1 a with a | a
    · norm_num at a
    rcases mul_eq_zero.1 b with b | b
    · norm_num at b
    funext i; fin_cases i
    · simpa [sub_eq_zero] using a
    · simpa [sub_eq_zero] using b
  · intro x
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, PadicInt.toZMod (x 0 + x 1 - (b.val : ℤ_[2])) = 0 := by
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (PadicInt.toZMod (x 0 + x 1)) with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    have hmem : x 0 + x 1 - (b.val : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [← PadicInt.ker_toZMod]; exact hb
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    refine ⟨b, ![w, x 0 - b.val - w], ?_⟩
    funext i; fin_cases i
    · simp
    · simp
      push_cast at hw
      linear_combination hw
  · rintro ⟨e, he⟩
    have := he ![1, 0]
    have hD : (diagonal ![(2 : ℤ_[2]), 4]).map PadicInt.toZMod = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h2, h4]
    rw [hD, zero_mulVec, LinearEquiv.map_eq_zero_iff] at this
    have := congrFun this 0
    simp [mulVec, dotProduct, Fin.sum_univ_two, h3] at this
