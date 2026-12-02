import OMAStatements.S_mo_488551
import Mathlib

open Matrix Set

namespace OMA.X_mo_488551

private theorem product_value {K : Type*} [Field K] (a b c : K) :
    (!![1,a;0,1] * !![1,b;0,1] * !![1,0;c,1] : Matrix (Fin 2) (Fin 2) K) =
      !![1+(a+b)*c,a+b;c,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring <;> simp

end OMA.X_mo_488551

open OMA.X_mo_488551 in
theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨⟨a,b,c⟩,rfl⟩
      change (!![1,a;0,1] * !![1,b;0,1] * !![1,0;c,1] : Matrix (Fin 2) (Fin 2) K) ∈ _
      rw [product_value]
      change Matrix.det (!![1+(a+b)*c,a+b;c,1] : Matrix (Fin 2) (Fin 2) K) = 1 ∧ _
      rw [Matrix.det_fin_two_of]
      simp
    · rintro ⟨hg,h11⟩
      change g 1 1 = 1 at h11
      rw [Matrix.det_fin_two, h11, mul_one] at hg
      have h00 : 1+g 0 1*g 1 0 = g 0 0 := by linear_combination -hg
      refine ⟨⟨g 0 1,0,g 1 0⟩, ?_⟩
      change (!![1,g 0 1;0,1] * !![1,0;0,1] * !![1,0;g 1 0,1] : Matrix (Fin 2) (Fin 2) K) = g
      rw [product_value, add_zero]
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · rfl
      · rfl
      · exact h11.symm
  · rw [Matrix.det_fin_two_of]
    norm_num
  · intro a b c h
    rw [product_value] at h
    exact one_ne_zero (congrFun (congrFun h 1) 1)
