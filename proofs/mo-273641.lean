import OMAStatements.S_mo_273641

namespace OMA.P_mo_273641

open OMA.S_mo_273641

theorem solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ hrel
  have h01_m := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hrel
  have h10_m := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hrel
  have h00_m := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hrel
  have h11_m := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hrel
  simp only [pow_two, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h01_m h10_m h00_m h11_m
  have h01 : (x 0 0 + x 1 1) * x 0 1 + (y 0 0 + y 1 1) * y 0 1 = 0 := by linear_combination h01_m
  have h10 : (x 0 0 + x 1 1) * x 1 0 + (y 0 0 + y 1 1) * y 1 0 = 0 := by linear_combination h10_m
  have hdg : (x 0 0 + x 1 1) * (x 0 0 - x 1 1) + (y 0 0 + y 1 1) * (y 0 0 - y 1 1) = 0 := by
    linear_combination h00_m - h11_m
  by_cases hx : x 0 0 + x 1 1 = 0
  · by_cases hy : y 0 0 + y 1 1 = 0
    · have ha : x 0 0 = -x 1 1 := eq_neg_of_add_eq_zero_left hx
      have he : y 0 0 = -y 1 1 := eq_neg_of_add_eq_zero_left hy
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, smul_eq_mul, ha, he] <;>
        ring)
    · have hf : y 0 1 = 0 := by
        rw [hx, zero_mul, zero_add] at h01
        exact (mul_eq_zero.mp h01).resolve_left hy
      have hg : y 1 0 = 0 := by
        rw [hx, zero_mul, zero_add] at h10
        exact (mul_eq_zero.mp h10).resolve_left hy
      have heh : y 0 0 - y 1 1 = 0 := by
        rw [hx, zero_mul, zero_add] at hdg
        exact (mul_eq_zero.mp hdg).resolve_left hy
      have he : y 0 0 = y 1 1 := sub_eq_zero.mp heh
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, smul_eq_mul, hf, hg, he] <;>
        ring)
  · have hcomm : x * y - y * x = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · have hmul : (x 0 0 + x 1 1) * (x 0 1 * y 1 0 - y 0 1 * x 1 0) = 0 := by
          linear_combination y 1 0 * h01 - y 0 1 * h10
        have : x 0 1 * y 1 0 - y 0 1 * x 1 0 = 0 := (mul_eq_zero.mp hmul).resolve_left hx
        linear_combination this
      · have hmul : (x 0 0 + x 1 1) * (x 0 0 * y 0 1 + x 0 1 * y 1 1 - (y 0 0 * x 0 1 + y 0 1 * x 1 1)) = 0 := by
          linear_combination (y 1 1 - y 0 0) * h01 + y 0 1 * hdg
        have : x 0 0 * y 0 1 + x 0 1 * y 1 1 - (y 0 0 * x 0 1 + y 0 1 * x 1 1) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left hx
        linear_combination this
      · have hmul : (x 0 0 + x 1 1) * (x 1 0 * y 0 0 + x 1 1 * y 1 0 - (y 1 0 * x 0 0 + y 1 1 * x 1 0)) = 0 := by
          linear_combination (y 0 0 - y 1 1) * h10 - y 1 0 * hdg
        have : x 1 0 * y 0 0 + x 1 1 * y 1 0 - (y 1 0 * x 0 0 + y 1 1 * x 1 0) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left hx
        linear_combination this
      · have hmul : (x 0 0 + x 1 1) * (x 1 0 * y 0 1 - y 1 0 * x 0 1) = 0 := by
          linear_combination y 0 1 * h10 - y 1 0 * h01
        have : x 1 0 * y 0 1 - y 1 0 * x 0 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hx
        linear_combination this
    rw [hcomm, smul_zero]
    exact ⟨by simp, by simp⟩

end OMA.P_mo_273641

theorem OMA.solution : type_of% @OMA.S_mo_273641.main :=
  OMA.P_mo_273641.solution
