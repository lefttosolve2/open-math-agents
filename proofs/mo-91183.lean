import OMAStatements.S_mo_91183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  have hs : Real.sqrt (5/3) * Real.sqrt (5/3) = 5/3 := Real.mul_self_sqrt (by norm_num)
  have hcol : OMA.S_mo_91183.column ![(1, 0), (4/3, 0), (0, 1)] = ![1, 4/3, 0] := by
    funext i
    fin_cases i <;> simp [OMA.S_mo_91183.column]
  have h0 : OMA.S_mo_91183.loss ![1, 4/3, 0] ![1, 4/3, 0] = 0 := by
    simp [OMA.S_mo_91183.loss, Fin.sum_univ_three]
  refine ⟨![(1, 0), (4/3, 0), (0, 1)], ![3/5, 4/5, 0], ![1, 4/3, 0], 5/3, 1, ?_, by norm_num, ?_,
    by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (exfalso
           simp [Prod.ext_iff] at h
           try norm_num at h)
  · rw [Fin.sum_univ_three]
    show (3/5 : ℝ)^2 + (4/5)^2 + 0^2 = 1
    norm_num
  · intro i
    rw [hcol]
    fin_cases i <;> norm_num
  · rw [hcol]
    exact h0
  · rw [hcol, h0]
    generalize Real.sqrt (5/3) = r at hs ⊢
    have e1 : 3/5 * r * (3/5 * r) = 3/5 := by linear_combination (9/25) * hs
    have e2 : 4/5 * r * (3/5 * r) = 4/5 := by linear_combination (12/25) * hs
    have key : OMA.S_mo_91183.loss ![1, 4/3, 0] (fun i => ![3/5, 4/5, 0] i * r) =
        (1 - 3/5 * r * (3/5 * r))^2 + (4/3 - 4/5 * r * (3/5 * r))^2 +
          (0 - 0 * r * (3/5 * r))^2 := by
      simp [OMA.S_mo_91183.loss, Fin.sum_univ_three]
    rw [key, e1, e2]
    norm_num
