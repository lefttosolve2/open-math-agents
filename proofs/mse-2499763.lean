import OMAStatements.S_mse_2499763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2499763.main := by
  intro a b c d htr hdet
  have hd : d = -a := by linarith
  subst hd
  have hpos : 0 < a ^ 2 + b * c := by nlinarith
  have hs2 : Real.sqrt (a ^ 2 + b * c) ^ 2 = a ^ 2 + b * c := Real.sq_sqrt hpos.le
  by_cases hb : b = 0
  · subst hb
    refine ⟨![0, 1], ?_, -a, ?_⟩
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![b, Real.sqrt (a ^ 2 + b * c) - a], ?_, Real.sqrt (a ^ 2 + b * c), ?_⟩
    · intro h
      have h1 := congrFun h 0
      simp at h1
      exact hb h1
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [hs2]
