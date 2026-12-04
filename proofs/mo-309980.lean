import OMAStatements.S_mo_309980
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro h
  have key := h 3 !![0, 0, 1; 1, 0, 0; 2, 2, 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp)
    (by simp [Matrix.det_fin_three])
  obtain ⟨x, hx0, hx⟩ := key.mpr (by
    rintro ⟨y, hs, hy⟩
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 hs
    linarith)
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  linarith [hx0 0, hx0 1, hx0 2]
