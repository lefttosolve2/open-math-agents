import OMAStatements.S_mo_309980
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309980.main) := by
  intro h
  have := h 3 !![0,1,0;2,0,3;1,3,0] (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i; fin_cases i <;> simp) (by simp [Matrix.det_fin_three])
  have hR : ¬ ∃ y : Fin 3 → ℝ, (∑ i, y i) = 1 ∧ (∀ i, 0 ≤ ((-!![(0:ℝ),1,0;2,0,3;1,3,0]) *ᵥ y) i) := by
    rintro ⟨y, hs, hy⟩
    have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 hs
    linarith
  obtain ⟨x, hx, hA⟩ := this.mpr hR
  have e0 := congrFun hA 0; have e1 := congrFun hA 1; have e2 := congrFun hA 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  linarith [hx 0, hx 1, hx 2]
