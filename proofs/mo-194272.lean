import OMAStatements.S_mo_194272

namespace OMA.P_mo_194272
open OMA.S_mo_194272 MeasureTheory

theorem solution :
  (∀ v : ℤ, |v|=1 → v=1 ∨ v= -1) ∧
  (∀ a b : ℝ, volume (Set.Icc (min (-a) b) (max (-a) b)) =
    ENNReal.ofReal |a+b|) := by
  constructor
  · intro v hv
    exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv
  · intro a b
    rw [Real.volume_Icc]
    congr 1
    rcases le_total (-a) b with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith)]; ring

end OMA.P_mo_194272

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := OMA.P_mo_194272.solution
