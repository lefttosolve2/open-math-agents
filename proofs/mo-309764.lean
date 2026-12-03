import OMAStatements.S_mo_309764

namespace OMA.P_mo_309764
open OMA.S_mo_309764 Set

theorem solution :
    let v : ℝ → ℝ := fun x => 1 - |x-1|
    v 0 = 0 ∧ v 2 = 0 ∧ (∀ x ∈ Icc 0 1, v x = x) ∧
      ∀ x y, dist (v x) (v y) ≤ dist x y := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun x hx => ?_, fun x y => ?_⟩
  · rw [abs_of_nonpos (by linarith [hx.2])]; ring
  · simp only [Real.dist_eq]
    have h : |(1 - |x - 1|) - (1 - |y - 1|)| = |(|y - 1| - |x - 1|)| := by
      congr 1; ring
    rw [h]
    calc |(|y - 1| - |x - 1|)| ≤ |(y - 1) - (x - 1)| := abs_abs_sub_abs_le _ _
      _ = |x - y| := by rw [← abs_neg]; congr 1; ring

end OMA.P_mo_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := OMA.P_mo_309764.solution
