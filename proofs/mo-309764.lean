import OMAStatements.S_mo_309764
open OMA.S_mo_309764
open Set
namespace OMAAux_S_mo_309764

theorem main_aux :
    let v : ℝ → ℝ := fun x => 1 - |x-1|
    v 0 = 0 ∧ v 2 = 0 ∧ (∀ x ∈ Icc 0 1, v x = x) ∧
      ∀ x y, dist (v x) (v y) ≤ dist x y  := by
  intro v
  refine ⟨by simp [v], ?_, ?_, ?_⟩
  · simp only [v]; norm_num
  · intro x hx
    have : |x - 1| = 1 - x := by
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    simp only [v, this]; ring
  · intro x y
    simp only [v, Real.dist_eq]
    have h := abs_abs_sub_abs_le_abs_sub (y-1) (x-1)
    have e1 : (1 - |x - 1|) - (1 - |y - 1|) = |y - 1| - |x - 1| := by ring
    have e2 : (y - 1) - (x - 1) = -(x - y) := by ring
    rw [e1]
    rwa [e2, abs_neg] at h
end OMAAux_S_mo_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by exact @OMAAux_S_mo_309764.main_aux
