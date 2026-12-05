import OMAStatements.S_mo_438422
open OMA.S_mo_438422
namespace OMAAux_S_mo_438422

theorem main_aux : ∀ x y t : ℝ, 0 < x → 0 < y → 0 < t →
    0 ≤ G t (x-y) - G t (x+y) ∧
    G t (x-y) - G t (x+y) < G t (x-y)  := by
  intro x y t hx hy ht
  have hpos : ∀ z, 0 < OMA.S_mo_438422.G t z := by
    intro z
    unfold OMA.S_mo_438422.G
    have := Real.pi_pos
    positivity
  have hle : OMA.S_mo_438422.G t (x+y) ≤ OMA.S_mo_438422.G t (x-y) := by
    unfold OMA.S_mo_438422.G
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_pos hx hy]
  exact ⟨by linarith, by linarith [hpos (x+y)]⟩
end OMAAux_S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by exact @OMAAux_S_mo_438422.main_aux
