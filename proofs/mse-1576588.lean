import OMAStatements.S_mse_1576588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1576588.main := by
  have hsm : StrictMono (fun x : ℝ => x + Real.sin x) := by
    intro x y hxy
    show x + Real.sin x < y + Real.sin y
    have ht : 0 < (y - x) / 2 := by linarith
    have hss := Real.sin_sub_sin y x
    have hk : -((y - x) / 2) < Real.sin ((y - x) / 2) * Real.cos ((y + x) / 2) := by
      have hc1 := Real.neg_one_le_cos ((y + x) / 2)
      have hc2 := Real.cos_le_one ((y + x) / 2)
      rcases le_or_gt 0 (Real.sin ((y - x) / 2)) with hs | hs
      · nlinarith [Real.sin_lt ht,
          mul_nonneg hs (show 0 ≤ Real.cos ((y + x) / 2) + 1 by linarith)]
      · have htp : Real.pi < (y - x) / 2 := by
          by_contra h
          push_neg at h
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht.le h]
        have h3 := Real.pi_gt_three
        nlinarith [Real.neg_one_le_sin ((y - x) / 2),
          mul_nonneg (neg_nonneg.mpr hs.le) (show 0 ≤ 1 - Real.cos ((y + x) / 2) by linarith)]
    linarith
  have hc : Continuous (fun x : ℝ => x + Real.sin x) := by fun_prop
  refine ⟨hsm.injective, fun y => ?_⟩
  have hmem : y ∈ Set.Icc ((fun x : ℝ => x + Real.sin x) (y - 1)) ((fun x : ℝ => x + Real.sin x) (y + 1)) := by
    simp only [Set.mem_Icc]
    constructor
    · linarith [Real.sin_le_one (y - 1)]
    · linarith [Real.neg_one_le_sin (y + 1)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hc.continuousOn hmem
  exact ⟨x, hx⟩
