import OMAStatements.S_mo_293371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hf : ∀ y : ℝ, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ OMA.S_mo_293371.f y := by
    intro y hy
    unfold OMA.S_mo_293371.f
    split_ifs with h2
    · exact Real.sqrt_le_sqrt h2
    · have h2' : y < 2 := not_le.mp h2
      have hpos : 0 < 2 - y := by linarith
      rw [le_div_iff₀ hpos]
      have h3 := mul_le_mul_of_nonneg_left (show 2 - y ≤ 2 - Real.sqrt 2 by linarith) hs0
      have h4 : Real.sqrt 2 * (2 - Real.sqrt 2) = 2 * Real.sqrt 2 - 2 := by
        linear_combination (-1 : ℝ) * hsq
      linarith
  have hφ : Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2 := by
    have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith
  have hall : ∀ n : ℕ, Real.sqrt 2 ≤ OMA.S_mo_293371.x n := by
    intro n
    unfold OMA.S_mo_293371.x
    induction n with
    | zero => exact hφ
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hf _ ih
  refine ⟨fun n _ => hall n, not_lt.mpr (hs0.trans (hall 11)), ?_⟩
  intro h
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hpos)).exists
  exact absurd (hall n) (not_le.mpr hn)
